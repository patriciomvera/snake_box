import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 1098992666072973372) (lf 57349)) (node (lf 61026049810471) (lf 1080976068271767568) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 1080987063388209198) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080995317913796814) (lf 950373882933149752) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 109961364447366) (lf 927848735823216664) (lf 109961364447366) (lf 109961364447366)) (node (lf 93696104730989123407855638) (lf 9298077831044803428376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 7822338331533634011208) (lf 1728711) (lf 1728711)) (node (lf 9298276040563618513108) (lf 765686707470549000) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546503) (lf 107214866481210) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 94561087356968) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 1062972116733624328) (lf 1876163) (lf 1876163)) (node (lf 925761) (lf 7674728318260832927758) (lf 925761) (lf 925761))) (node (node (lf 26940786663433) (lf 86864505847824) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 837764092583591980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 1004403883113906214) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178801) (lf 8781695105466144456742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 1135043453861691408) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 9298167919530025418806) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 129757338239036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1679533) (lf 918841536971112478) (lf 1679533) (lf 1679533)) (node (lf 9076653868811560468630) (lf 927828389891735582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 7822347340931912024140) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 801715504489578504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 123156241842240) (lf 1302559) (lf 1302559)) (node (lf 35738356260921) (lf 113254932529192) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047258149) (lf 1004407180038225934) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 89464347826477860678582280) (lf 131948911853584) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560226109437932765320) (lf 1135001672419377196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 950357389318963242) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 1071950177185005610) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 94568939094032) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645491159056) (lf 1080947480969150488) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118984) (lf 9150593969139103825978) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057660081) (lf 1062977069569114216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113260302033030) (lf 123158389325864) (lf 113260302033030) (lf 113260302033030)) (node (lf 12416639129) (lf 1134993975837835294) (lf 12416639129) (lf 12416639129)) (node (lf 679963) (lf 9298276019115222040654) (lf 679963) (lf 679963)) (node (lf 16980599019) (lf 7674701293364533772296) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1080966172666970152) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 122607358050324) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 855774093315112996) (lf 3277077) (lf 3277077))) (node (node (lf 33538393350187) (lf 113254932529168) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285802504266) (lf 9298113870836938735660) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016824881924623227781164) (lf 1071979318270083114) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375437) (lf 1098975073886765104) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122313) (lf 123151745310736) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 7379535382582227583000) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 954876376337989696) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936103172250681444) (lf 6272631650169745866760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46730922074131) (lf 1116987273641295907) (lf 46730922074131) (lf 46730922074131)) (node (lf 137451705688234) (lf 9150485867354883948574) (lf 137451705688234) (lf 137451705688234)) (node (lf 1827023) (lf 950352988990685192) (lf 1827023) (lf 1827023)) (node (lf 16980590836) (lf 747675607495917582) (lf 16980590836) (lf 16980590836))) (node (node (lf 88858040197222780681601030) (lf 1117015865977405536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893181639) (lf 954875276826345512) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 950356289404665892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8560081975002093977638) (lf 3260709) (lf 3260709))) (node (node (lf 130304007577765) (lf 112155286831120) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 113254932676654) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007368016167084) (lf 1098994319367241776) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539285) (lf 1044936275599523896) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 1071986461069115452) (lf 155659)) (node (lf 34637770711055) (lf 1080977167783411728) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1135039055815114798) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062965522885083192) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 1080971123154092056) (lf 2885902347) (lf 2885902347)) (node (lf 105015777091751) (lf 9298113859841822457880) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023647) (lf 9298077857433082495048) (lf 2023647) (lf 2023647)) (node (lf 974903) (lf 8560054936911655288840) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 927848738104918074) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 900814488306286632) (lf 4228341791) (lf 4228341791)) (node (lf 1892547) (lf 1004392886386851854) (lf 1892547) (lf 1892547)) (node (lf 8389533793) (lf 8781713106670514438158) (lf 8389533793) (lf 8389533793))) (node (node (lf 57727112241161) (lf 1080950779503951888) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 1116987273641312300) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621465828) (lf 950367284655325222) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 7674638261661448142890) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 26941055115281) (lf 8855148807692109463576) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858317001) (lf 918836583665762362) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584161873) (lf 134155384815676) (lf 7584161873) (lf 7584161873))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524816023607) (lf 7379472335485979164702) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 9298086866831360507980) (lf 14564368585) (lf 14564368585)) (node (lf 136905641107641) (lf 828737102253850632) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1288063580368977934) (lf 136350381572160) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592313) (lf 136347495284776) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 1044951121556996110) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 765702100633337892) (lf 3383707) (lf 3383707))) (node (node (lf 90068884532267570048622626) (lf 94562295316496) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 8855337969871575646252) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 122606955495466) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8707908131370195288106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 102265520603152) (lf 2617368583) (lf 2617368583)) (node (lf 16107577516) (lf 7379472332187444281368) (lf 16107577516) (lf 16107577516)) (node (lf 1728595) (lf 927851479636181056) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 1071986468652433516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44533509398543) (lf 94568939257900) (lf 44533509398543) (lf 44533509398543)) (node (lf 136351858475160) (lf 837756396404949022) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827019) (lf 9298239993616737894484) (lf 1827019) (lf 1827019)) (node (lf 1135045111048913082) (lf 8560172030501967134728) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1400995) (lf 954876381639639118) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 113254932676648) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 122608297689108) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1062939679261163556) (lf 3424537) (lf 3424537))) (node (node (lf 59927477723179) (lf 138546786975760) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 9150666019036560490540) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1004400585250062384) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539277) (lf 8781505959779352690736) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40134926016521) (lf 131954482479120) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416606373) (lf 918817891968090136) (lf 12416606373) (lf 12416606373)) (node (lf 729159) (lf 1135020364117164096) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 7674584199774221926408) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1243039678052057092) (lf 13086752814) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311917) (lf 9150503881753393463326) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272273) (lf 950357387037261832) (lf 15101272273) (lf 15101272273)) (node (lf 1007727) (lf 7010555459613533536270) (lf 1007727) (lf 1007727))) (node (node (lf 88859811120685952352403462) (lf 1135039060579942512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893165191) (lf 1135019264605519912) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 122606552842276) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559))) (node (node (lf 26941189349415) (lf 131948912050192) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717255) (lf 136347495432238) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007367613317292) (lf 1004407182454145074) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3359067) (lf 936853181466918972) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 8560226103384309628990) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 1080980466318344208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 900819985864589366) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 122608297689148) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1663115) (lf 774708756708950046) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 9298239960631389061144) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 9298086864632337252424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 792708305234821128) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 1080971125435793466) (lf 10268893321) (lf 10268893321)) (node (lf 4228243487) (lf 1080958476085461032) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 950356287928270862) (lf 1925283) (lf 1925283)) (node (lf 8121098305) (lf 101159096746004) (lf 8121098305) (lf 8121098305))) (node (node (lf 31338833158153) (lf 3087335440) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 9150422824656682041388) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 1044957720237375526) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408183) (lf 9002803834970951778346) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672337) (lf 83565971046424) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 1080966172667019322) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1071979319612260414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81604190059559036492267526) (lf 1134996726899245086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737953443865) (lf 8855211861385427648542) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711950553) (lf 8855446073854818779212) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 855758700152324104) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 999903581552427150) (lf 918844288233209928) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575921) (lf 1008906378532012072) (lf 4362575921) (lf 4362575921)) (node (lf 16443580645) (lf 1071972719321268238) (lf 16443580645) (lf 16443580645)) (node (lf 3293455) (lf 8707628904894762926116) (lf 3293455) (lf 3293455))) (node (node (lf 129205167038635) (lf 1008900880973791248) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 8855355984270085161004) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1004410480452206634) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 8560118009296671146032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 13086752784) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9150359763266782461976) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1117002666804314176) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 6493893499862860808200) (lf 1990771) (lf 1990771))) (node (node (lf 1225023082331250702) (lf 918828892922937388) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 33539064422427) (lf 918821190502973470) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 8707800026287440527368) (lf 8389566573) (lf 8389566573))) (node (node (lf 10773348923201055662114) (lf 1135020368882270286) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7822338331541218279556) (lf 136347495432232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 127557509644308) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159))) (node (node (lf 59927477723173) (lf 102258876825616) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062963875027697860) (lf 100059853537326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823917) (lf 122607358148656) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457359) (lf 8707908134668730171440) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869319544422404) (lf 734173610880778264) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12349489316) (lf 1080947480969347096) (lf 12349489316) (lf 12349489316)) (node (lf 581655) (lf 1135023662652096576) (lf 581655) (lf 581655)) (node (lf 139104933028069) (lf 6494001586253917896712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 136352529055790) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656265465900) (lf 8855392005370522796062) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 876647) (lf 122604673794056) (lf 876647) (lf 876647)) (node (lf 1024121) (lf 855761998687207438) (lf 1024121) (lf 1024121))) (node (node (lf 126455045701766) (lf 837753097467133968) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874311) (lf 1117009263874179112) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 1062972118612672548) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457321) (lf 936839987327369254) (lf 3457321) (lf 3457321))) (node (node (lf 34637904994343) (lf 927851479636181008) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 1135017065582231598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 1062965522482430002) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375457) (lf 1098982770468175932) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 8781713133058793504830) (lf 1204359)) (node (lf 26941189365777) (lf 1117015860944044048) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418129) (lf 1116992771199598646) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211025) (lf 122609505796156) (lf 7584211025) (lf 7584211025))) (node (node (lf 1417355) (lf 107212987432990) (lf 1417355) (lf 1417355)) (node (lf 135802505322663) (lf 819741997224230942) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 9298167929425630068808) (lf 8120901717) (lf 8120901717)) (node (lf 8121131065) (lf 8560081958509419560968) (lf 8121131065) (lf 8121131065))) (node (node (lf 14564139161) (lf 109964249595968) (lf 14564139161) (lf 14564139161)) (node (lf 105015844192414) (lf 102258474074152) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 950360685974847502) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 129749620326420) (lf 3187075) (lf 3187075))) (node (node (lf 57728186064937) (lf 112155286634512) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035209) (lf 954857684640202796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 1098994318696153126) (lf 7449960491) (lf 7449960491)) (node (lf 3211577) (lf 882798990016872490) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446929) (lf 900803493189976088) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 8855337977568157040698) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 1098994320709419076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86871016292486) (lf 10939269160) (lf 86871016292486) (lf 86871016292486)) (node (lf 11511056563710617518104) (lf 837756396002197534) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16711884953) (lf 9298276018015710412876) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 1062924286098374664) (lf 2056315) (lf 2056315))) (node (node (lf 1843353) (lf 1080973874818842696) (lf 1843353) (lf 1843353)) (node (lf 1614019) (lf 102258876825640) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 122606686879764) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8560081973902582349860) (lf 3457297) (lf 3457297))) (node (node (lf 8633913990596238000266) (lf 100059182383120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 9150512896649229615148) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 1044957720505810986) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408201) (lf 936845484885508144) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355835527) (lf 113260637044752) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 819738699360550936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 1008918473160097856) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 8781289765007005958152) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 138001528610987) (lf 1080950779504230430) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 122604673466376) (lf 6241820749) (lf 6241820749)) (node (lf 8389369917) (lf 9003074032256896827400) (lf 8389369917) (lf 8389369917))) (node (node (lf 11611185285) (lf 1117009268907638868) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1008916274136809512) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 134154579509268) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 6789194543922755797030) (lf 3522847) (lf 3522847))) (node (node (lf 11611234469) (lf 1008908577555300368) (lf 11611234469) (lf 11611234469)) (node (lf 12322920481182758551622) (lf 927843783054671918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104127590605) (lf 1062965522348212272) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375445) (lf 1062947375842558002) (lf 3375445) (lf 3375445)))) (node (node (node (lf 83572078723204) (lf 107212584779800) (lf 83572078723204) (lf 83572078723204)) (node (lf 16376070308) (lf 8265042148516679974936) (lf 16376070308) (lf 16376070308)) (node (lf 1827033) (lf 1117024657037197376) (lf 1827033) (lf 1827033)) (node (lf 16712114389) (lf 7674593206973476683784) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 9298167906335885885470) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 950373879711924232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 991345) (lf 1062927584633257998) (lf 991345) (lf 991345))) (node (node (lf 31338833174565) (lf 1080947480969019408) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1135030259721961512) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 1004399485067329574) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 1098969576328626214) (lf 3309867) (lf 3309867))) (node (node (lf 61027123601455) (lf 1117002666804314128) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 1117005965339246638) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 116010825252920) (lf 132507192090831) (lf 132507192090831)) (node (lf 3514795) (lf 1071964470836232252) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 1062977062656868412) (lf 90117)) (node (lf 34637770743823) (lf 1117004865827602448) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 1117015860944044078) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268750) (lf 1004417078461595704) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 109961364447364) (lf 954870333587488792) (lf 109961364447364) (lf 109961364447364)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 8265060189303468556360) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 7010528434717234380808) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 900827140340645946) (lf 12282224791) (lf 12282224791)) (node (lf 4228341815) (lf 819749693805658152) (lf 4228341815) (lf 4228341815)) (node (lf 1876131) (lf 1071979315988381704) (lf 1876131) (lf 1876131)) (node (lf 794689) (lf 8781587005880947834894) (lf 794689) (lf 794689))) (node (node (lf 57727649128487) (lf 837756396002066448) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 94562295332908) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 116009617293350) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 6789194546121779052586) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 62126769446959) (lf 711652306692849688) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 9150666024534118629430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695729) (lf 130856044576828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112161729888388) (lf 927848736225869854) (lf 112161729888388) (lf 112161729888388)) (node (lf 1515577) (lf 1008893184392364062) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 8265069198701746569292) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 7231925392399170682888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288046537603203086) (lf 123158389325888) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738356260913) (lf 116553870065704) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852630117) (lf 950367283044712462) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 136347495235600) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 7600959372857044434988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 950360687853895722) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1098971775351881770) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 107213926793232) (lf 1105927) (lf 1105927)) (node (lf 91882494649641645356941328) (lf 1116976278524985368) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1080987069898670284) (lf 9298167921729048674362) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506789224625) (lf 1062977070374420584) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927828394254614662) (lf 131952334995496) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711622839) (lf 6863008537417445982238) (lf 16711622839) (lf 16711622839)) (node (lf 614427) (lf 9150593983432754987092) (lf 614427) (lf 614427)) (node (lf 16980598971) (lf 8560145008904202862600) (lf 16980598971) (lf 16980598971))) (node (node (lf 417827) (lf 1080976073842098252) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1135009369000722472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 116010422517780) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 882795691481989156) (lf 3293461) (lf 3293461))) (node (node (lf 59926672416811) (lf 123151745138704) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601153092) (lf 8855446056262632734764) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091627) (lf 1098994318964588586) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 7231979457584931782704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209157) (lf 123158389325840) (lf 40133852209157) (lf 40133852209157)) (node (lf 16308986035) (lf 8855274908481676066840) (lf 16308986035) (lf 16308986035)) (node (lf 118761551708356) (lf 1008919572671742016) (lf 118761551708356) (lf 118761551708356)) (node (lf 13724936101522781798484) (lf 6493992579054663139336) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46730922074117) (lf 1116987273641484332) (lf 46730922074117) (lf 46730922074117)) (node (lf 137451504287914) (lf 9298059819944828796958) (lf 137451504287914) (lf 137451504287914)) (node (lf 1826975) (lf 1004396184519131144) (lf 1826975) (lf 1826975)) (node (lf 16980590828) (lf 765690006005432334) (lf 16980590828) (lf 16980590828))) (node (node (lf 88859811120685952419553314) (lf 1135030262339436640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15503794375) (lf 1008918473160097832) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1004399484933111844) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 801731997163995174) (lf 3309861) (lf 3309861))) (node (node (lf 15906250925) (lf 113254932676624) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967755) (lf 116553870213166) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855504637150434525356) (lf 1099000916437008432) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359063) (lf 1062950674377441336) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 1099008059235991612) (lf 77978150488493595035746308)) (node (lf 61027123585063) (lf 1117005965339246608) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412305) (lf 1135043453861691438) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 1062972119954849848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 1116982327987077144) (lf 5033517067) (lf 5033517067)) (node (lf 105015777091735) (lf 8855446045267516456984) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826967) (lf 8265069196502723313736) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 8707628889501600137224) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 954870335869190202) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307647519) (lf 918828887084204072) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 1004393985898496014) (lf 1892515) (lf 1892515)) (node (lf 8389533761) (lf 90163980304404) (lf 8389533761) (lf 8389533761))) (node (node (lf 31339370061861) (lf 1116979577059786768) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 1135001672419229740) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1004410480183771174) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195187) (lf 8560081977201117233194) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 62125695672361) (lf 9150296712871999160344) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 927843783054721082) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584161841) (lf 1004410481794383934) (lf 7584161841) (lf 7584161841))) (node (node (lf 43432789811215) (lf 1080953531370700830) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772715033) (lf 7527046288075924013086) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 8265096220299510841420) (lf 16711885013) (lf 16711885013)) (node (lf 136904835801273) (lf 7231952413996934955016) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551816850382935736334) (lf 136352529055808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592305) (lf 138546786975784) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 1044957718626762766) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 90068884478223274941366282) (lf 900814488306286608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 9150485875051465343020) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 950363986388828202) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 9003074050948594499626) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 107214866432016) (lf 2617434119) (lf 2617434119)) (node (lf 16107577516) (lf 7600833261072361553944) (lf 16107577516) (lf 16107577516)) (node (lf 696403) (lf 954873077803057216) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 1099008065611399276) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44533509398537) (lf 107213926957100) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 7379535385880762466334) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 9298276022413756923988) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 954876383787122766) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 116553870213160) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 122608700391444) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 1071946878650122276) (lf 3473689) (lf 3473689))) (node (node (lf 33538393350181) (lf 100059853537296) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432133) (lf 9298239971626505338924) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 950360688256548912) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 9002866888664269963312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926082057) (lf 136350381572112) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187379) (lf 927825091357048856) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 1008922871206674496) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 8560027915313891016712) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243039678253408260) (lf 123156241842222) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1423172670715281452) (lf 9298077834343338311710) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709958062288) (lf 950360685572194312) (lf 123709958062288) (lf 123709958062288)) (node (lf 974959) (lf 7231916388498450808846) (lf 974959) (lf 974959))) (node (node (lf 127005875298439) (lf 1135043458626453624) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 1008919572671741992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1004407181514620964) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 9002839861568947552294) (lf 3227943) (lf 3227943))) (node (node (lf 34637904994347) (lf 136347495432208) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717199) (lf 138546787123246) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 950367285460631602) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 1044939574134423612) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 8781587032269226901566) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 1117009263874179088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388905489) (lf 954863182198341686) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211049) (lf 116011630624828) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 11476787339) (lf 11476787339)) (node (lf 105015642841255) (lf 9298275989428408090648) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 8855392028460266979400) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7010555456314998652936) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 1116999922454822970) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911309471) (lf 1116987273641295912) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 1004399483456716814) (lf 1990851) (lf 1990851)) (node (lf 8120967233) (lf 104457765879828) (lf 8120967233) (lf 8120967233))) (node (node (lf 57728185999397) (lf 100059182333968) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 900814488306450476) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1062965521677123622) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 828755793951522858) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 35737416572945) (lf 819738698689347608) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353743) (lf 1116994970222854202) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 1099000917376532542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370723237347941498886) (lf 1135014319085289502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524816023593) (lf 9150359766565317345310) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272217) (lf 9150593979034708475980) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 882780298319200264) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302681) (lf 927851485340483656) (lf 1302681) (lf 1302681)) (node (lf 4362543153) (lf 1080963973643681832) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1071979316391034894) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 792723698397610020) (lf 3375377) (lf 3375377))) (node (node (lf 837764100167843978) (lf 1080958476085461008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 9150503889449974857772) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 950373881993625642) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 8707691961886615994416) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 109964249595920) (lf 13355786375) (lf 13355786375)) (node (lf 11289668611578869858322) (lf 9297933715856727310360) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728659) (lf 1135017065582231616) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 639585917903945736) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750792) (lf 918841537910636588) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 67624059232299) (lf 927828389891932190) (lf 67624059232299) (lf 67624059232299)) (node (lf 137453853360330) (lf 9298276037806919712880) (lf 137453853360330) (lf 137453853360330)) (node (lf 8389566525) (lf 8781587002582412951560) (lf 8389566525) (lf 8389566525))) (node (node (lf 88255274378863047984037892) (lf 1008922877850550356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 138546787123240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 127558314950676) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 8781695104366632828964) (lf 3440927) (lf 3440927))) (node (node (lf 97318390292645) (lf 900822184887795728) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 927841584031383598) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 1004407182319927344) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539279) (lf 8781695110963702595632) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605869320014209030) (lf 878288798956634136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 134152768077988) (lf 1116976278525181976) (lf 134152768077988) (lf 134152768077988)) (node (lf 974871) (lf 1080987063388209216) (lf 974871) (lf 974871)) (node (lf 139104933028053) (lf 6789149491433807593480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691192343) (lf 138549404860462) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 9150539910550412492830) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1004407179635572744) (lf 942183) (lf 942183)) (node (lf 1024113) (lf 882783596854083598) (lf 1024113) (lf 1024113))) (node (node (lf 1035927981061849222) (lf 83567178874896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1135023662652096552) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1071979317867429924) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 1044926379994873894) (lf 3162411) (lf 3162411))) (node (node (lf 26941189316623) (lf 954873077803057168) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1080976068271767598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 1071979318806954034) (lf 7449927727) (lf 7449927727)) (node (lf 3408225) (lf 936856480001851452) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8707800059272789360708) (lf 1335431)) (node (lf 62125695688749) (lf 1135030259721961488) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1135007169977516086) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210993) (lf 127557509644348) (lf 7584210993) (lf 7584210993))) (node (node (lf 1679499) (lf 900809546275553310) (lf 1679499) (lf 1679499)) (node (lf 9076653869361651925142) (lf 837756396002148382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 9150666034429723279432) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 8707655911099364409352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119309428007049) (lf 112163272884288) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819316894) (lf 4295344168) (lf 12819316894) (lf 12819316894)) (node (lf 7315726437) (lf 1004403881503293454) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128457) (lf 113254932480016) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 1008900880973955116) (lf 128107668906121) (lf 128107668906121)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 936842186350624810) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 89620398407696) (lf 13221568645) (lf 13221568645)) (node (lf 91880723694654925561987088) (lf 918817891967893528) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353737) (lf 8855355991966666555450) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 1062972121565462608) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394254614662) (lf 13086752808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11511308769138242404392) (lf 86865713938462) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761931) (lf 8855446074954330406990) (lf 761931) (lf 761931)) (node (lf 8389615675) (lf 1071931485487333384) (lf 8389615675) (lf 8389615675))) (node (node (lf 15033680024) (lf 1117002671837872200) (lf 15033680024) (lf 15033680024)) (node (lf 1630403) (lf 900822184887795752) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 116009885581332) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 8707655926492527198244) (lf 3522833) (lf 3522833))) (node (node (lf 1053944578863022218) (lf 102258474074128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 9298086849239174463532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 1062965521945559082) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424585) (lf 1044931877553012784) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 113262784528400) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 8855256894083166552088) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 1080976068271767616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 74770817384456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 1008913530458210348) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 1116979577060065310) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 1004392885984198664) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 78069352267790) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369347237) (lf 1080987066810892384) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 1080973869248479272) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 792724797909237798) (lf 3178789) (lf 3178789))) (node (node (lf 130303739125925) (lf 1080966172666970128) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322785372643846045710) (lf 1008908577555300398) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104127590573) (lf 1062972119417978928) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 855785088431390776) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900803497552822404) (lf 918823944382414872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 9150485864056349065240) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 1135039055815114816) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 8560036922513145774088) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282175639) (lf 918841538581725238) (lf 12282175639) (lf 12282175639)) (node (lf 4362592303) (lf 9150666011339979096094) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1004417075240370184) (lf 1892581) (lf 1892581)) (node (lf 991329) (lf 1071934784022216718) (lf 991329) (lf 991329))) (node (node (lf 22542605918217) (lf 1116976278524854288) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 1117024657037197352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 950357389050527782) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 7674701309857208188966) (lf 3326251) (lf 3326251))) (node (node (lf 61026184060943) (lf 1135017065582231568) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 1135020364117164078) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 122607895019576) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539297) (lf 1044949469739221052) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 1071984262045827132) (lf 90119)) (node (lf 61027123585067) (lf 1135019264605519888) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843434569) (lf 1135030259721961518) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436235982) (lf 1044951124375568440) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 105015777091763) (lf 9298086838244058185752) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 8855355999663247949896) (lf 1728663) (lf 1728663)) (node (lf 991351) (lf 7231889363602151653384) (lf 991351) (lf 991351))) (node (node (lf 12282159239) (lf 918841538850160698) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 837764092583575592) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 1098994316682887176) (lf 1925351) (lf 1925351)) (node (lf 8389599329) (lf 8707908115977032499214) (lf 8389599329) (lf 8389599329))) (node (node (lf 31338833174537) (lf 86865713807376) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 1008900880973807660) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 122606687060006) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244337) (lf 792726996932493354) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 62125695688721) (lf 711652308303462424) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 9298239977124063477814) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194609) (lf 130856849883196) (lf 7584194609) (lf 7584194609))) (node (node (lf 1171471) (lf 954852741804097566) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 1134993975837786142) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 8855365009061525962828) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 7674647250169005228040) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288063580369010710) (lf 131952334995520) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592317) (lf 123151745138728) (lf 4362592317) (lf 4362592317)) (node (lf 7315693637) (lf 1004410478573158414) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 8781397866791225835556) (lf 3416479) (lf 3416479))) (node (node (lf 32438747488267) (lf 138546786926608) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262142083443769480) (lf 7822320301741961707564) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 1004403883382341674) (lf 16846282987) (lf 16846282987)) (node (lf 3375425) (lf 8707718980185845383210) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 13086605328) (lf 1006706695) (lf 1006706695)) (node (lf 1450156) (lf 1134990677302902808) (lf 1450156) (lf 1450156)) (node (lf 1080987069898670280) (lf 9150666026733141884986) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 1071984269629177960) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854089) (lf 94568939110444) (lf 26939175854089) (lf 26939175854089)) (node (lf 136901614297241) (lf 819741997895434270) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007643) (lf 9298167936022699835476) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 8781505937789120135176) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 1117004870861127756) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 109955995140136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 116010825220116) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 936838887815741476) (lf 3375385) (lf 3375385))) (node (node (lf 33538124898341) (lf 131948911902736) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802504260) (lf 9150593961442522431532) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873101) (lf 1099000916034355242) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440973) (lf 7674701315354766327856) (lf 3440973) (lf 3440973)))) (node (node (node (lf 22541666230281) (lf 131952334995472) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 9150422813661565763608) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154915848402) (lf 1080977167783411776) (lf 134154915848402) (lf 134154915848402)) (node (lf 13724936103172250566740) (lf 6789140484234552836104) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1243006692703223812) (lf 107214866432046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738222026797) (lf 7822338308443889827870) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 950356287525617672) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 6789194530728616263694) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512007) (lf 1080976068271767592) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738633) (lf 1004403882979688484) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326245) (lf 828753594928267302) (lf 3326245) (lf 3326245))) (node (node (lf 15906218149) (lf 116553870213136) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 123151745286190) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368015970476) (lf 950360688390766642) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424599) (lf 1071957873766400056) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 7674728344649111994430) (lf 1106053)) (node (lf 61026049777679) (lf 1135020364117164048) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434513) (lf 837769590544482358) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211053) (lf 1071979319209607224) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171595) (lf 1116999920173121560) (lf 1171595) (lf 1171595)) (node (lf 135802505339063) (lf 9298167903037351002136) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 8855365006862502707272) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 8781415865796572561416) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1008913531397734458) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309039) (lf 927836086473162792) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 950352989393338382) (lf 1990891) (lf 1990891)) (node (lf 8389402689) (lf 91263491948564) (lf 8389402689) (lf 8389402689))) (node (node (lf 26940786647049) (lf 1134993975837704208) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 819749694476828716) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1004417077253636134) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227955) (lf 8707655929791062081578) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 9297870665461944008728) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595533) (lf 954865381221597242) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 1044957721847988286) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863553039) (lf 1080971123556745246) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279136297) (lf 7600833264370896437278) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 8855392030659290234956) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933528) (lf 7674674271766769500168) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546511) (lf 138549404860480) (lf 10671546511) (lf 10671546511)) (node (lf 35738222010417) (lf 837769590141796392) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 1062965520066510862) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 7674611236765148987428) (lf 3293449) (lf 3293449))) (node (node (lf 90068884532266470469812234) (lf 918828887084204048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893214411) (lf 9298059827641410191404) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 1004407181917274154) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 801737494722134064) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 10939269136) (lf 9597689991) (lf 9597689991)) (node (lf 1966257) (lf 8264916047727113371672) (lf 1966257) (lf 1966257)) (node (lf 1745107) (lf 1008916274136809536) (lf 1745107) (lf 1745107)) (node (lf 1085498367650955440) (lf 1099008066416705644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1225005488064806920) (lf 900814494413422636) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 34638710399019) (lf 8855274911780210950174) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 9150666047623862812768) (lf 1728715) (lf 1728715)) (node (lf 8389615725) (lf 8781532959386884407304) (lf 8389615725) (lf 8389615725))) (node (node (lf 1351717) (lf 1008919579315667022) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 123151745286184) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 116012436029460) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 1098968476816998436) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416805) (lf 954863182198259728) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513101) (lf 9298276000423524368428) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091621) (lf 1004403883784994864) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408207) (lf 7674728336952530599984) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79790579942186610048679940) (lf 136352529055760) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16443138213) (lf 954846689523925016) (lf 16443138213) (lf 16443138213)) (node (lf 680007) (lf 1080980466318344256) (lf 680007) (lf 680007)) (node (lf 139104664576213) (lf 8707601867903835865096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 123158389325870) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696767532) (lf 9150512888952648220702) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 843877) (lf 1004403881100640264) (lf 843877) (lf 843877)) (node (lf 909375) (lf 801718803024461838) (lf 909375) (lf 909375))) (node (node (lf 100066766635142) (lf 774702701744422928) (lf 100066766635142) (lf 100066766635142)) (node (lf 1646665) (lf 1135020364117164072) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 1044957720103157796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 855775192826740774) (lf 3309863) (lf 3309863))) (node (node (lf 26941189349391) (lf 138546787123216) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1080973869248479278) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 950373882530496562) (lf 7584211023) (lf 7584211023)) (node (lf 3473755) (lf 1062953972912341052) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 8707908142365311565886) (lf 1597573)) (node (lf 1450033) (lf 1135023662652096528) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1008906378532094006) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 122608700391484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624270987) (lf 878304192522305566) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 774706000279437342) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 8855446071655795523656) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 1135014320964337722) (lf 12416393353) (lf 12416393353)) (node (lf 105015844192414) (lf 1135001672419213352) (lf 105015844192414) (lf 105015844192414)) (node (lf 1597603) (lf 950357387439915022) (lf 1597603) (lf 1597603)) (node (lf 7584096321) (lf 107756703416340) (lf 7584096321) (lf 7584096321))) (node (node (lf 57727112224777) (lf 102258474024976) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 918828887084367916) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 1062972118746890278) (lf 7449976939) (lf 7449976939)) (node (lf 3473719) (lf 8707691958588081111082) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 837753097467265048) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 1135009369000771642) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 1004417079266902084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113810124955787) (lf 94568939094056) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023577) (lf 9297933719155262193694) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885001) (lf 9298167931624653324364) (lf 16711885001) (lf 16711885001)) (node (lf 1121531562716496056) (lf 936823494652952584) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1843359) (lf 954873085252239432) (lf 1843359) (lf 1843359)) (node (lf 11806208975238779568176) (lf 1116992771199516712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1098994317085540366) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 7010555471708161441828) (lf 3408145) (lf 3408145))) (node (node (lf 1053944578930204834) (lf 1116987273641295888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 9298077842039919706156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 1004417077522071594) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 855780690384879664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 112161125400592) (lf 10134610055) (lf 10134610055)) (node (lf 11289920815357227327522) (lf 83567179055128) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1744981) (lf 927853678659469376) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7010402333927667777544) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023082331250696) (lf 927836092177694764) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 105015911276715) (lf 954849988058808350) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1004380791356112904) (lf 6510321749) (lf 6510321749)) (node (lf 8389501021) (lf 9002947931467330224136) (lf 8389501021) (lf 8389501021))) (node (node (lf 10773348921001831055364) (lf 1080980469741125716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 918844280247222312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 129756532932628) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 6494019617145101828134) (lf 3473695) (lf 3473695))) (node (node (lf 11879686315) (lf 918836583665713168) (lf 11879686315) (lf 11879686315)) (node (lf 61028331806735) (lf 1135007169977434158) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 950367285326413872) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244369) (lf 8781713125362212110384) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014209028) (lf 878301993096364056) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16376070322) (lf 1134990677303099416) (lf 16376070322) (lf 16376070322)) (node (lf 12618104419557378146326) (lf 1117015860944044096) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16980582645) (lf 747672308961034248) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691241495) (lf 138551552344110) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 9298113863140357341214) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 950367282642059272) (lf 942187) (lf 942187)) (node (lf 1024097) (lf 936826793187835918) (lf 1024097) (lf 1024097))) (node (node (lf 1035927981061849222) (lf 954846689523597328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1080987063388209192) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 950352991003951142) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195179) (lf 1062940778772791334) (lf 3195179) (lf 3195179))) (node (node (lf 61026184060967) (lf 1008916274136809488) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 1117004865827602478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 1098994319501459506) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 1044942872669356092) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 8781713156148537688168) (lf 1597575)) (node (lf 35737416622121) (lf 1117024657037197328) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 8855392018564662329398) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 127558314950716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1417349) (lf 900827138461597726) (lf 1417349) (lf 1417349)) (node (lf 9076626847213796245654) (lf 86865713889310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 9298239987019668127816) (lf 6510288969) (lf 6510288969)) (node (lf 8121032761) (lf 8781442887394336833544) (lf 8121032761) (lf 8121032761))) (node (node (lf 972878684850667656) (lf 113262784528448) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819284126) (lf 109955994992680) (lf 12819284126) (lf 12819284126)) (node (lf 7852597349) (lf 116008006680590) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 6789149506826970382372) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999369) (lf 116553870016528) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 1080958476085624876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 950356289807319082) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 1044928579018129450) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1351813) (lf 89620801110032) (lf 1351813) (lf 1351813)) (node (lf 91882494649641645491191848) (lf 954846689523728408) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8855446076609906966728) (lf 8855392020763685584954) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 1071979320820219984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113259295359110) (lf 109964249595944) (lf 113259295359110) (lf 113259295359110)) (node (lf 11511308765289750265880) (lf 1008893184392413214) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 761883) (lf 9150593980134220103758) (lf 761883) (lf 761883)) (node (lf 1007675) (lf 1098953083654209544) (lf 1007675) (lf 1007675))) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 927843783054671912) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 122606955347988) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 828752495416639524) (lf 3178773) (lf 3178773))) (node (node (lf 1417261) (lf 4295344144) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 8265096202707324796972) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016824881924623630434348) (lf 1062972119015325738) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3457353) (lf 1062946276330930224) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 116559171977232) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 9150404799263056248856) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1117004865827602496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 936823494652624904) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 1080958479508570156) (lf 3422724115) (lf 3422724115)) (node (lf 104466155454634) (lf 1134993975837982750) (lf 104466155454634) (lf 104466155454634)) (node (lf 8389369933) (lf 950350789967396872) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 738668408241160206) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026915284114751620) (lf 1080987068958376032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 1117002666804314152) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 950352990869733412) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7010555472807673069606) (lf 3195173) (lf 3195173))) (node (node (lf 15906218155) (lf 1116994970222805008) (lf 15906218155) (lf 15906218155)) (node (lf 12322920481182758551566) (lf 109955995140142) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127393965) (lf 1071972721602969648) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424597) (lf 882806686598266936) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 918841536568459288) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796967) (lf 9298059816646293913624) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 1135043453861691456) (lf 2023641) (lf 2023641)) (node (lf 16980549845) (lf 8781397851398063046664) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 1080963977066709046) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 9298239963929923944478) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1044957718224109576) (lf 1925349) (lf 1925349)) (node (lf 991297) (lf 1098956382189092878) (lf 991297) (lf 991297))) (node (node (lf 57727112241189) (lf 1134990677302771728) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 1135039055815114792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 1004400584578973734) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 8707718977986822127654) (lf 3457327) (lf 3457327))) (node (node (lf 34637770743847) (lf 927853678659469328) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412365) (lf 1117009263874179118) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 1004407182856798264) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3195235) (lf 1062963868517138492) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 1099005860212703292) (lf 155655)) (node (lf 61026049810447) (lf 1008919572671741968) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 1117024657037197358) (lf 44535523123217) (lf 44535523123217)) (node (lf 131407344877774) (lf 1044957721445335096) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2885804043) (lf 1080953530968047640) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 9150539907251877609496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 9150503904843137646664) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 7674611221371986198536) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 927843788759089210) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 94562295316520) (lf 4228341807) (lf 4228341807)) (node (lf 1990887) (lf 116008006352910) (lf 1990887) (lf 1990887)) (node (lf 8389599297) (lf 8781695092272004923406) (lf 8389599297) (lf 8389599297))) (node (node (lf 57728185999399) (lf 954849988058529808) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 1080958476085477420) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 1004407181648838694) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326257) (lf 7010555475006696325162) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 7379409281792660979736) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553901350691461164236816) (lf 900822184887844922) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722499121) (lf 134154579509308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 17043571204107) (lf 954870333990141982) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737953558553) (lf 774706001621647390) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 9150512914241415659596) (lf 15101272277) (lf 15101272277)) (node (lf 136905641238713) (lf 8560090965708674318344) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288063580369010702) (lf 131954482479168) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356228145) (lf 131948911902760) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693605) (lf 1004417075643023374) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 6494019616045590200356) (lf 3547567) (lf 3547567))) (node (node (lf 90067113590792198824411146) (lf 94561087356944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 8265042159511796252716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 116009885728810) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 7674728333653995716650) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 107214597963792) (lf 2617319431) (lf 2617319431)) (node (lf 16107577516) (lf 774702703086764056) (lf 16107577516) (lf 16107577516)) (node (lf 1080987069898653896) (lf 918844280247222336) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587504) (lf 1099005866588143720) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 44531361898505) (lf 107213926809644) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622809) (lf 8855256897381701435422) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388744587329562) (lf 9150666041026793046100) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16846250171) (lf 7674728314962298044424) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 112155286831144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 14160461844) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 1044925280483246116) (lf 3408153) (lf 3408153))) (node (node (lf 59926403964965) (lf 136347495284752) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 9298167914032467279916) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873069) (lf 950357389721616432) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 8707718983484380266544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 131948912074768) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273685835922) (lf 900803493190172696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154714497220) (lf 1117005965339246656) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104933028083) (lf 738665109706276872) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 10939269166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 8855355976573503766558) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401323098192) (lf 1004399483054063624) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980541676) (lf 792711603769704462) (lf 16980541676) (lf 16980541676))) (node (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 1117004865827602472) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 116009483075620) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 7010591501604692099110) (lf 3162407) (lf 3162407))) (node (node (lf 1062946280693907620) (lf 123151745286160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967695) (lf 131948912050222) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 116010422599730) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539287) (lf 882809985133166652) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 8560172060188781084734) (lf 1138821)) (node (lf 61027123585039) (lf 1008922871206674448) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395977) (lf 8855274924974350483510) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1098994319904112696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1400971) (lf 1135014318682636312) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 9150666008041444212760) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 9150512912042392404040) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 6789194527430081380360) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 1080966176089964602) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309023) (lf 1008900880973791272) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1004396184921784334) (lf 1925315) (lf 1925315)) (node (lf 8121098337) (lf 96761050169364) (lf 8121098337) (lf 8121098337))) (node (node (lf 57727649128485) (lf 94560953106448) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 8855274919476792344620) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621465800) (lf 1044951123167608870) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359031) (lf 8781442906086034505770) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 774702701744554008) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 1008908577555349562) (lf 123709085573321) (lf 123709085573321)) (node (lf 7583965233) (lf 1062972120357503038) (lf 7583965233) (lf 7583965233))) (node (node (lf 43433863667727) (lf 1116999920575774750) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136281) (lf 7822194193255813709854) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 9150539935839179931724) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 8560117987306438590472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12819095695) (lf 138551552344128) (lf 12819095695) (lf 12819095695)) (node (lf 4362575929) (lf 100059853537320) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 1062972117136277518) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 8560054952304818077732) (lf 3162383) (lf 3162383))) (node (node (lf 102815948431499) (lf 927836086473162768) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 950367284923760682) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 828759092486406192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 4496818192) (lf 10134560903) (lf 10134560903)) (node (lf 16107577516) (lf 8855211858086892765208) (lf 16107577516) (lf 16107577516)) (node (lf 1728707) (lf 1080973869248479296) (lf 1728707) (lf 1728707)) (node (lf 1085497268139327664) (lf 6272532570977943535624) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023080250851336) (lf 900827139401121836) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 33539064487979) (lf 900806791725056030) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 8389615677) (lf 8560226073697495678984) (lf 8389615677) (lf 8389615677))) (node (node (lf 10773096719422698307588) (lf 1117005970372755534) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172896167502018) (lf 131948912050216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 122609505796116) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 8707718976887310499876) (lf 3359007) (lf 3359007))) (node (node (lf 59927477755949) (lf 1080963973643681808) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 837769590141796398) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 116010288382000) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440975) (lf 8560226095687728234544) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605864921497911300) (lf 138551552344080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16443187365) (lf 1008889885857677336) (lf 16443187365) (lf 16443187365)) (node (lf 974919) (lf 1117009263874179136) (lf 974919) (lf 974919)) (node (lf 16980549875) (lf 8781388844198808289288) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080579607) (lf 131954482479150) (lf 2080579607) (lf 2080579607)) (node (lf 1423205656064114732) (lf 9298086841542593069086) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 876645) (lf 116007604027400) (lf 876645) (lf 876645)) (node (lf 1720442135784570942) (lf 828740400788733966) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 126456052375714) (lf 83565970915344) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453701) (lf 1080980466318344232) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820840) (lf 1062965521542905892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 882796790993616934) (lf 3326247) (lf 3326247))) (node (node (lf 61026184060971) (lf 918844280247222288) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 1117002666804314158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 1044951123972915250) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 1071961172301299772) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8781695118660283990078) (lf 1138823)) (node (lf 35737416622125) (lf 1080987063388209168) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 1080963973643763766) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 116012436029500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 89620801388574) (lf 13624500363) (lf 13624500363)) (node (lf 105015642742935) (lf 86864505929758) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 9150593976835685220424) (lf 5973385289) (lf 5973385289)) (node (lf 8121131113) (lf 7674638242969750470664) (lf 8121131113) (lf 8121131113))) (node (node (lf 14563877001) (lf 109962102112320) (lf 14563877001) (lf 14563877001)) (node (lf 12819316918) (lf 100059182383144) (lf 12819316918) (lf 12819316918)) (node (lf 8929278100447367282850) (lf 1004400582968360974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 114354578489364) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061833) (lf 4295294992) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013001) (lf 927836086473326636) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 1071979318001647654) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 855777391849996330) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (node (lf 62125695639569) (lf 83567179005976) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579145) (lf 8265042167208377647162) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 1062965523690389572) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955783) (lf 107213926793256) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279021593) (lf 819741997224280094) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 9150666036628746534988) (lf 14564270233) (lf 14564270233)) (node (lf 1121530463204868280) (lf 1044909887320457224) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100797081) (lf 1008916280780783688) (lf 15100797081) (lf 15100797081)) (node (lf 565315) (lf 1135007169977434152) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 116009617113108) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7674638258362913259556) (lf 3440913) (lf 3440913))) (node (node (lf 1053936882281627786) (lf 1135001672419213328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 8855364991469339918380) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1044951123436044330) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375433) (lf 882802288551755824) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 112163272884240) (lf 11208351879) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 900803493190025240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 954875276826345536) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 7674485120582419595272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 927848737165393964) (lf 1204243) (lf 1204243)) (node (lf 138001528610995) (lf 1008893184392560670) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321741) (lf 116007603699720) (lf 6510321741) (lf 6510321741)) (node (lf 8389500989) (lf 8781695088973470040072) (lf 8389500989) (lf 8389500989))) (node (node (lf 10773348923200854310916) (lf 1080980471888609364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 954873077803057192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 129757338238996) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 765703200144965670) (lf 3490079) (lf 3490079))) (node (node (lf 130304007577771) (lf 954865381221548048) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556239) (lf 102258876825646) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 1044957720908464176) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293521) (lf 9003074054247129382960) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110511187370119) (lf 878304192119652376) (lf 110511187370119) (lf 110511187370119)) (node (lf 16376021156) (lf 7822320290746845429784) (lf 16376021156) (lf 16376021156)) (node (lf 1777875) (lf 1135030259721961536) (lf 1777875) (lf 1777875)) (node (lf 16712114405) (lf 7231871349203642138632) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 107214598045750) (lf 10268893331) (lf 10268893331)) (node (lf 4362592315) (lf 8855446048566051340318) (lf 4362592315) (lf 4362592315)) (node (lf 942147) (lf 936823494854443016) (lf 942147) (lf 942147)) (node (lf 1024065) (lf 1044913185855340558) (lf 1024065) (lf 1024065))) (node (node (lf 26940786663461) (lf 1008889885857349648) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1117015860944044072) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 1004396186532397094) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244331) (lf 1071947978161750054) (lf 3244331) (lf 3244331))) (node (node (lf 34637904994319) (lf 1080973869248479248) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1080977167783411758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110620845065368920025317422) (lf 101160640282680) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473761) (lf 1062957271447273532) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (node (lf 26941189333009) (lf 1135039055815114768) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843385361) (lf 8855446061760190873654) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 129756532932668) (lf 7584194665) (lf 7584194665))) (node (node (lf 1679493) (lf 918823944785068062) (lf 1679493) (lf 1679493)) (node (lf 9076653869361651826838) (lf 900806791724859422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 9298276015816687157320) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554793) (lf 9002803816279254106120) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959676955) (lf 116561319460928) (lf 3959676955) (lf 3959676955)) (node (lf 105015844192414) (lf 112155286683688) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258181) (lf 122605076447246) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 747687702123823140) (lf 3293443) (lf 3293443))) (node (node (lf 89462576903014139050622984) (lf 123151745089552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7969930299079227113608) (lf 1116987273641459756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 1004399485335765034) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 1062942977796046890) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1613957) (lf 107212987154448) (lf 1613957) (lf 1613957)) (node (lf 91882494582086001678942224) (lf 1008889885857480728) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322191048) (lf 8855446063959214129210) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057856689) (lf 1098994321514725456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113260302033034) (lf 113262784528424) (lf 113260302033034) (lf 113260302033034)) (node (lf 11511308769138242289688) (lf 1116979577059917854) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 680011) (lf 9150666037728258162766) (lf 680011) (lf 680011)) (node (lf 16980599027) (lf 7231979435594699227144) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 927853684363739212) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1008908577555300392) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 116010288283668) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 8560118002699601379364) (lf 3227925) (lf 3227925))) (node (node (lf 26941055131685) (lf 109955994992656) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 9150539918246993887276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016824868412175078228012) (lf 1071972721200316458) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539273) (lf 1071953475719888944) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7305658333200028598407) (lf 116561319460880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 837753097870065688) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1135019264605519936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 6125057697579801018376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 115460667523219) (lf 1080971124496269356) (lf 115460667523219) (lf 115460667523219)) (node (lf 137451705688242) (lf 8855337962174994251806) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843423) (lf 1004393985495842824) (lf 1843423) (lf 1843423)) (node (lf 139105000128748) (lf 6789149494732342476814) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 30239724216359) (lf 1117015863829921888) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528711) (lf 1135017065582231592) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 1004396186398179364) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 7674638259462424887334) (lf 3227941) (lf 3227941))) (node (node (lf 11879686309) (lf 109955995140112) (lf 11879686309) (lf 11879686309)) (node (lf 12322920481182758518798) (lf 112155286831150) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9298240007368016167116) (lf 1071979318672736304) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473749) (lf 936849882932019256) (lf 3473749) (lf 3473749)))) (node (node (node (lf 900803497552822404) (lf 927831143637172248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930791) (lf 9150503878454858579992) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 7600977402648716738632) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 6494019600652427411464) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 9298275992726942973982) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 1062965519663857672) (lf 1990885) (lf 1990885)) (node (lf 925793) (lf 8781505941087655018510) (lf 925793) (lf 925793))) (node (node (lf 31339370061863) (lf 86864103194640) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877768) (lf 1135043453861691432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 950360687585460262) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 8560226090190170095654) (lf 3522863) (lf 3522863))) (node (node (lf 25841409253391) (lf 1008918473160097808) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1135023662652096558) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268774) (lf 950367285863284792) (lf 131957436268774) (lf 131957436268774)) (node (lf 3178857) (lf 1071971067906097212) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p30165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53c3af8825101e14ac86b85a90b4642cc86a50d7811e06ea86aced11da64094869c5950b7143460ae8e69027a3a5c0e58e5d0062053c3af88250f3e39e416590cf219a3a1a867c7730ece06a40d384f1000a0592866c2cb05aa3b0419182eaa1971d7c412879f05d5432609e81bf034d0e0e2548490852b18c42c541738aaa051c0ae8e69027a33e467d81570a32149c295852d1da23b5476386570672145c2e385890b161a7c1c1829500b605ca863c13d0a42055a35bc05d02e51abe357847d0d6d43163c28803904a200a861ce570ab6430602b8174a17f153c2ce86310bfd42f60a087670ee6059400281aaa1770cb411e50b98c4a3b4285bc7770ed631fa38cc7730e321e7417550b58a1a17fa859c6db1da11c5e38b800aa1634214768508d83f208f2840c6571da941be29d85e09047185c2b748138b56134a3c4c45508b23b1c393c339079e0d5a38ec3370a5211641a3415d828a05740de906f02ba1d0c74b853b1da2073c75a415d9d6a420476a871d02ba00a40208ec71cba1b4c393474d90521e22393c4590a523ab43a6881d01ba1c9a3a6c6530e4f09a475245c1821e0966393874c82bb1c747568eb521023b543a18e97028a39744098ed10db61b9c31282691d4a050c32980dd0b821c643c48259059e3a1c41181d902b9208e29a815b0c9e2f2a40ec66301d21c8639088228b83420476a8eb510263b4436d85231cba202c40e866308aa116476383390a820d5c1db85c09027397438e8ead1d6a420476a81450a7605740ed82691d0e204c7528141059e194c06e8259211a1e344128776a15f0ce41ab50ad80ba12422e0d0811daa3ad476886db0a461d0c74b85bf0b82164c3048623204a3b3c855c54f0bfd421e2a7858a9303153c2c447298f621c9640b88208e3b397475a803d210e07948408ed51da21b6c0ad852303b23a1c2cb8141102633dc38e845508b2115c763833906ae0edc2df880b0e321dcc84681ab059a0b44169808b010e3b042638e570fd21fac09787290e4a1ccc3a880cf024e260238ec7431d2e3ad4196803d210e07948408ed51da21b6c0ad852303b23a1c2cb8141102642ac0cc817f1d9e39e485685b91016203c38c871d0ee61cfc40f81ab0cca000c00482b701cd42b62aa90811daa3ad476886db0a46165c0a081450c12162434a8665103a1c643b981ab010e418472b50aba1023b5475a8ed10db6148c2cb87431d2e42ac3048623204a3b3c2a785890d2a199440f82f18e3a1e7c17850ab8b7208f4854880ca10f1d0c74b814502ba14d429d8ecf1da2188c0cc864f1621420675a908103b2421a854c82b0f05429e7698e5701261812852c16d02de005c28281baa14705bc850c5551d9d421e840853f0e863a5c0a2815d04de09b40078e5d1d5a3a94196814321420bac3ce8719210e1e2473c827d210542860a282cb0365420629f814520de204c74381410e863a5c75a9081211a1dcc13787191d5a1e7419682eaa1033a1c167908090273a1c3a18e970b2207b440980571cad204e74387431d2e05142c881ef02e2156c76947238e46204a84fc8290ecd1dae38e876aa13b165c0d4509b8bbe42662cf90978b42134a846c1bd211942567438e970b2207ac1498ec0a1271d9c4148780a1231e0411f508f866208f2846c1a90b2e0794768508b8ed242264158774a0d70514843815d09f613f48355087801a003c0b88505036d42162d181b6a1070374129508184da3a9283fc14502b941f629f81df20f705148375031828a168c8185079867201042a08352a0ef0ce4020854106a941d616a86048e87077c12247218e421d0a839c1df20e3051429a906f807a0572836c8290ee51e2e415878aa0d705c400b81b6a0d312a423247af904a1eba833c145008215040ae5065901e418e412875ea0c3015c0b8505f8a4e00c40ab505b8b5a025c0dc45e98b5206da2f2c5e509fa17a263fc141009207fc0b24a338e6627c6418874e818311d43a988270fc902fe05f8017018110164f8905b080a10441fd8a0893e328cc20289f707fe27c2519ca33190a10046464a338832103463f42a985660aa415a8a32855b0ab415b8a58a0bb3ad41978eaca0b7107c2098407194910164fe8a01080a27ba746c6971d193b16023854b02c93a3630f86d119a53a0e7418e8d1d26081474e4e8d83de07ac7624e839cfe3a340fc8e829cab025c2694e518cae14c43404e4f9ca2393c74181ed1ca9393e0fb81eb1c9d39467498e51040639fa82cc55b0b3a181a82bc81b0f79164673c8e9703d23a1a2c7c59109f6163a82ac18302ee39aa820c4df08560eb41f8439189c241021c1c39107061242829c5ab036d414618e8d6aa09f169c2fe43a78d8e1b1428b43a1874e11ec1d045a78b4e1694269504d896e0472825c7f30aef20b43ed45758aee13b42ba43bd87560ef2824c3b307ed411e3608516a08b12bc26f842f09d5410e2708361075a10a41f8504186c20fd281fc4df086a13aa81ec3ad07a140ee7388e8f030e3a62302c5a90375180e30285050c0540e608790378e9e20c43a248378eae1fe441b5035836e16ac2d684d2a067165c2dc503182ba003c0db502f8a8a16642fb502d8a62161a815c5cb0bb6145a814c6150c1e400a813c0f5024940967698ed10c223a5a811c09109a540860a08205059a06a280fc13d02a5) (ReplayFast.packedGroup 6 0x42c23d0c7a11d82055c0258ead1d6a0c8412d8b8d061a2e0a5c0c5a303691e86760815700963ab40a5815d1cd242040bc81930f4239e47678e870b36395c1018eb510420b345c050819d82055c0a590811d0e3ad441082cd160942060ab814b20b51e860ab804b1d5a052c0ae8e6902f206d473c85050f4120860ae88211cd141d6247811c8f4306cc00b81708f3b052c149855502dd195e2cc90bc857716641038087035505ce025815d0296099c32b827882af0aec73c815700ae075474381bd02e63ad23bac05702e705cc177875b10521dcc0a5817102da156c14990748b371554830417380963ab40a5815d1cd2064c850817082af0aec73c81d51d0e395c0ab8203040e166c760415783aa3a1c04382bb1cf206f40ae8e69027a3ad40ab817305de1d6c4148773035616642cdced30ab64392177c15d1cd204f42cd4173837a0574734813d1d820b340d38777104a1d7c0a8852703c63b420abc04b1d5a05747348eb5057639e40ab81d51d0e06f40a5813d03263b3c2aa90e51d820c8416681a70eee1dcc41288290ebe1e740b982ed006a078c7638ed1067214cc36d90810a2d0aee0ea8e87037a012c756815d1cd205e417782bb1cae13b602481ff027a1dd40b284ed09e2054412390e68eeb04f43b38769105220ac3ad877502a213bc87342ef82ba39a40bc81bd027a3b0413f8eb505de20a43ad859b8b36053a15dc04b1d5a057473481790f42075474390e31da6055c0de804b1d5a0574734905d05763b3c31c90aa85e30bc43af50e380963ab40ae8e6902f206f409e85990402153485e816310521da43ad882b0eea06ac00181728f4309ec8714799902e1e8215dc13d0a421a740a882bb0eba20ac3cc415783aa3a1c0de804b1d5a0574734813d0b26078c768852702ae39e40bc81510eb620a485e8ed319f233ec2d350e7810e07fc0d550e3825e0c7285ec2010a9a42f23c4c27f0f11055e0258ead02ba39a475a81e31da2149c2c9850503aa3a1c0de813d21c6055c00190e51d820c841668719035943960a5829302dd438e75a8593037a0574734813d0eb620a43b990e3035a0b2c86f50e38ebe20943cf804b1d5a3ad40f18ed10a0a06f40a580871cae015c0ba82931d820c8416690e18dae0bb286fc59302ba39a409e81ad059a3b0414990b282e706f40258ead02ba39a409e8157029e14840bc8ecf02e639e22dfc6d70b7d436e09e81790416058a76ac093036d0d5e29b86e085df1d9c3b987888097012c12d835680970574734804b1da20bbc0e88eb485df012c768815d1cd209ac76a852b06ae0b2c09e8eb50db6166c1775021801a397609780b8848f41b43ad404b848e0d5c025815d1cd204f416d82d71d6a3a1c760826b038a397476a80310a56055c3ad88290ee64084769863521b5091e67c8cfb21b2091a3d9c7ef0f65091e02581e3048d177e36585df0a6e1b4c76a50db849a012a123c14b048e168c04781b6a1af427c3ad424782ba39a47438247038a3ad2123d0db0052003474383570596012c0a5824702ba39a409e863f0c6a3b3c76990df0b321d6c41487730352080486b50df82ba431c73450dd827a055a86dc0a319f233ec81142ef82ae1d7c412879f05dd43661e384d2a1af05b473c50d5a0da06aa1abc04b029605747348eb506ae20860e281d11d0e3b4404785a321990d5e0ae8e6904d63b542958e5d00623ad4025814b027a055c3ad88290ece1dcc410835704ce09ec14282871d8239e43c48e8703aa416e04781b28f1307f416681a9034e13c4002816886af0574734813d0a5600c40ab8761102e1d040a580d701d2007c67c8cfb0f120d5c743478983aa433482d881286af1164763815d1cd204f4295803102ae1d7c412880f06ae14cc29c8ecf1da21b6c30f903286af11647638455004a00440ae8e690a560d5c3c483b71da21b6c869c5970b7d43462a88516a19b07540dc50a38c16434a410c04b1cba3ad41358ed5219a0574734813d0a5600c40ab8761102e20843af8825101e428c34b8ecea19f0d9401350cd8ca20574734813d0a5600c40ab8761102e208486650a38ca2141c27f815d1cd214ac85185890d2a43363698660a1470574734852b0c1218e431f8ed31da21b6c8694457866e11641a2404b9d2e0574734804b02ee39e4143814b031e428a025ce970096433c143814b02da0b2c0ae8e6900ae395c75a84570eb61d7c41488250ee61e7c8668e87219307b404390c8a19b057473481cb2199433e02582870296433c283816ea19f052c1438267003205b2859c14b0a0a14340ba801904cd41d67698ec1204316648104cf78eba42a411e46878296005c00f81750a0e099a025ce97029639e402581f30b2207d40f88e571da63b04049907480973a5c02588290eb63ad422bc15d1cd2072c22b826b1da9166e0ae8e690062397222bc13d0a560542025ce791d2e0a8c128814b02ba39a409e87670ee609ac72e8eb51daa00c40e5814f0ebe209440790d121663a1c86782d3059a0b4486a86d302ba39a409e8031029e1d8440b88210a5633dc86b81ab09e213d42cd816302ca1984331804b0d0e115c14084c70f2220b43f550d782ba39a4295813d000a0594279854b0cc63b3c22c852f1d8e00fc3c450d582ba39a42958e9703963b4436d8625206542ce0ae8e69027a3a5c75a81cb0062)) (q (ReplayFast.packedGroup 6 0x8d411989b2a1d71e940408e8f21d301940348a48a10b052484250e5861a0a0a4d3c233043a269a86cc44d21b142a622690a8a1c715ac250806906b6101c1bf50df88fe123c35850db8d1a15e435650cb8dce432c35850d98ce6119281dcf61033a40ea865c5cd0b8628ba3bfc7a90efd0a0e0af8282a14f10c41c8477d906a206c3be506989c6040c098504787ce02fa72ec44d20d12c56225834108b52c4e01b80a28f1f20c43c74b1186b61f8e41887e308e92c3e26f843b095e13aa586c8350fa3206c3e84b0b80ce043a583c67d0dc11e963d28b130dfa2c1a584c45109a52c1681180268dbf15e436f86bf0dc1263e21c84ea8dbf15fc36f8516916f11c408646df8b861b0436f48b5809a01f23acc7a90eb11e9658387a5131e1abc45a88b70dee1c0c3808b15161e2c4426f84b10afe15e427586b10c7a1a2c82386de8f27209c3c94b038fea2a564138748945f1a343458516931f2c1c5848a9516162c0c1628a2f01de1e9437b898f162a1f4485e881b160a1d543ee4b0b8f4a1bdc4c78b150fa242f440d8b050eaa429a584ce5d160d263e3818701161e2c4426f84b109d60fe421c84330876263c5858b0d1612430e1d580ab21830d6c1ed50bd8d861b8240fc825103d1fe63fc874ea17314bc2c550b1840e3efa855c44d08c942a61a48460a14f03d43ee50a1889a1182041c0ef0fb90206040800d01050a562a7852f052942562b182a30d694206033837ca0b719ac33b8516a04b096c16e4b0184b60b7a3fcc8310fe11e9658087a48f4f1fe43d35021896a161435a482f906220ba756c6c31d0f174c3714e5d8e0604d45874cf78d1e040c12d82c305352c0637b8b0690430d841d247dd85ea047c09247db8fb61ee641687b88f4b19d458a47a1904e1f723cec7db105a1d42333c6670ce2145a3c4c7f90ead1dce3a788310f491d9e33c84ab0d611d7e24f84e682a700d40a942b5856a129408745e9811e17a22aec55f0aba124235bc5a90bfd195e28e86970add16fe0a3855f0d6d1646288850500a205c2177c52f0b110b5e35385310b11055e29785e280970574025875f1cf21e74177875b10521dcc3b38ead1cd204f416b8e8702ae3b043c48eb482af1d7c73c879d05de1d6c414804b1d5a057473481571d2e062c16b8e870cae3b4c2c88b010eba20ac3c18767027a0ccc11e860903ce16742df81650a8617fa2dfc7a11cae02340218e5c85af1e8472b875f1cf20b5c3ce82ef0eb620a43b3804b1d5a057473481571d2e062c0a5813d0b7e024c76086051da607d42a6816304f60c5a3d0c75f1cf20b5c3ce82ef0eb620a43b3804b1d5a057473481571d2e062c0a5813d03e613b40248e8702ca1534769808f0c091d7e16b879d05de1d6c414877302960574734813d0ebe3b0414990b30d0e1e840dd8e571d0e0aec769855b02dd1e8602b816c8f3b055c74b815d1cd2072c75a47758b46023c0ee81b88ebf012c75681571d2e0c9c0ae8e69031616fc74381bf03d60bbc3ae882b0f0608f43af861b1da51d7e0258ead02ba39a40ab8e97031616fc74381eb064e06fc177875d10561e0c11e90b90ab6055c74b85bf1d0e07ac0258ead064e057473481bf03160bbc3ae882b0f0608f4304859d0bfd16fe0258ead02ae3a5c19385bf011e0b5c0258ead02ba39a40ab8e970316052c0d98605037606f42d1902519ee0bba2efd0a90eb916fe16b81571d2e052c0fc81f7214d0b5e0258ead02ba39a40ab8e9705960b5c76083271d6a072c86582ee89ff09fc2a690da86af155486042ef80963ab40ae8e6902ae3a5c0c582ee85af0b2c0258ead02ba39a40ab8e97031604f416a82d71d0e06fc177875b10521dcc1ab8ed303de16640d4435780963ab40ae8e691d6a055c74b8e87037e0cb40c582ef0ebe20943cf82ed0eba20ac400875b10521dcc67c8cfb06ae164c27784f10b2e3b4427f90d90bbd13fe0258ead02ba39a40ab8e97031618243188ecf0d3a15ba1abc1571d2e05747348e87037e052c09e81ad0352021c2c89095218505ce2ad85fe82af052c1ab815710423ad20abc14b02ae0d5c82d8e871d6a05cc768879d05de1d6c41484ff0b7e3b4c2cc90bd0eea39e22dfc1570c6a092a27fc1731da21e741ab82ef0eb620a43b987a102ae052c0ae8e69027a33ec72b808709da39e414990df05763b4c2ad863502ea180400c805d04ce0fc427f83c70bc505ce3ce82ef0eb620a43b987a102960574734813d0b2e05cc00b8085011a42040d5417382ae16fc3d090a10b2e1e741ab82ef0eb620a43b987a102960574734813d010e13b40d58e79040e0a4c769855b02ea00640b945bf8b2e057473485270f3a0bbc3af8825101e16fa1abc79d0f42055c0ae8e69027a0b2c16a8e871d6a0714177875b0ebe20a44128773101e0d5c76885270b2e06b404280871cae40842dfc3b70b7d0d5e3d082d51d0e05747348eb5038a0b2c3ce82ef0eb620a43b982d702ae04f467c8cfb21b20d5c0d38085010e42868108e568f3b1e840258ead02ba39a40bc81931cf21e74767435799f633e43d082d721b20b54743815702960d5c00b808d2103395c10381ff1da639e42ad829302e90d5e8108e57040e0d5c2ce8ed2a04340840514357840e3b4c31a85e506ae178a3d0c7a102ba39a475a81c51d0e1e840ab814b02ba39a40478eb503a2) (ReplayFast.packedGroup 6 0x45062618122a27f1b0c371513d86124472871c03f06a520d68718834a2772a548545139811a028a84ec431213944de1ad80ab21521eec1bf48b787020dfc22c88b6a26b11c40875133807601ea891c6c3224544be026807aa25b1f443aa51238dc61b8426985370b42178a888c3cd0145442e58791058ba63a1c2e684d107a200fc1aa51018a7a1b9a87dc69104be196a876d023014543ae28b90e7876217e41f750e58fda2002871c7d107b943562838680a0930e043edc7db08b503fe07f9048a19b1c6c854c7530f9e44ba852c0370146005c03d50a3895243e21f5c5a707d60ed284ec36107e1420e86d906ba22e1b82830d13317352e360828b8ca0bf12c4275505588f613aa829d0af0a7214f437250518f8e1f7a07ec0fd004d412612e80dea07f14f41a95035875a0fba76ad01f0bbe090a762c0fd01bd3a9625784ea9d3b14cc1a94e69894e13aa1ecc3ab07b12e8624686b4973f14cc1a74b9d86c20e72581c2ab16052e6601d8462972f04145cac05309212e4e29b85390d5a12341ce4b8d81fe009a5c0c3bb07b243cc3e049a7889a4412418c149206920b634490e49057138c8284829844e43b2413c227134d054e2968152904b0524852481b8a36428a40cc1491701205e0a490cc856704fc87342ad85660ab240ac18120a920360a190829013062476247fd828242723f7c13d20bd058609f816084af050c12b425582860952129c14304a5059609f816482d304fc0b44163827e058a0d5c1410355069e0a081a6835b05040d641a9828206a21a1c33706850d1619b8344868f0cdc1a34151827a054222fc44b08bd116e225845a82ab04f40aa414f827a053a005c82500151cfe412873e8e57209439544f9905613e23d6c82b0f591d76415875c8fdb20ac40647c790361f1a39cc81b0e711dc640d87708e37209c38d47e5905a1f923e1c82d0f851f9e41887e68f471e8c40c47eb8f4620223dac7a30f691f5e3f787d68e631fbc398472d8fde1cb23cdc8170f351d0640b87408e2f20a438b47e990522052397c8290e5d13e63fe84f8898f1fb426347e78fd2131a3f2c7eb098d11d63f384748e371f9423a400b8e36002a5c1c1c90b2e050436b903321aa202a553c54b02cf04fc0b34a47895242a24d4c4b922211c76019871c86af051c1ab42bb82820aea465c1491da923260a390608bd305242f447cb8292414a3dec4e1209118160a48604869f0ce41a7435586720d5232dc4510cb5037e22980de82eb051c0ba41b3829206ca275c4df09d505c60a3817082df051c0b7416d828e05b2233c44d08cd118e2268462876b0cf41da435186720d421a9c33906a50fc627083f086d70cec1b541bb829206ea0dac149036906e60a481b8836f05240db43f389c20fca1f7c4e107dd0fd627083f487ef13841fb477582ba39a2025c04b1d49099e0a582668e9f0c4c834474982921dd22cdc1470b3517860e9906a88c312bc81f42b78f4a291c4648461173e17844d48b0f172601ac25282b709be04d44658aa70e8a1d2c07791011062206c275874f0f7a11ec25390e317322e5c3a48b950826442a3a4d041014a2e0c09445e188c22e7c37c8b9c88c3137c52387a5096213ac4d4813507f201945538461161e263c2198b93172a2e5c251835b075602ac1ed87cb10621edc399874506fe034c0cc88ca88c3291c26f84b1026a2a9c07787a5135201942758b9d049e08dc5d08b93010215a474c846105460aac5c691130d1e1ac4298858b0a0a153c2f08e9d0c1a3a6a230c7a509be12c44d48b9d046e291c032824f09d604d455380ef174202046728b930ad23a6425183f9119643ac3a4874b0d4e209c40d87370f7a034c1c080ab067e2e5c230842b21f52e861fc903f085e2e545cb83ab0156034c39988310e9e1f2c09486ed07b9232e09a9135021d232689688c9224504c6271813091932e6c37f8b9d1192232c37a8ba10dbf19d436f86aea26b03bc5534465895611922c1c4b50cea1ac435786e10d1a160c88b4465889a1192896d123173644b4899c6f5174144c61b18490a25f048c33cc4c307b5119633c8464960703cc24f810f16061d7a896d12b148e1e948968b9300d612ac3548b9909aa0a8c24f82c3171a1b9c079810f0e921bfc4138b9d0fea174c3af840f172944b625a912b9192232c89386ff173944a625a85850d59449e33a90db0dc2173488b5125806e01e2891cb9b22431bec5cf45cd8b9a19ec373438b8716124288fc4591bc1263e26f898e8f730d6c1de837d0f721f0a88ec0ef0249446e33a86b0a2332a5408751178d821afc28b47bb904e1eea3d3c5cd222d1d5e3ab87a7066943f633a90fca22f170c28b4bc58dfa1c0c5e2478d904a1e3288ac5d30dcd444e347867505861ac2888c68f058a1ad2887c675058e1aba886c5b10dc5442e2b5806906820e02884c4ad21f1441e87987b688bb112c22e510588c242a41a585e2a20743cc399510187f22c3c219843922022e4c5cb8b950f6e02ac1ad90f5875620c487a5101961e10cc5c990e3172d436625590d8a1ff1a3c16286b0a1fb0b1c8654273828a09ca5c1c311170543ee5ca834117311c7e00587ef0e3d43e633e90aaa1ef14bc28b47a9861e409a39dc7a90e7539f654a87369cdf3b5c737817d1cf943d63e583daa1e720c43e550f18d8643be33a86e0a1db))) (q (q (ReplayFast.packedGroup 6 0x18446e28d5b03ea1534598804902ca427c3c0908e9b8b2cf46b981d51ac647e46e28d0896db2db48fc8d091b7a07546b18d731b8b07ec59089909b7b13845b54b6d83ba35c40ea8d631ada188c0de84e109c62cc46ad8d6d1ac607cc59091e496d716a46e24b3d89c216a42a78606966302fc684407783b201da552c0930c092a8e27084df16d610045b147f989c2137c4cd899f240210242eb89a080ef07940ef87f91bb6374403b84e10996138c5518b3104da1b946f186db154a26940558b6c9663374426582e31b920b3c59e89949547077c3fc84e109c6264e05f8d1292ff1fc45a147f980ee07946de87f9154625fc5988993240a1a148b78995166f132c59b52059662264c05084e10912137c4d192010586481421f90210885481627084e322f702fc6934b3192fe138407a830f02521d544f887d10fe202844cd89992402135c1d584e708d20f6a4bfc4e312fd2a8e3fc84df133d1fe66de807703be079426f8aa30ff2047c18481270eb220e490292111662484c3428b77058645ea90ac48908f247fe8ff86b4a2f7137c3428b7708de11cc2708b6b09121bac8bd840d080e2dd48108b58a427047c18481270eb220e435e84df0dde07bc592521189c2137c5b586bd09961a2437785eb0bda1b8c5ba8b790c8e192c3788b770142161421f520589961bd438186e316a547fe358857920b545be08f8309024e1d6441c86bd09961bbc37a81ef0dc62caa5a1c49522dd1fe60f284cb0912137c23c87f9167e0b8c13682690dca2de437886b116ed1fe60f284cb0ff20bcc0f582e116312cde12d82e28ff31fe459b86f516852cde26586e28ff31384265847905c6096c13686e521561bd45b68b3716e6102c07a849522de1fe40944aa383ca2a8a6dec07703ca36f48ff8aa389c6137c55184cb0dea1b8c55251ff89c2132c26f80ab16d61bd43718b6c964313842718a9701562c8259ec4e109c62a6c0558b3c9b8b156c3034dbd83da26426d2c99f0dea269203bc07723fd2a76136829a80ef483c6d481e509c2137c24584e308f2026405092051b6a10fc6de8da5023a0cb403b8a9d1692265c05d80ab1a1d36f66d48dbd0996138c134826f05820b8c6e286e506321b6c6d6832316a5483e26f84e30275483627084e3017d482e0b292098ae2481e3f5876ea40b138427192010192032c6878ce32407013405d520189c2137c4cf899b07fa26628ffc1d903be367a8f3c08703da479c11d51fd8ab623228fcc4e109c647e28fdc4e109c607ac0fb8dc11a6647e604991f780ae030a8f9d1f31c0e37340c78d64a3eb12e435a51f3a3e6375c0c98d62a3e7062c0cc8d6c80ff12d425c807ea3e300b480f51ef80ba015c1f851ed8b46075c46551eba0ca16ea8f4c59903de08fc8f3d19303554796024854b212707cc11f909302c9478e2558673214147862fd836707dd477e1c9853300760d528b1c40122c5457624b915ca3bb023c0dd51db807614cc1c98352a203168c29d81db0bc53d9e0af830d1ecd39ae8808f3f1e4606147355101a20205e40c88e7aa2033abc0bd8f689e3714e48804e719ce2063c0c1819b1cbd39c678d819502fa39c278dcf1b1cc53cbe7978f9d1e8e06fc7dd4f2fa3b607040e58f2ea3b73ce40e28f8aa3b305f40a851d782fa060c79951d58c620bba8e9c3cd08853cd67c38f35038a3ed28e8c53b20fd473e7b682031dc147360a38175003a40aa8e5c73b0ff5462624a9188a39310ac27551c78b5206d278dc1891e3547161ee84bb09cd02de05b80b5004d470e21f91c18c9e0f9c32351a3a3461fca25fc7550fa21d4c055835b0e3612fc1ed51bfa0561b8a8dec3b3004d46ee06f8026a37300fc23151b7811a02f28dac57123671fac3b251b18d120a023dac7b5068546be2ee86e2a35b15c403788078e5a201a8d5c3e7088546a61d583dc8203175437140fd820203f23cbc7bb0d2e0dea3c4c7890f2d45ee8bd812aa2bb13641a0915ca34f06fc0e681cb1f3d46960e281c71f792f3e8d28bcf06220c1c5614bcf956e0c245e751a5861a0c0c1878ab8870f0e541c384908aa7154c2a88490a3471f0c1e051818a624602178c2f102a146862e985d50145467e271831e88bb0d0422e519d8df6286a8cdc6c30dc6465417151998682456a8cbc08703da069a8cac1dd2109464e8448782a323019c8c7c3411d7d46361b08431074945d68ba839ca31717ac32351898ff245ba8c3c5d307a1461625a85850739460e0498026a30314bc373517f87ce1112837c5a320dd45f632084eaa2f744b41ef5179811e06da3c7c78f0e8945de0289124a2eb00ec8575173867a134a8b8c06901a545ae188916aa2df1354273516d861645ae0548128a2d30c1409351678a6e45962ce8516a28302ac8a083dca2c702ac06751618156048a8afc7af068544f608f913c9737019458147b58f6a1d9215bc2b702722e6a1b5c36b0921457622d90510789456e26c83bd20a2116a8acc7e70f8145168a28122a2af14f41a75121891a0e92830c36107dd2e6e5cd912120c144ae01f8350a243448415b84b92255455629e8354a2a702ac09343d986b60f628a8c05702e9453e36186e4a07b10b481e514d8e2e1ffc2b7514b8ff2139a8a4c2650cb515062a090aea28f105c2734e5184e2394413c514588e20f6a886d10d0781450e180811f204d) (ReplayFast.packedGroup 6 0x1e0c3f3862704792a8e27084df079a18cc22147e78a4205443ae87830fce08fc313c62d1b6a349c2768d8c8117138482c400783ba00a44c98b31037a138426f808f1a4a1d6c3b2875d213e1d34391878301162a8c0038d031c9233ec69981f303ee365c7188d171a7a18243134d3d89c2138c1218aa1815202b45504d1789c60cb418e82891c19001e04784e109c636f40038cdf03e602fc66a40078c0a0b2c2d484e10c0e150c30186091b7a33ec0038d0b1b2a07dc2938d8705aa35f469e825509ea4882003c2cb03e607c469082d51a2e34f40b3800704a534f6271827b063933ee27084e324052a8e27084e31c4a33c46de8d8503e6480c68f408b837a138426f808b047a18242778d031c92189e31186271c8a38f41cc844489df1824243c4e10c0510f66c88de31a550c9e30484e11c42389431185a90bfa153c70e408b837a1384271808b064e38847128e110a4e16a46de8607063a05446c2854304f61d6c84f8162864f138c27080bf037a3494196875b010a427c18d831d036209ec0748dbd0c06181c3048543047e058c21e40e989be138c0448e0c8117137c2718323048e121c678402989c2138c05f802881130b0409d408589be138c67984871bf900a60de8b31132613bc01481dd010a03a426f84e3064e0224045823d19f60cb4692875b213e486c5514d25829e054401885271aad33ee7108d1f0a4e486c66cd0d702a11f9e3f38d1f019238623f3c4df09c60cb43f380c91547121c68d47e789be138c7018487822a04ea045c1bd13262cc4277802903ba0214074808b064d10f65908d0a864f33546808611164208fa045c1bd1662264c277802903ba03a4044823d011608fa044c4e109be18243088617011211141cc8e42811706f45988993005207740748b210115091e19183271bf5022e68f8323011503a60fd920d1a5e347c293859502a21d943919222810b07740de84e109c602140fd80bf005a053c3b287231a5e487c68f408b89c6483468f8d0b1a420cb418e82891a3502160ee84ef037a13842718085011208fc06280cb22f5022630e86111c7502160de84ef0142138426f84e30886182411e823f018a0cc405f8d1e80532cc44c984ef042a01dc0de81e71b1600a43ad8763213e41b43d9872d01d2091c01a8089011610f41ba87e709c2138c6da8599057606ac6938085000a48048fb8d8c887b362c27084e30fce10f406280cb1a4e023405d804300ae48046c6443d847e01bc30e80051b6a0b4e2cc81aa81170184270848709be11e41cf9205074502260de8247006a14b42d884ef01160db491380888117362c0de843d06862a8c30e82d3079a022a551c1bd087a362c27084df047e1f9c0458407083a32ec2eb8ca28fcf138426f83cd087d022e27084e3011510f66c584e109be138c1db82d3047e10fc04584e109be105c200841319150b4e6c584e109be138c304861d087a022e6da8cfb0b320aec0d58d27010a480a044c24706da0d141a1844b09b20edc6c584e119b2166415d81a9035602140458089154618741e087c10fce0b4c68f8cf1009a02f2551c23f15460f043e086bd0fcd33666718db9073236d430e823f1547105c55142479a4a16646d840e9805200fc1e785390e4e0d4c1b680e9244e091a014c14f00520542123cd8b0a7200fc1e783531a7a16643ad876120da1d040d580031a963362074cd8b06da489c69e8599005a03a4123814e9a7b36e46a78d3ca44f148430b8545236a0542074c36d1b1600b40a787610ec61d943a0872d0fd603a429092258c2e48462a285709b17138427181ef03ea07ec6bb8d0f1aa7015c6e240e981d236e46a7c38d1b6a1874065823e81d30db422a81ab01d2001403780cb1aa60e346a74d2589c2138c6d881ef057606ac6928085000a48048fb8d8a9a9700fc1e7872706a6115469e81ef01d134f667183931b7103a60d5800901d100a6290852d0a3200a401680311a960f3c1a98cd999b20e4c6a944ef837a1e143c0906320da053c0a88003006213bc2938d5703ba34f40f781aa9327264c0ea9210a43701241069200a4232cc44c992110eca1c8c3ad906d243606f427084e322de36b470881e31c5e149c9128e31057602fc690522589c2180c30486d72065487e29392198b2a488a8b7c4e322de0c724c9cb3100ee06f427084e3243e079c6cf92190eb6427c83689931bbe0aec689808d0186015c0218d79040248024c9c4e109c641646bc84ed1325487e90d8b31037a07746ed852702a21d6c3a68dd309c60c7418d827b243d488e30692218dae16e290fc2cb05aa37244068d40a43b0b2c870521b89960bcc90b82df04b6486c188830d09c62a6290dc4e3152f2c5c1878a96a42f486c1889216a437486c2718a9aa4370c1c90b5219829e00c46a0521789c6484e58c8309152d48460de814f02a200c429381e31aad378e02481649a13137c63d86f518e52cde6b48d5f09c2138c05f8d091bc6081c59b831b13760b346b55205879a18f422152018a9a05928f4c4e10c62180a8f2c08723d145be59b831a966301dc5988d5f09c2138c6b480bf1bc6342459b831b1ad60b3410189ba9bc7132c271882b063a0b845ecc4e3179d26ee27084e315722f6405589ba9b8b023405d4b3180ee2cc25b6c6fb199d2cc60ea8d6303ba35c46b481bd09c2138c5b68b3d1ae6)) (q (ReplayFast.packedGroup 6 0x2b041878bd4864f024c67d4169864e1c640b480071a3e37446ab8d011c2235e468984ee9aaf37446d88d571bf536f602b816c9af3001c2658e1117b20b7c17081af04d247e467d8bd29a2707c40f58d8523f236a2676cd1319da33f26a9ccf3033638b2697c32303e21fe2689c19b032e381a687cdd30996367c17082cd1a133424123c2fb048d342627187f906222b22680c719000e138c18d916f035e47e467d8d0119bf2f4c6bc8ce702f6358a5e9cbd302ee060466d4bd399be06346ad43278e3205a427084df09c602fc6898327063a2f4c19680891a352f4e00381690e32138c27080bf1a26354c26f821d043e26ee37a89e6864f344c690832313761fe40f883271b7a342a3fcc4e30ff22c0455e49bb9a42132c68782e103d61fe238cc16909c2138c05f8d1f03c61b5c69742e78d961bcc37b8d08834f1bd43798c0082d32f4c0b487191c22069c2658dc905c2138427189bb05ce2aec701cbe1015626f25e9c1690e3238440d384e11b9236b410381ff1c62361c82c8bd29b9337247084de98b2a16ea6e4c1d717a71b5c717471982d21c6454ec4e305f60c1c188830d15922c04562471982d22a745808718957b26e455d82f9156d26e617e830f17a11c662708719061e2f4c05589b88e33137c2718718953b137c27189bb06121c6637a8abc848f138c17b82fd1571069e0b481bd099637241708e03153a374c6e88d9f17b20b3404384ef034e091c38c4a9d82d2372470184cb05c22a745ec84ef048e1fe254ec169000e384454e8d8702fe05dc6fe8d6b04de383254ec1691b9236b47088007037a2a7471882bb0eee1e346f48e0d8da638ca705c3d5205d37a67058d651ad609ac0c7818d1a9237a46c580dd059e09ec1294e0b8912122c137826d053637ca54ece11000e1384244848b1a9e41642ad8e2f02de1b6c719826f1539380e70181f703da36b2701cdd30406367a676c199033633b26f9cdd31bfa05fc0cb81991bc7362c6c34dc982d202940038d011a9e0c9c37b8d529b6b1bd43788c029aa7137c3c544ef85862c042778dd31ba20c943fc4b0189962c02277c4ef1a831bc45f444ef865613ba0b4c00709be138c18e831b22de09ec165825b1bc60a246808d53167a36d46dc81691af2365c19881fb0f1505a626f816903e60cc43c5c6f517c905a60248dc91bbe08342a681691a821da43c5880c9b7335a46e881771b0936d60ea916e9aa734940eb8d531b7205f46da8e1c9bc745bc271831d0636096c68082709b9b15545984d65a3e635946f98dcd02f206446f14d65a3e6358c6b2817f032e356c6ca8cda9be705dc0c5818d1b0236546764de3a3e635e46ca8ce69b8301440b84db99ad21b5c6b84d8b82de05b42aa805119f935f6028816c9aaf05fc6c24d01800e076c0e98d8b1aa635cc1378db11aae35f40cb81991a0201440b885551b6b1b5c7214d018dae34026d8cdd11bf6065c0cc8cf11c3a36560288d8d8aaa05c26b9cd731c521b447104d8b9b163744710817f0da237ec1378e289b17355c0bf8d7304de35f636b8e0a9ae71b5c3698e4c9aaf1b5c6ed4d539b0a1b5c6ca4d4f9a9e079c59e8dbd1a49353e27091e920b234966928d4f1ab6063c6c84d4f830605dc6b64d259ac6375c0be8d78964334945904d4b9ab607d46b94d3d964a1bd45954a9986220c3454c4d2b8df62ca2692c4e109c62a82190d0d72435091e1238dd10642373268bc4e305aa0c6a193cd170117022c0fc83268117022c6e94d179a6638c40fb8dde9a071bd456b4ce38a56194c3304ac385fa0be417b8ac299ab0cbc1988dcc967f138c18e4b3182e2007428b416b82d60a72551cdfb066637424c9c703167d1fe62718bd706122aea3f3c4df0dee2de2313cb530dea2d3221ec04724010c9e107820b1a2647e46bc408b83f607d469091f91b0d01de028855b02e100a6195823a800f01dc59889930052001c0de802d029e1d6c84f906d0eba1e0c04587610f32138427181dd011e0c9c21e8221018a02fc6978d331a3e4874302443d837a264c0148007166200b40a7875b213e1d743c1807720da022c0ee832709c2138c21e85a91b7a180c30386090a86090c17d84ef063a09ec0b383311b09059e023816689df0cc4708443d837a264c0148007166200b40a7875b213e1d743c1807720da022c0ee8e251c9210f43128242887b138c191832d1c6203a6074831c864f10f411d823f06620c9a21ec4e109c6031405f8d331a3e13bc847408b842a04f40de81e70c4e022c3f387f923d2483421e80c51a562024685443d8b3a47a427084df047e18242fe8543087a202431691d31b191fe62718e251b2e011c0b0816504f613c40d482cb059a0c6471847e789c2138c6a984e30ff238943f38d328ff313842ce855b0bfa1824319823f018a032c693408b89c237048f48db9101241646bb40078052264c10a8b3100ee001c0f3808b0c4f4834270862720b21fe468781e91a151fe60f681f31aed189e6e081ed1a65022e0de808b1b82389468181bd241a34cc2768d97006e138c3138e450a4205443ad906d0fcf432416582cf059a37cc71882930631189e028807d073238f406487f88117138427191e9011636e431380bf1a55189e8f484e109da41646c8408b89c2022c671920d19aa13b482c8cde81171384271808b154602fc29081510eba) (ReplayFast.packedGroup 6 0x3a6479c817b1ec1358e19c833b2309353e37f8d4e9abf12e48894d5b8972113c19d868f01f612426abd1890249353e6a785169aa71b0c2694d4f8e02248a6a5c91b0682247a40bc08f102d35262188b9c9a7319cc85e4d2f8a9e169428b4b0196023742393c00d002e028a194c3290e4e072c0e88dda8e4f358c0e78d70848f00fc29c872683d707ac0038089056e091c6978dd11ac607140e88d9f0662376a697c00701120adc1238d2f1ad207040e78d5f066235c2697c1eb000e022415b8247039606fc19483311b5134964f38c591a27104c6264b3792462a7637d892a848f001c123803d20fe13f400391788b2331ac37d8c6e848f001c123803d20fe14ec04484cb0dc62cdc26586e3028a13f4280853f242a2a72123c00701120adc265826905c616441238d12953b35cc54e4591899609bc13482e309c60c6416180890996137c37085909a431bd46344d139c22132c1708d129a17138426f91d299e730bc37d8c3291e723cc47a851699bf155429a907f001a05c25ecc5a911952f562fa8c66901302a40568aee8ff3333437a8cd28663023c8ca4089811207ac19847e78296052417144898b5e145a173c04921250a6e09f8808811302240f5c007048905a612d831c811302243f381eb05ce02241618d7d19fa0a6a044c1eb01121224135816885371fe414d44898996138c68582de85cf022400384cb007a09a483f82e309fa45e20f5c089000e137c0f587e721e212248388cdf05ce0b1c2c280808913122423c86ad04de34925e0d1b30add1f9e04490f10fcd07ae04484cb03d61b841358aa385c6023c8cd408989c60c6c04443299c4237440e68d688113022419449938a7e41fa044c0891326001c5ec8d13241e0b1c08a8cf31a922a8c6b5818d032a374c71684cb17aa1b8c0f54aa3800e132c23c803d20ce09bc83f90a11c5638cc29d84590dca2a8c5e04d139a2638bc3a48dad038a35ac68bc03d23a1344e0e481d11b5a35ac04781b9007a343e27e907e97b30c94044c4df09c638445ec80890651264e90b8e11000e137c3d282e5132506ce04781b29a170a2418e4d09851233f62aa816e99e31c0c5e34ced8e062dda3f3c7030fcd339e08f911c99b714d466ac03920fd0ca61948e11065e37f2194c325065237ea5ffc5050bc52f5631f824e85cf0b9c3808bd38e06333a5c1c3d514112cde17384df18ee1bfc63d4b0199e206346b447f98ff233f40c68d6c8ff3063c3fc4abd873201f23cfc79f0f1a0952551ce330db638ba415c6fb12c9164654e86f109df1bd463a433199aa2a8a191c92f0dea248a14dcd6319ce06546eb416982d207ae37b8a9c82d3132c37040e995aa0d04567408b80a205d2042c5970355001e00384e3010a03a4191808b02de05b414d855500a20c746a9408b811605a4134832301d2021400384e3063a132c16f8bd91b0e060c0fa81e91c5a38c459e8dac82d30c8c0748085042a001c0b48df303f207c40f5829b1b02365c6bb8199167a364214dc1f919f647ea0b4c0e9233e001c0428323011605a4265829b04da0764171432381d2022c0a2808502d2001c26584df066213bc8cf832304da0b8c0ed81b10dc62f5460288f5242a1bfc604432381d2001c0b4808501160cc419144ef800e05a4042808b01d20cc410a84cb1be62f6427782df05c209b40ed86e486630cc4265847904d209bc8558b3f05be2f646c38e331a9206040c18cf31c5a477c71584590dc22ffa198c4e302de05b42aa805119da09a418e84cb05be2f646a9432780a201e2191c4cb091211e435886e117a90a6e10f84cb091211e435886e109be467451040e98116056c0a28085000e03a490782c1053607648b7429b8912122c580829b048e097c6fe8199032e38b467985911b9903a619182c301d10c8e244848b053e0a7468b916e81d3022c0b484cb0912122c134826f054245bc0ed86e51539022e0428215000e35946a7808b1b7203a4161832302ee352c19884df05d90c8e0038085042a359407482c301162f4c6dc8d4f09be365c193833105db2f9437d8be881d3001c0428215011636e46b28169037a138c0748177063a361c19182ec864f07ec0f78d0b064e35da176c4cb1b0e2f6416582df05da09ac3cf8d9b1a72418c295803121b903a60038085011608546dc8d5b09c60c74697882a8117022c0b7816d0aaa01440748d6d0ff3066c66d40e9831e06346c5408b842a35941448b01048e35ac0c7818d0ff10216045916f03b2022c8b780851a2e09c2045c0e9010a001c244848b1602022c14f82471bfa35ac0c981910ff338b46ca8cf281d3021400384e3063a022c07487f91bf635a40bc81930322362c6c240e99bfa35ac0bc81930322378a045c1df010a001c6e88d6503b2343a042c0070996138c0428dd101d20c746e98d0f048e0b7c1348d4f1bbe022c55e40e98582483a042c169000e138426584e301d2180c31a86390dc6021418e82c3153b137c54e86fd0e06334254ec4df18ee1bec63e408589be138c04482a319f62a747168d870312021254eca9d09dd03a62718b37054603a47128e310ff30c9454e87f8966f138c270824d017e182426581df03aa078c59b916f05c2091c7088e2f1b5a34842938087040e2e0a680c5ed17f5091e1238d09060e1fe267dc55b02dd2f5626f8719980a1bec60544ef89c6)))) (q (q (q (ReplayFast.packedGroup 6 0x49da4bfc40b0e2b4a0c4bf43498e2a287a187d2810dea0c3c1a4927f0e0624bc9108c6886931bd437d8b56861f1bd493686fb16ae1c0c4f680ab08160c3c60d868f058a26a4810856316a649f4034849d06b60dfc3db90f325061bb41ef430f881602ac38180f50d120c3c09491410fe22d0c638834924fa127425f5221875a10b491092430afe173c327928581420912941c40b0cf14a063819274a4ff1c0c496527d8e06314a5abc70318f926764ce806716ad49ee8788a8ea4f331f43848c78a4ef1bfc63c52758dfe1bd463d52738dea29d2938c745021d3e567ca8b42a4df169c2ff526d8242139409d5141881627c487986790dda4502416c2ab105949ae37a86ff19a549a60329268821b01ac581406380c6038c08652698556043a910c6c70bf24882933c01d00460cec05c83f0a4cb15fc3574679a1e627c40558129024e11c433c525f81de04a2910c4e1075a10b49109034a0a700fc82945818b02497a931c03d242d0a8623f82a0860b0c146065261843e034a92fc57b0a2d0f062db83c0a2e7113c8b9525d845a034292dc40b1891496692c89df0842313a7d1d00b1f46070c7e05259883a106c4f452578ba610dc1e84f3982963ce292ac3ad07e51ec63a087b0a4a708b411987a4a4a313841d6842d23c240f42e785c51611493e0578a0ca49b1eb4400514188164502925c0ab228211c41ef5169823e45a2924c3ad08524182923c06701a549162e983ad085a40f48f08e871e36445a921c4e123c22c227cacf950fe1451e26b91469613145c1d38b08a48312f4273514581564512091c123228212f487987f10ebd47163aa89f10fa21fc48e25169815245a2288c67d0a221b9a91fc57b07412c1624280f9160920de41b812aa47b154c2c4523b8df62d3291cc7a30edd48de3ae8154a46b072c6fd5233830210f2918c35b07f60df2141c0f506160a0a917c04d004d48b60168154a45728544fd8341140948a61e5912a9a1f00f404781d91a1e06da519ca3301a5489e5fd80ab139147468e881269cdf08840694e45905239bc72289a0a04706bc1714d81823e36021dad0230769488e02b80b8a3130d048c483d987f60f621a4c3491ae5488624084d2869b0d346d45189a312487a8fdc3ab23f5487e24c84d908b534667008dcb0192346290ec6932261483e05583ab241d485e0ec8fa8869f14e41a750cfa19e0e8a90ac67b0cde145a8e9c4331cd11f2620c87c923a5483e094912d23f548162d683b4a40710041de51fb88020f6a861c413218547de7d781d51f2547ce2578361085e0e7a867c33b219d47a620980d48f93034439d87c8a0a31ccc06943c3a0a20f0a8ecc33f1bb546e625391b9097545d62178361095e45d476b51d59e4a2df28e9c4190b6a0f028e8ca3301a111b61d580ab08023934091846d237b1f943a8421b843626f272ace55106146962978586a3470eac1bd519f8e5a01ba8ced12d235105a6171816905c1466e1c3858ca32b1ecc1a245f187fe02bc095912d0be146263e887de898f1f44263518780d6043a8c2d03f099a0fda8bdc55d02e945be28085090b111b26289850f067a1b226cbc5090676143c19e8d96801b00340514eeb86823baa8b6c08d22a50a7e07d829ea2a7013405c4541947a01a44ba40418082150287ccf1b069d39f673e80d2a1570e642c7502f811a02e2288c4671cba40bc87145038a0614442f1503f82da05bc02d855c8977129c855903f1bb50f1604b81ba86cb0d941c143bf877e12ec1e24e9d871a3a72864c0ab07b5428e0268078a14313f42868680a12707547d4508f8a7a00fc857505981de45827a9c26f1ea511e623c84d2a05f14dc29c84669fcf17d405691a89f53023c0514f539cba3d4a7cac9f11bbd38ce2e3851691ff38cc7d448fd91fa23fc0134f8da146091c1d04f8180a201f27b0c9a100ce2d6a7a9d07908cd3ce60a28270934f103c4fb44a98952269a792c235047226922f8c5f123513c8e006800f01713b5e257842f104139be414822d0f4939361d580ab024644b41ed4e499cfa0352722c235045e1e9215ac2f501de339c81b82b49c7b129c87c4e3b9e76378c7c64e339f2a1a6c7d54e318676113c24842ef85de14bc5ff44ad9ae612b481f90aa9c5f09847154e2d89fa14142c64e2b81ee037a714c14b028e0a72708cf131fce11647f84e0d9fda3f9c1dc8fe89c0f0e941cf8533215d346e026803700f9281e68d8d1909211f6e20c841507fe281a1bdc44b09b21f9203ac7db06f501ce039800100e922c645888b3004d37f625390aa88bb136422e4b31828e2cc26e6c1471b9937ee0c79226972714bc5c949b9862226e26f9c52123b1378e0df91a49bbf03d48b641538a9e475209ec13d02a5376e2538462960f1b0c5834dd787ea0fcc1b491bc870711341c14dd389a60fae04a83ea97030eac5c047c7882e0f143e38b429aa7138c6a94dc98672118a6d8c6750dcd36b625590a09b53129c8504d9f91ae17b446f4d659aca39bc0c481951e491b2636484d29b3713846c34d978bfe0fda6b2ced71f0205ec7a948159ce2359440a8f23031a39ea6c8c41322b9362e8ee81e69b0f0cf42278d529b030c248a94d79885a35de19c833d230d35ce25684629ae3135c1fe83ab23462d0a3e3c7c70fed2a763818a9c9adb17543734d6b802a007403c4d659ce2) (ReplayFast.packedGroup 6 0x2f3415b52e9887239a25e6c6f70dfa2f3273ec0671cfa2c2a678c6f719e12f1e3808bcb0e062f1c21d89b7175a217c58552e7a52602fa972cbe70e063002971c3cb1d394b861f88606a5bf14cc87152dd8fd615d296dc54b030e01240ff8e44a533042c0158070a40f1244148917a98ff152c2b8920718fd1c5e0a08087008a1c5a1a3c4590a4a037433185b7068d48260c4854b06ee00bc2929299053616d490444578066115a3d8c1bd20cd1c7638e803308b21ec2089c04f022601e2905c17d0a9601249054b05871e1986256807a8a570db41e590e289e714ac1bb8195160a1d843b287250fd6198427985729cbb00fc1a98e5d215d055e31f8156a5b304e42235237a46e200296bc54b1c894b5624686aca33320043ae92b28f631ec4075516986da01ea8a5c8030eed43ee22c80330ca512b62568350a12f019c20380ce984b03f42484c2386b6101c1ef419f82be067a3bfc77f0fa5144635f90fa88cf19f42338511079e1b9a60fc5dd227d30762fa86ee982f40ac6d84c0f89720b1c08e465f8942197c8cc4b338d1a1a2c8154773a2d2105c8a54335866a1dcc0414ac7a12e44fa52dc06716160ccc06949cf939e307c3818c16939f4b5461289cf0cea308c37e8c16939f4b5c6078135158e4b546128c1705ee38f460e813914b6273c9698b32a5af4b5485e8c24a5ab1bdc60b52d381de0ac481c52d1860e17d435e86ee874b12d41d24a9b860e0c4454d523d8a6a48f293cc6ff0de62de2002c54d0b320804002522da13e41b463f84f10565483e7ce8f7303fe3bda722c165240e15ba67bc2fd01de483a5e8c5d5227d2e2e2078b42948f1bd450c4213843e084a387d2790e0a1c3c63d44458886291c22240218036008405e4b898e0e259a5c3c9e1046e316a115ce45056e08ac5a78231132d08ae114822b13d103e607c8b94876b0ed42694b8582ea044c2ae4b058a5648b2180cbd715760c045e848c781ee2c12462cb85118a4a1c5c548c5856e4b3c5c484b1118e23148938701170d0c4e1898cf6a59f1bf415b42b580ce0ad2814d2cf20523fec3058ffca59f3ffc80286212011378e96791a71bc63e12967cf331e92070c794503980ca126c81c8ce6a00f1a7480350fd9ee205e47a250498de63012803c699200d28562098a1386824122508c5f920c1283e09780be93cb07d42fb49d79b6219d493a8550930f20744f24975897243f240ec81d0e06283a42ec5d51b61207650a8135130e217417a813912ea339c3a98a950dfa284c380881d142121764eb885d142b1bdc50a52cd8866417a961c2c30dbd154637086af0d62154488b510b8bba36c24f9c4392215273638f877890bf0d6c25180ef0e8a09644f890f3223a0f6426086eb08e9217687892c2903b2c3c4f984a310be217425886752226432c4e682a301e6207408752c38dfa284a94fc42d207a439c8f085cf8b9e145a5cccb99097549d633b852f0d5d465611e87850ed6486a85bd0b7056512262278451099a133c24444f78a5213da4ced27518e61bcc63b45418a8220764ce806b00ca27ca2a0c54114ed1fbe29983548e530ee41ba83428ccb149c01891950fdd178e0de85e289ef116422b87290cc9108e02e817084af13f42ff41a58c1e108a0a1c0dd02864b0c3ad874d04a6095c0d284f70e2d108e1ea84228ca7194c06e881c851f11fc14792c8a4ef49dc37c929ea597165c0d652c98b7e05d402d8490a32b1d8c22c9194a58f419486e4db587264ab238ccdb50e310c861908154a58b03241ea89c0a587071c3f74d139a26279a007c017001e01f2960c6fb0de2286a95fc017001e01e295ec6111bd14aee3078de89e2b4aec01880351e294aee78580331e854ae608d839b01014ade295803102a94ad604382bb01661cc43bc52b38a420552958c17902a906ae3b7877b000b059400281aaa55f03d409452ad8a661632585c4a316151c8602691b68cc7037422c865301ce1c84331434781ce1ec41a340e581ba0392955c36307454aa6010801301454a9e29e90e2a54b0ec41fb52a3a54608cc11b8be6a547271411a89bca543006400f80bca4ef49dc380870319994a7e37e86fb18e549de93b8c748e131c245a68b770e222dd2384c7090e1e1c145be470996f61c245bf529d812606ea8e5d1cb01a14a6e28d854b06f218842b852998a3e0a6c1a187ad0ed14a5e08a8078a46f14b491b52958b5606e28b9c4e322e5084e0af8212a4cb1a3434585170cce4992949c3ef07e60da405c529189721ac2947c04903e605921b5c55d06d54a362d581b4a51743cc4f89144973b10a45ce5247883a491a262c4172296377a239c52f0b19049e094812708e211cc26184c507c22c343775289a4b2313420f8c72a50f1bdc15b45ad8b5a06da941c11f05ea049a940c6ff182d49166bc92449c5303ec34782c51c5149fe18482fd185549f62f68c30a4db1c0c37a8c70a4831bd493e446b8252049c2359240a49743cc4f8924aa38b08cc8b851498eaa47143e8846907bd42ce00d802101712e4e25a8b928d0f1a448a4445d892e11721e2c5ad07890b5614982d50d0e42cc0dd48b7894622da25fc407097d412624b90488f730fec3dc52218afa1ab28a0c46f0ddd3a1e2e98db09677019459d4ba188f62e825fcc7030dfe27a25abc0ab01522fe2187c30f0df61c0c3618e8721e2)) (q (ReplayFast.packedGroup 6 0x24641ad806707be186c069481d8eb220e43aa87d10bda0c248a083de81db216c19c881d123a21cc45f86f71296236c447887523c6220444180ed0fba1d444a7894d10f9253e08f83ab0d7a0dea4a6c9ab0e0222224a5c85b103a247443988bf0dee04e408f8339111e478c44191430d7a1d44380888911be468c43e48db827222fe48e88730e06216c46d894b0dee22fa4a5c6bd0756047c1bd87511b02218a46dc703123a21cc08f82f510b6250446e895d10c602ac37b89651aee02841fc91d1045a236a48ec703103a04cc48e493590ba018a498c6f712c9247609a888490e71c0c454881d027221ca40ec7030a261454280850f0a12207409a8d4f12ba247449b8107002a0074431807b00ce218c42d850f0046142400e88ed0c0e02f42fa80ad1cb124760838339067612d42c28d6b0745242619c895723c625a2470c43b1ac5207642d87030e021bdc17b86bd05962384041811f0ea21d4c3aa8a950e7220744b288bf12ba19d437385d32346250240ec6f70e020ce482f83f9103a25a443491e3123a255c49c84612346250a40ec6f706722c3c46f8909123a215c43783ab23c60dec40e491d81de02ac52d4909867224f449891e307560dec49a48e1820e0ce400a801d116622a445691e3096226ac58788a7107e01ec450889d00ce0d0475f91130631237e258898e917f0ce44b291e312a5228e19c833d07a1220634788de90b7247442d87031299216e4708881123a0ce426f86fd0dee253c4a88d8723c6216c09a89091296228c17b92d3117d26ae21c8d7691c32384381891c91c7137c6c348e18272253246fc4df096238c2081c68f09c6040c71848dd8a261454280850f0a12353a46cc4cf0996124246ac5950a4e16e483291f091a7168c46548d18c263c12467d1cb09cd23360778a4c918b17447194893825e454a448c3cb0959210e37d8c00908309bc356400d811a00348db43db86b60d041d59231220e0f6a3d2c7a51462019c58e47a580ca01a452b45118a220ce48f145118956420a25fce6703023c7a22dc4b122250d7e337851081c30d048404063a59e018a053c067094203bc89b869d1745018e46c813500c603841af80a715610d7e070835f250e2ad21afc0e10f4a2364258898f161e2aa455588931122417c86589ab07f210cc32e8aaf155a0d041aec49722b5038646c84b10f4a03841af898f11a6234415b86f706ba2ed21afc0e1014e294c46c84b10f4a293c5d880ef08c247242758ba9176e0fe4251835b1366019c05591372152158c35a8683097e1c6c260916081c303841af82b70e0226ca1afc0e111b212c43d282b70dee210c42089b706bb19d486540e181c2236482f82b70dee1c041ae835f177610cc5e5435f91b212c415b87010f4a0d7c46e88df13ad0d7e46c84b120be10cc46a435d91b212c415b82fd0e021bdc82f83f901de0edc1e980ab174e04a43aa87d123520d741af88cf119a449c220435f91b20adc38087a5161e23746cf858286bb23645e58b0f1759038646c80e1161e0adc46c87010272293a070c8d901c204e452440e181c2236482f813914960adc2198701149d038686187d30eb20adc05588d909ca0bf409385f51189018e46c8ab300c62efc73480a717922c3c2198439175626d45dc8bb315462e9c15b406380c62f24053c701056d018e46c82b7179a2c3c22a813914a2018c5d984392209018e46c82b7161e2eac4da806701de125c30488e111c6139426c834108262ebc3a887530eaa15dc3dd8a950e72117422d8381021e018c52d80e10a3a0ac4053837d06be0d748a64bafa2d623125d3c35b19ed2e8e055840706b603bc89d8b0a971f40dc5854aa382722942529c13911b129362518067226d26c6246868b21d50dae856836a80eb125c1a083fb06b601d24d7c0f900f926b634685790d6920b6079882c91b3236467882b691b34bbc15b87011786236c46c8bc50f4a1b7a4d5c4ab0ce6432a4b6d0650279131626b84c48f2f1e5c3e748d79eb63b9c0ff8f8490bf0d043dc4829851233ea3d2c2b7136204e438086f7154626c425882a30f4a2f2c529898f20be04d45da8433156a2eec17e80ef178d1e964d88aa320be0fe43808a4d09620a8c09a88290f4a224444991268f4b2a8c4d88a4d054612c4380905f07f204d4414898f21b210cc3d282fd11ae261c4b689af135a26ac24b80ef00d6217c08748d78f4a494c87488d714922e8c5d280ef0cf2126c93848d791ae292c05586790e66471246bc0ef1cfa02ac46ac8d711aa449a414c08109be1e945d48ab1049e20a452789b301de01ac5858e7d19ca1d1405589f1176e020c8e49123171d29364d882b715461e94380813520be2c3c1fc842f156204e45db882913660bf452780ab0cf2019482849b1856e1c0c4d88aa3058e29324d8c2b719e22a8c3d2810725de236446d8701178619d42329127177a12d43738ba70ba601ac5d790f9068226c4040925308263a543208ec6a5df1c0c15b526981e649a2841d1e30ce63c6c841478981e620b43c4916a85070a0c3c48ddea0c310c483052eb8a621a04283858c95472a8c15b82c902722f125c8c4171735285626c8a1495474b3c55182c114a12a8e97582b70f4a0a8c2338bbf25de2acc0778aa317220bd481c89b49547096c3618aa2a5df0adc09a8bc4a5db02ac9259050a5d7) (ReplayFast.packedGroup 6 0x3f42471d2270152493a46dc8db12b223b246dc8db11c62396966808891c723c437e88e891c3019c76448db91d21c044774845908a249c474822510a1211642288ef044221a2422c223047221121a2c377068922fe04683e700ae02f2459c51b0a8a206c872857089ef00cc27b428f891e0a3a458c20725690c065618300915f07ec96247b5806a1ed2449c093112522a629490fa80eb136403a48a189ae2e4244ec4a717311ca62928728810b070c042489583b641ba447c3b11421115e294845690e70cf443948839b2e02221f5c4cd07d522060f28d16812f025c90245ad812e16b243bcd7901110ade1108219056d21d6464850511951f2611887c88f8f135c3e343c189ba0f02439d267011121be5868c228fef1a342aa91f488d71ccc39c89f10fee11aa343c6c50d0d216e195908c90a71484018884ba36a053a423c10b00e11ed629687b5027920fe209841f0b751c56293901e810b07b404380848d773cfc0c48f1c87fb49e45ba4137826e0ff479b81831ea10ff60be81771f9d04de7bf8f5f031e3c82093c127026e40ec0cc81971cf504de0938e731eb2066c7b44127824e04dc0c081831d5d04de0938e8f03123ec2093c17f030e061474c40ed87fa2822061c52723e102260618089026e1bf404440c38186049c076846d97a2018a076c0ed024e030c044846d1d5a1bec4a0446d802a008c0de83b70145049e0768089024e2532076c8e30187030c04480ed10b6240445f890d0e22244458781391206212c20380a710ed049e37c80888187030c076812708da04d4486446d824e030c271808908da361c378896488db04d406141378de224ba093c6fb0111030e04488a909be03b444a80891b0e2472044c6bb01da030c44a80891132137c6c386f71165048e236806b10a5030e0618089024612c427583f90e2a049c26f88af10b6030c42880ab123e0224091813711be238448d8919092e0f6c03388da8e2b252c04441378de6249a093c0c301da2402061c1230112137c06180ed10b61c0437b8127026e361c4b4413789be356c47088df11c621bc4478947174e24f2093c4b122262452061c1230112216c00a80250046007406181270e0223f2093c8df11f6238447c884706b633dc09c88748187022426f80ed018623946c386f711e9030e42d80af003a142401186bb0186216c2878607063a04da044c1271246049c076890d126202246c346bb8d76049c09a80ed121a138c6c389308d7704d449181278d76048c42d883f11061c54205850f0a26142428086f51166049c47947158e2a007401180bb107e1394076885b06720cec439843f096a16141d18061110243c444a48818672478c878840b120a242c5a187fb0e76458a439c33923c6102c6b1887301563c046938d87120a242c1a0890290e71b2c19c88a1112a21cc44e83411c6a361a38ac4e50886007401180bb10b620fc28785090bfa1c5405588808e2b102c272850f0a26145428485011e06353c38a88ac915f361c49748838246244c43e80ed122a22c4457487d8d9621b242bc4b5074520fe076884b107e138c6c38882907f215c42d83fd107e2114093c0af0bea0c448a481268d7722fc18786ba8e2b17b420586f50dda1c5448446bb89ca22fc4a8850f0a261454284850110fa3ab435d49598e0623a24a8c8bf12270cf42278d5310d922fe0768703120122be07684e50a1e144c28a85090a02353c488488d8e06249a436c703117d048e09184df01da244c6c3896b0dee24aa091c123115e138c4b080ed12a2244a09bc5f5061a3bfa091c13710b603b44898023003a048405d886d111a258409185eb12b1048e07780ab08164524091495990da02ac4d98d3312a3361c4a8413790da216c19c8137115e04e44b0840b1ae625645a187f1249626ce2fa88f0826f26cc09b896093671c0c49549ab8dea25824a8c6f512d5253e0779038929b1bec4ae48a98df622a248ec6f1116520ae378882a8d933e6c7c481cb1e5903b64a880ec8be31c444b440ed81da253407685f1027222322f8c91d01da1b24587885b12ce118409a8945115e0bd408f80ef0be223c249dc2a716151b26364891d01da24ec37e896692771c0448e46c9923a253c49d84df0596113c4d989ab0d9126ce07689b302721bf444649b381da216c09a86fd06b6251443688af07f622f24a9c5d500c524ee076893b12a31bf448e494f923a03b437e894d953a258248ec0ed10b60ce400a85090a02007449588bb10a2253448c807d0b1a101c2b580691d9e3b2448e8b37067210e46ed8d4a929b03b448e8a9d161e248a4a5c4a71b91247649380ed0df224aa46dc13910f122f608f80ef1c990f7605683dc914f02b4930446d80ce019445e40ed914e03b423688bf8dea24ba236c0ed117e246c23686750a1e144c28a85090a02353c88a8926917f216c45380ed06721bd449791e3123e19d437385b11ae122c600a8023234236c2453c0ed08da248a441c6f510dd220628785130a2a1424280887d9a9e22b2439c339002a0094011801d114e478c45846bb802a0094011801d0dea22c2236c13901da11b409a889888db03b442d88730d7621e4428833923c6247c26c811f0d7a11b235dc92f023e21e435d84dd10a211b6077846c90e7047c076885b10a202ac48d88df10f2249c077840d22c21d543e8873908c2))) (q (q (ReplayFast.packedGroup 6 0x36fc1f0859b1ae9151e078854f0c6e151c69d4549876e0f2c3da8dae8a8f00b40c689150ec61ecc0b08da30a8e0e346d7845705ae370a2a3c18d005a24543b1872d0f3234342a38b5b084f18946dd42b986da3674078802d031a24543b287230ec61cb415f81bd084e03140338d0d057236bc29685471b7618942528dbf0a9e0f9c31b8405076e16ec2c98600894b00b40c689150eba1e0c3ad909f057e06f40b08da307c212922a3c02d031a24543ae87830eb6427c15f81bd02c2368c31e83cd08820f9c6df83e10c36129642d8d751a1236aa213cd9d01e2109c6df854f084a0afc0a681e680530afc0de81611b4622fc4148d0d1b5607dc0144427805a063448a875d0f061d6c84f82bf037a0f846ba8555084a36ec308823f03f6232468644258a5e18f42c543e183ea48ca078c47709d501ce065818d005a148431683790f3215c42ba842500de01cc21385450a92151c25283ab01e21c6c3e783e092273384489824c879311341b683771b5e0f241a74931899e114422685710ade195c1b683770d2a370c6d7853d22ae1a041e486e2922700b44988db7032a24543b28723122636ec29382bf037a11dc275863b1b7e48646d3493188ee190c2754915857e06f40a74903889a2452094c90302510afe12282be922711dc8be42bf9b3a369c0e5806282c305340b08d75028e369c4988d9d065a072c0c582bf0aaa244c3ae878312b208ec2cd8d0d03f636fc49e896988a2113c297916492b336744a3859b1a19254630d8dbe928f03140648ce11b66250601b80511579244e4988d9d0316369c0e5814f02a2244c2938dba857f24c46ce8da70396053415f893d83ce018a489c44d006a24f215fc44d048e244c6708db71b5e05846ba8051126236740c58da7039614840a887610f3600dc69d894106da01ec08382be928324c46ce818b1b4e072c29081510ec61ecc0b08d75028e1144227923508ae36fc6e1855b22cd244e6db89311b3a369c0e5844d12260ddc49ec2471b5d24c66d3832f02c235d44988dbf00ee33842ad8147054611442278481090611dc49e859d0a2e14bc29b85391b6e370c3598daf07461a6c1bb8c50927b05846ba89311b7e01dc67081911b4e133c6dd86e30dae2d4a498c9311b4e05846ba832f127a25042aa8dc119c2064458d85f516912506151848308ee36dc35a869d17aa2fa249ec5eb099a120404a83f692631bb46d5491586da0ddc1bc8daf245236ca489c02d0316053c3b1872d02c235d46fd87991b7e47f46864799808a0314037457386ee2d7215fc69d06660afa15cc44d007e1fbc971836d1b66032c0394161889a24f4498816104fa3684228827b08a6099c6d382cb0ec21e6415c8d9d065a072c17542b99262058413e8da108a209ec22982671b4e0b2c3b08799048a06f40f189151b7505866d389310ae636bc01a87610f361d6c84f8179065e0ae469d89130216338448e8d0d00920c8455381611b7e36dc0f98d9d108f18e412645738eca1fac3b1872d02f2113401f85731b6625046db91df0fde33841b6802d008e211c69d4573807e113497183cb1b6e423c1a8854b1b860db434d8572928311341238dbb007e152c31085710ade0db434d91551b8524c6498844d127b14b42938daf048e36ea498d2b1006234ea48ec037089e114c046922e922b0cbc8704405888210146d9491385463ce2486cd47021633ba485cd3f0216339223cc47708f1069606383b90349212e2a6921b08d748e42fb42f38a8a00b40ca83791095095e27d8256819b10742108c84812b04bc18e8a0f012a0334097831b08d6240c1794909803a008c05c49038d2a240c37d890891f7125c58a44ef8dee1c046694129920604a2179c12f063a0c6c507809511f60bcc12684330c8204ec89f890a861f024c91142f3825e0c7418d809511f6283c12684330c8204ec89f89a9025313bc63e40cd8866093204ac215025e0bcc0528095061e04ec82f84eb095e243456d89eb14e6314403380ef019a04a2486c12f012a0c6c18e846b121a04bc187813b09d612bc04a8215014a1bc44f68beb14ea314c077806722d603363aa8739019924363788adc92131bc463b430f8272025405282f3025e085447d831b063a26a418786fb0de231dc235c25b12110c3e56d89eb027231d4187846b18b9046608c8419082a27d208cc9ef0842320a04ac12f141e0c6c18e8119121a04ec275847b08fa11fc12d829d244602548fe83ee921b04bc18e831b04b604bc18d831d121204e447d890b9352240e38186fd0dee334208cc12f063a0c6c142828b051a240c09d8119048a0284791808d212602e4171805911b1240e097831d050a0c6c2758909095e240a484c6c3227e47b41714903825e04e482f82a3042a029412280a10dfa1bdc481490588263b1a481ccb91442327c57f8a93082603bc73e48fd8dee288247dc12f141e0934321863911fa3c8c47d84d10636424c0b4446b882e11ac06848fb825e0934321863911f6283a47ec3ad11f7023494948f998a60d0463848f5989e104c4f441a98b3208040d448f3827a1c547fb48f18faa2a923fec16121161ff2477c68f06391f5616c84d2834b1ca41ba87af0faa0692348c69121a1088e11188ed844208e460042239386088c50b44ed9dea3e6c7b884ed1e8923a64748fd30c3e3f52474c60d0c26) (ReplayFast.packedGroup 6 0x24c05e42af855e28dc1548a42855f266c59782af16a1266e15382a9166925a61f3844092b314840ca901e92a313ec5ff49478956124249ec5350b110d360e180c503da02148c9823e869736a41a6834b088124c675e86d11d711c963928e74922b004403e49138092152c0f98e448e4b1c947b9490383fe081c7bb48bf83ce378c03147d79d2206247dd4725832a3c7a332cd9b011118b625c90fe8c43149c96385ba8c0331ec3788c788b172d3c37b8b7c8a9307ec11f44ef8dfa13ba252c4a51c81151e6aa8e4b08b238da252ce4b0d363822227c1db00c5112636885b8880b0524228844f0809109e6b3818f1c35109636d8e46880b168c87b440383061012169c2891b7905860ad806282b30564031402983de0b4a010c4031b4e00a46ce84cf084a05846d1832d0dc600a46ce80211aba05145a9819902fe065c6db8d7519c22474686894713d9058669d84251b7600a46ce8da7039e00846ae82691b4209bc6e18063004205846ae4425804222046ae44039b4e00846ae88810dae36ea0b0c44d115236bc0508040823b121423b811c805300846ae81df0042357483e8dc30042357401490711b6d00a669d80211aba05846d190671b5e11640148ce10056113424084770ac60ddc1d18ba50806041c4408dbb04d20d1c6d04403890211dc014856307463384226854082c300a469d848508ee0a8c08e802919c2042c0108d5d089a419c6d78459147a06140ce8d7519be36da014c0211aba077c69d80291b4600846ae844d090611dc66a8cdb20ce13ec29f8db71b5e370c35984590d362dc40c38dc11ae900a60108d5d04de370c69d802919aa419c29d82691b5e36ec6d38da10db622a2014c02103be3572010cd3b080600c40148db70a4200840b08da3022a1094040836d084e35d40be854b122a1d943f585710c120932213c02102c2368c08a8081005212042428477064e00ec1ce824d087635f409d8289026110960b08da3004204542018d0d006200a46db8d9d031e00dc48a875b213e10141938d74880b152c9474403806200a46db802102c2368c2018115080a36740c789150eca1fac01b891d225e051c1b68d750c5608ea202c1611b46008408a804d005211dc95f8081017a35241264403804200ec20142bf80a24a5a11dc52102fa152c2b840299a7600840b08da3005236cc0a9c399029b045404040298052008422691df1b5e05846d182bf029a1334228848107f208ec6ce81e7080a34341f880c9130e11646e186a702a61a046df85d50c3a2e0a202c021006e100e0b08da3022a428a11dc2bf037a008422691df1b5e00d429690dd0eca1c8c3b187b302c2368c11d82b9809a00dc94b423b87f236bc0de84cd09020fc40f18dbb07a20ee41a192bb06da36fc31c840480e70db40404029804211348ef8daf0a5e14c46dd8dc302c2368c15f81bd022a020469d836d0cc90086266848108ee338403984251b66008468680c7005214bc2998dbb07a236bc1cf83b906ea27ba014c07319c20ae40bd8d750aaa051c0148d9d047618fc31c8488857310946d98ce1004234340638045090213341f882b9005a24544cd899f0ec6100c8cf402199c201cc0148d9d0b3635d40bd802d122a1d9439187630f6610946d982bf037a133c2668451089e1134240824d0c7e18e46dd8dbf07de16bc2938729257600842c08daf076e2e7a212c07300523674321824c847700a41268d9c80e733846db89031b6e33840168195122a1d943f5852100e636cc212823b1b7d01ce0398ce1005a065448a87650fd614840148d9d057e031c68681e31b76188494d85711aea150c4644425805236741e4c63b049901ce670802d032a24543b1872d00e636fc1e4806f008a011c68691fd1ae90f264818ce080e733840168521032a24543b1872d0eca1fac0398db30a8a08ec1e48dbb0c1624c211dc5450c2615c2039c37900de01140238d0d1aea23248fe85431b7e18542b8402999c200b415f81bd02c2368c0c689150eb61d943ae909f0fd61e0c0148db3019601cc6df861d07c208fc6ba81f91b5634246db852106f24892039cce1005236cc065802d031a24543ae87830eca1fac3b187d70e5a0afc0de8449047636dc316837900e615d43898242847733840148db3019600b40c689150ec61cb4226854f047625a40a380131aea011c037836d06ea1fbc6d7423b99c200a46d9802d031a24543b187b3057e113424084771b761ca46d78533007e0d540508e0680533384016818d122a1d743c187610e4a151c1b689031b6e109431b84a51a1a031411d80291ae908ee15f81bd03e608ec11f84271b6e153c0b08da3234a25a434a86a702961c2c6e18ce31b4112966708547120636dc212863706da0ae48bf442599c2151c4818db706da00b40c689150eb6427c6df83e11aea155421284a50c2236ea2a3cce1031a00b448a87630e5a1e6468682b90a8e36dc2a4858b094a18dc8d544a59b6e33842528dbe8b1718248d589508a930afc0de85488a8f063401689150ec61cb43cc8d0d0eca1fac3ad909f0a4248946df88bf1aea011c2a5829b00de08942b842b999c2244c15c8db71206338448982b91b6e14846ce80f1005a063448a87650fd61d8c39687991a1a18ac2b8854b0a8a35d445f8dbe85733674016818d122a1d8c396875b213e0ae43cc8d0d0a8e)) (q (ReplayFast.packedGroup 6 0x15c43f581aa9ae7470c2234357828a015c1ab89ef81fe009a4f2c3e1247227922a4c0c50a91182e3059210934f14ec0f08cd48837106c20a89a68837280420d89ee9ae314e48714d6d8d464b22075c10b01d535ae6b18a4b044208e45934d63843a4a8a6aec57711f52ec662c8c6b06823132476cbb111da31cc11b8b4c9763285c5d889e69aa7427c8484d4b837a028a5c3c065170d34ee01b90a2849f06f412745ab8b564a72208c41113fd274e4e9806b1329293e4b98a67144f01a451b4a23949e289c0348a22937f26fc0358990949f019452740af9a76380c05480af13c534ee4c28ad3015a2aea5c3c06716b129e64bb806914f12b2e5c38b468fcb0eac3f249839a76352c17b8acb1942260a6a5cd01144934ee17e8d010612297a566cd3b15b20bdc5664d3b85fa0c246184d3385fa0c246144813823e46f20f3c1e71b160f144094d27943627fc2d98a1681d303a456847e58fca1d443e691449a2f313c1a08c5a9a1b089410f8b748f7f07f47c245ed8bda1efa680cd01132e01ac4ef4d0180ce01945a24cf180ce3b3a676c5ef0bda2f82670d27d18550fa61f4849099bf0de47dc4a1189c62842664ce911f720dd47db434780660d1a661c69b1f752f4e10b822d13851e5e8c4879707b1267e5e989c3044208744cf4cbf8b1e3eea65ac221164d2d5e5ab87549943019c0348a349167182c4594891807e22423b9c4d70ee527962a689e48cc700cc331499d9566375a0d2c02f03490d1628f83448c2b1854650428f890a0a3a4accbbb13391b16016895886171b141854729805e1ca2447c03f25c51326218888e87d713241f54caf875a4a7a40ec6bd103926c60189236918f1a344d8448b8916231a0a1c031028532b60f991948cc714a433148bd880222f2655c521241532861038e0a958f1b1c563465f87f6197a642c2f525a5233620388cc99070f54106884a96af1f446414aed8e022a3a55fcb57157e02b4576426184c23b125d7c701197d2a4e37b8a92876317d45d741b18bf206c41d84c838756320a5b0c33b067a2d82641c3fb21812f563818bd495fb1bdc57e4c8180ca0ac408742138bea084a1a4c70d0691315e2ac849098471bdc6644c218dee49b46624c1f939e30040af8b748ecf0fc404446938d1e0b0c3b343db892e0fec1ed41af8862223c8f0921482d706c40d78517004e1a4c0b54c0386663f6a5ffca2f23fd2f6e346868b11891ac634784b10d612f5637b8af893730bec4dc4bd3846608845924bd18dee1c0c65a4bcd8b0a3522247c47f091e1ab25e5c585096a3522546c6f715192f2617d82f717b52ade37b870318412a363818a8c93730be44dc8ab6978f108c14e4bc5a54a11025e1c42b075a47bc0b883670ab640d22aec42b2069108e248855d08452efe07d825b1c5e0a740138dc1035e157c46c82e2977b408c5c64bbb8e021bdc5e9456986b60fec87a43818ad20e02594c70d1431268e4d1822104662ca24d1c9c7043a268a5dccd6d00c52ede77390b11f09084e05682129563079c5584bb5948a1c3451f4bb3a3ba22fa5d8c239046a267a069c067080e034a2c8c5910dfa1c0c6614baf815a308a3dfc3ff235117060bb8f448b5f17043df43b1876216ba5d6d0c3225a36025d5c3630c0d033e3aa8739019d2ea626882de974b1344370478fa4d21e3c4164b99983e018a1bfc41f0946019c055837f119921be96885f5015a21ba1bfc613083e0d6c61187cf0fa61eec39d837f0c56034a3f7c64f0fde0f422e7c5c50b9d2e4629a853f0d652d861fb808895cb28bc248424983c60922053c407014d28e662b8a390e0632aa51cc987026a2b9451c823316c128e651c86fd195d28e617e905f07f21c046568b0f086632045b08ca100d202ac33c90508cb7196c51c4b8f82fa39ca1b5c0970fa90a5e14b829906d52e0e83c846296e317bc6804b3783360d32333c6670dcd189e31386f70e062de259ad27314dd2cbe9368c6a965b2cb477281ff1eb12cb60f481ed1dbd2c6637e8cec95871c0c37e8c0292bf1c0c37e895e956b48ec5a84a99953205dc0bd8b148d931b2456181c515692b0e5618f44962f011c2a591ac962b3a440e28e7e8a3b147434b8912961b11ec23e8560958b3e840fd8ee295871b240e08f36956b3e6c0df8fb895670cec19e83ef01112ac60318aaf9bc62abc55881c1039e3cc2558cf3b03923c9a557cde3234e074471d4aad95520fba555c47b25a92aa65ec85ad07e12a9e353858c91f7136447d4aa390324a343714a9f806a0c8629683209537192c2a7864e8cdb1afc33686e095332a647ab81bf1eb52a660e581c51ea92a5e26891e1222d29760f98f5694b712e44d6866724ca4a4238dc41106820efa1b7c36f0e35295e2a9858c94a703bc5c747ef807e1fba528c4fb21a9293e0338a9e8f7b15746e040b5816a1ef2526c5072169292e4d089990b662692524ca49134210544cc4a498842105c5b24a439536484a51eca3b162e0c0c58c4a3b860e0c345964a319ec229021fec3fd0dea2df241bca99152d196e51d834114790c2e131865a860b0fbc1f885eb014a20dc37743018962472217fc301060a0bfc1858ac8860b0c1456242a9855e0aa415882a514b928466e9813093af485483549b78906169c51749b589720b1c88d49b389461eec54a913506f90f9e02683e71337) (q (ReplayFast.packedGroup 6 0x388c1a4c057133602e4190c3e509a604d42d5913f12b101c66d481bd00da191c1908071200614842a286c50eca1fac912865706da0ddc80592a71fed0c860368647117e023c78f80570172359c6b48da9117e079c09a8f4103f24b92038c1bd11aa1b2c03841a38d96090c1a481351a4d01c66b58b4e80db22fc047806d00e2068c03183290642373c418432180da01c40d18063008e36a43cc83e10eda1cb419081cd0b2a1cac7a28c8307a6003476e43219ffa3d24065802d00de0db41ba92df1fed068e023864b117e068c0de83211f723ccc7de8fbf0c1e00b4061852711aa1d8c3b286d10f661cb43918fc10e524aec2988fb7007e4b7c857836d1cd23c3c0379299082e47dc35386f119990c860238da9034a40247ff8f4b019600b406187630f661cb4394806f1ff20db496f41a587c207d43b4909f0eba1e0411f80cb1e8a030c7fe407180da22fc0388fb91e6637447de8fbf1eb6155423581bd10ea3b9c19081a51f6d14661dc8fb688d700b47dc80c30ec61ecc39687291f6e4b7c1b6859b1dce0114063806e80e301b445f807100c603ac43a82d71b52192c4d043219566023c299803f25be42bc1908391089a025c26940719b5201b4325807113420b5e06580c51de901c6038859b1eed01c6036864b117e06f46d480711e3e3dd47b8802d0a4e235406586f71da901c6559808f0292155402b80b9026a369c4ac406d80e201b428c82419b9e37440dbcd9f117d01b6038888f05ae018c6d481b700da090435386e70f3236b42354799a01207347a5446b87c21da43b6875d0e5a11ac7a4900b256e3c62235c1cd1e863b747a6802f0da21e645b4834116e506de44782d7045622fc0478609036e0f4c006443d8a9a11ac21e432182920e9c94a4241917e090477c90091e923fdc01683208483018c0e68f4b1dba0f840fa80c5213e1e0412086fd1aee23f20dbc063117e1cac80489e50b2606da395c1cd1e9616544f24611887e04d405d4519808e223c45f81bd05ae3ccc6e88dcf1f7e00b4479875b213e486c9008ee70416079c7da42d7837a184431281bd0c220b5c3958efb1e9607cc28c802d0bbe23ca395c3e10ed2427c3ae87810186152476e4611a0123d241f0802d21ae23ca16bc1bd05ae3d0c7a585250b2a0f840fa8769213e1fb43c084498b720b7e37b823c85af06f445f802d11e61d6c3ae909f0f060f847128e230366079c7f741b3865607c411e4071917e0b7c038806303663ef47df860d16ca16dc6bb8b7c836736a4038806301d60b7c45f8b65036635dc7a485b716f901b66d482d71e863d2c76e8f3d005e01b216bc06316422a9a075c9991e3d01c616f81bd0c2203ac0de888f117e15542248f331f7a3efc038860d11aa1b4416b8fc0889336a42aa81bd117e26840628edd178e0b5c22446118b361cac7ad86251ee903ae7ad8f751eee18444a34071911e00b447987610eca1d0439184491f6e3b9c7de8fbf0a5a18342ca85bb008a3ebc4478fb7005a01c41a080eb1e1d11266d4802d11e61d843a08da11b563bbc22482d51dda3b6c6d7c10b01c936a6312861b2011369e8c08da3a22e1b8a1cac6cb026a256216fc8bf072a018c16f8f331e923d2c78f88751dba07ec58f85b71aee2caa036c045018a07ec199806d04810b7e1ca80630652182445f89991b4606ce03188bf10ea2a9c4478b21011e1f2c67e8d0903660a1c16f4da39b9e367e0478830964300b403180c5039a3f8c8048ff7066607ec29682410f0a418c0aa4aa79dce073477c49999eb607347ba43958c12223c0de872b128e0e544cc8aa71e66031476e4aa7805a23cc3b28723154e03147db8fbd1f7e14b46f44aa79de63b9c77d8ef90a5a4af24a3cf5b1e3e3dd47bb8ee10186177c2a44519818a08fa224cef31dce3bec778813d0bbe216a1cac3951e663d2c76e80c503f626421cac1bd0c1200b44a38d09072a146429891f1178e1d943ae87230f06367c224439599fa0a442aa817100b601740de8609154e2c841ca858d0d4e1b9c46cc9970dee26921cac43b072a369446c86e2964303145908dcf070e1244355858c954f347c68e8bc7070e2a9a4a3c88f1b4214b409e87650e46251c2988bc71b5611267de8fbf1f8216542244bc79df236a43688efc928f15540b88043111e368409e875d0f06016c02e8cfd117e2f1c09e87610f3609ec038836d068216343478da71b46261c6e88dcf128d369e34a80c500ce0af47d74071827a1d8c396802d0f32369c0384bc78aaa05c402d8cfd1a3e34747738efb1df236a442d86d11de23bf416a8299178e0e1c352858c8e5706f445f859b1eb63c7c7ba8d831b0a3ddc061875d0f06216c7b681e7941e0f943ea81e680db1e14395806d02163c2a6d5c0c51b4536a677d88d51df136860168ff71fba3edc7798527066636826d3cfaf02163c3a6d1c13d0eba1e0c296802d0a923b541998fe49b43031476a4d9f8a9203147f7832b1da9367601b81129b174ae46c54d9b8b52365e0ea91789b170e6455e90ab01021a8c07c47ad8ffe200484f87ad02ca00041a14d87871a41e26c0c5210a9608ec3ff8801213e1d740b28001203d201e017851f0f32201c9124d798eca1fac3054389822601f41c48397240d2af601b8abc8f6b0ee43da441b8836033620b80cc9aef44fc55140ed81da28026bac1e90a96) (ReplayFast.packedGroup 6 0x183c1208715000200c4299823f0f0a1e043b587e9240217dc1ea8ee080df1654037823d1ede320c77941fb8a4e1cac1ca41f18166192c6d481f11ffa3be40fd84ba83e3149c0f891db08d615240fd8ef702a215142ca87650eba1c8c3f587831036182c4118707107e090a2a4c4bb08d514ce0648eda89772fcc4e2840108262fdc1c88bec88d7149c77a81fb072b090438a80311e2d07c66ca81f1164e07ec77b83211de507c62938ff31dea04f40fd8240816700dc3258da9117e023c05990091ffe11ac7bb84bb1ff2476c802839506da36040f888931fdd0e5601b839489770ee43da8a0106da10748978139196111ae7ff84bb244502ce01b88bf0c9636a404780b308d6476c2a4853320063dd46c0836d072915260fa81f911263db2299c527011e090438a80311e2e0b568a982d517e511ae2358ff7027a1d743c1885b0a3b224c7f6446b80de08f47b78ff303ea454c16ac1350a3908f6293813d077211ac7b840b38c962acc6d48b2703f222fc0479223029200dc2cd804d004e02cc2a282d5006e04cc03d8f1306da214a059c8931fd5000e05e8da900da3ad475c8ebb047a394c0fd80c907aa08fc3c2878120c61cbc38a8001000602ca11ec06d1b5202f475c8ebb047a39d432588bf011e488c75a84bb826a12ea16ac2d51d8914764e28417180112ee52489a11a1a2c9a190c3730f6908f629381f50482054205ec8bf011e02f40de83290346359c41841a3865206f40d141f38a5a00d41a1924d047502f603880bc80df01bc405880f213e418c09e87151ede0004061c1f5240102f66d4806d017a40247a587991d76149c01b80c31df607cc3239005047a3ddc20187690eba1ca211ec051160a3fe409e87650fd62c9c0fb8fef06920db42b885750a861a740ba82891fc907ce447894107323fe47bb813d03e61d743c1823d066605347f240c380da02f475d88bf006e1e647118f4b1b52030c7bb832108920db41cc838f200a3fe425d823a864301b405e85311d750afe89f81288187030c19040bd80da22fc05e81a580c63ea401b8e67039a3ae205ecda900da06f404e81a51e92399c2ca80bd1dba07ec28e8f470a36152479e82bf1e3e486c65689130ed21c1c3f6881a8a3b07ec4a083991e3e212c1e9843f05bf04e404040bd834a01b47338d671ad222fc05e806d034a14c473341a5837a36a403681a505be191c299872b0e5a3be47ba900324361474655876920160db43ae92a71e2a23ca396c72b0a4e0904394472b83ea07ec77047298e2a00c472d8f15071e44ac44e84468c1f15142a68f728a6706f416f809d0a663ae477c900300a207ec2908549252e3f8a2a4c5450d3a0ccc41190c5047914ce29381bd0a661c540188b2703f63b6a299c5950eca1c8c3f585b9164e07ec77b85450de2208a16fc88f05be14cc2a48ef91fee177e90d90d7027915260fa888f0a4e090478a87148a6739d47b78ee1073204f40fd875d0f0608f4199814d1ec90b7e44789411d66394c09e81fb0eba1e0c42d823d1d620ccc6848ea8834b01b445f814905be06947108eb90a6602f6026808f017a454a299c06d1d7214c602681b3957a191a0d2c06d034a06ca25dd1b3027911ae0fa8240836722fc6d4814905be0c8404e81b30a623dbc73a838f072b12b489741b38a4e165445f81bd011e04f43b2875d0e461e0c2dc81b31cea0e548a94449809a0d2696c807a8643023c8fc8348817b0c8405e42df923a33ba0d2cda900da191c06181a4848316543b2875d0e461e0c22441a5911e027445f808f034a3acc8a98399026644ba0d2c5270b2a06f409e87650eba1c8c3c185b9034a06ce0fa82de834b39d41cc8d1a8187166c32340718142018a036c06d00e20edc7998fbd1f7e165430680c3037a0902061c52723d6030a038c071034a359c0318329036d06960318329034722fc04781cd1c3e20c2038c0a100d901be29392bc80db01b403788bf00e23ccc7df8fbd0a4e00b47dd8fa9007e3edc1bb91990c1501c603188bf0f3201c47a381b31dba068c0d28f4283cf0db41a941b39e923d1c28d8fa9007e3d0c1bb92250ffe427c1f0887501d501c603188bf039a01c480141a5807e3ea20d1c377100d01c629081cd1f5200fc78c8ff706ee26c4912406f80da191c45f81bd097636a403881a320123ffc8028f4b0a4e030c0658379005a1d8c3b28ed5162e1cb43f5832b06663ddc03785711fde3f940218543051205d20d1cda9037a069423581b31e923d1c78f8f450a360de491288b30fd61e1c42d81a2836736a40de81b31ffa400c1bc85210d8a46cc91241b3837a149c46a80c30eca1d743f5878310b606cc0d1c1bd011e068c91141b39ee63dc41bc860a8347068c065812f1fd101c603681bd097636a432388bf00e2268406285332012389477d8f4b1c46030c0f3875d1fde1e0c0d945339b5214c60fa8b2689773ccc7de8fbf1f7623a429388d501861b443b28fc10fd6182c1b68377254e3eda038c1bd00da191c038846b200a3bec7a586c5008a031401687630e5a01bc1b68377013a111c7fc84bb225511ae6d4846b1e923be480185490bbe1b12235cda908d63d1c76e851b0a8a15243c2878310061fb42b786f1103511ae6d4852701861d943ae87eb0f06152477b8bc70c160db41bb92a71de501c60368647117e023c0388e251eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9469e885d1a550a4621d81391bb62c743d28153164501d613786e680b336a403a80590c8e09bc373858a84bb1fe43788b6c847f287c50b8705143906de1bb88b280b301d401e808d014614d413780071ea639743738da90b161b9c0db864b00b204920dbce5b12623af4759845916e501660db8433087604e4308854100b201540c584e909221a8c52b41b7836e16141638bb51b4a06ac0338b5e847b04bc09d41b7836e2ddc3868b7e824b2d1c0928b5280eb36a403a864713422d3c6d4833304423aa47f18f651fc2146c02386fd25ad01d6046807483e310c40448580835706ac37a8b8683571bd451f418b9c4e384c22c8d4681b741b40024075807a485c05181bd01b6158c6d4814511762d3c5a3864b111e04945a986e71b621b8c35f867d0cba1b0455a8581169610cc5a28075169104960928b510b0a11945a28b4b0dea0d045a68eb30272340451b41258e0a2d34219843b1bb62d245a2865f1695036e6d483331d523f947f18f651f2616540fa854d07c206ac37b89e5213e1c8c2dc87810b7a149411f84011fba3a747ef40b18316000401e92171b5208f406f80b104de1b9c06d8647024a271406f8da9018a24c460441259ca6066c77b41058dee287a06dc001007a062c058826f047a485c0a285550a6a41c42448e5d000e3d4c13480d90dce036c119832b130e384414481f1059204e40828a210e26286a082c7071651036e373825d051207c416481070272036c0628e5b1d6624c475e86631d41036e4f689eb0e0a279a06ccef91de63b6c77e8eed0da222a2058c241007a485c11e80df1b5241c40de810504660cac1998ea91fca3f8c7c98df71dde165415d8141008a021c4588f110ef21dec1ea83d700561cc43918fdf0162223c7ee83370a4a1c7c2dc80d901b61b5436691bd0249041601e823d242e037c951803d242e08f412e864b028a00f4838921701be14d42aa8489000e155467e817111b6041414c8423070e163436f84b1051f1e2c5f5425d8aaa037c67e8171137a0414812813117ae2aec1848ef1018a3ac211ecda904ba09bc16986e70b36191c1478233065608f450f428f9b52166c323828793d2087c951425d8b3609061208eb7032e3f82120c19b03323aa20c5c0011b52062c32381a4847b3fc43688fec834b268465a8b4e831700f46d490710132062c559864b06ae268416b8e53019205720c5d071007a001c29a9217028a1554244818b034a33f20f8c5550d5635b20dbc7070e262de20d2c555051e0a44161919a831700f490b8da90316166c075418b807a485c2cd80df06662c6a0a9c3411d6503ae7548eef1fc60d347c940df958a07bc0f68efa81673e7475b9003069a3bda000c8bf01be00046e78dd1011e0284418400181be054c7dc80eb016606f47de8fbf0c1a1654799800103163d6c8eb8fbb23b63edc01a83b90c41062e0758037117e023c0a98ab301be373c6e88f33000205240288d9500f201f40138fbb096e38ac07b819322f60a1c7d7415381d6037c799800103163d6c8eb81791f76054c7d7418b81be03ac6e78dd11e6600046ca82431f76064c7d740eb81be3efc79980011d2205ec7ad81951f7606447d78d090dda3ed206fc001031606f419480df01d605dc6b381b681bf062c0f881a5065222fc0288037011e052403c807d096e4924044802708a603dc06f825d22f5069603081bd034a22fa0c5c063014236a400081f103163d2411e8f1f23ae05fc7a38f3d23b63d0c15c8edd02a6192c1908f44847b07c40c58f4b1ace35a401b8da9000222fc0288d950c8e3d1c0cc8f3d04863d1411e82d51db908f60288037011e08f403c418b9b52000445f818f031605dc12082e71dc23dcc7b28f7523b63dbc0a9864b1ee20c8606483b914010b9e45f80011b5209040c5818f006e01446ca8647200a3bdc2138e1d1fc2090c7fd82d587aa032403e83911411090e0288037071109060bb818b006e023c0268079047a04547b2423d8266488a0f8c00103e23d2c0c68eba83f707ec733819b1e8d07ee0c7818d1d6d07c6000806d03e2399c0cd819703f63d1a0f8c00100da063c0c6818b03e23ada0fdcf3d1a121bb47a041f19d5234243768eb080db12fc0c681771ce9000645f808f000237446e7806d034706f441840b3806e3ea445f406d800201b474880630166192c7dc80a11f7a3efc3068f3303463eec8ed8fb707722d920d1cfbd1f7e1834293854506423edc0d188010cae182c7e0836d254d068e7de875d0e2a02f60188f0e816701b40008e91006e3ef47df860d0b2a3ccc05e80b31dce068c3238fbb03e201447ad820d109636041e9836d088107c62938b0506923edc1b68d790279068e44789411f6e177c7ad40bd8a4e0edc1e585bb12da3eda059c06d00023a4402680371f7a3efc7998527160a3edc09e87650fd602cc224836d0732182c7dd40b3800201b42988e90800322fc00080b31ace01ba059c1a3000101be1948003837a367a000c07100da22fc00081bd0349000605e864b1b5201b445f80011e92399c01b8f4b0b2a3d1404780031dba03241ea8c831402282478f83b9072201443308f4280073d1416a81f911263d02000c0bd0c9636a400180b300023ffc77d80c91341000605e8003016636a40f880011ffa3dd477c854d01920b9a000c72b0b2a149c0fd806f23b6) (ReplayFast.packedGroup 6 0x22fc2d4814923ba17a404e813f20be193c54d8b3d0afe1614303828d05ae12e40998873136e0e9c28b9243091611441f442d7810204ec058874f11b233ec036428d87d6232468d8b0900da0b5a09fc8bf0bd202742d491dd011e182431b828d027e10ec21885a90c0e025c04484b502921a541958357064e138c59f89a902750d5e1a682c702750d3607e81308657155c27d904713360f9c271812d25560b661b290ae827f0a3431b88bf0d2a182409f8b6b087e04e409a82c3010202fc18e81fb106e3d047788feb1fda0b647b6413f8c6e22fc2f4809d0b52477404781490d2a182427091c107c610cc09f832790521f542138d671c3e386c68e8d8305b3149c489413f85b226a4099811503f634f446c8837027e3bc216cc081027607ec09880fd05af21b4460428d917e16a414690210862155c303428d917e16a414583e309c218dc8ee828d05b21f5423c84830d690a3645f85a9051610cc2fd86370d5e052402c832320b50a2e303843f096226b2003c007000204a421c8461153639a43f783ad075e181a075c7af08ad036606c8ee303d23b8206cc1ed14b9001e0948001000e2c3c16a864f0866182400082d5025204e4040907924c603ac14580b304de09a406c8135063602bc19589a31fd61a5c7f8428b826a411a075c1290272137c16b80bf01660b240b49025099e1694146828b09d2315c30340b3848203ac05983330d3a2d4216bc13502510b562a785350b1907de4f686f113d5059655285a9078a4b82003c007000104fe06281f71d6102c616b8eb50192394a003c1290272001c1648b0f237222fc2d480b125d6294432784330c0d02c6047827704b61812003c129161e46e445f85a9000e193c2198279008f294430340078c6e39a47284001816204fc0238007000205946d8813f000e011c058813908c23ef47df860d020b02047488a31052e3404032810482cb05942308fbd1f7e18340b38cbe827f011c14880b1008e001c000813f02cb1b9c29f803d014241fa09fc1651f7902c60588db10002001c02380b1052212c409a905f02723ef47df860d05aa04fc1378fbf0dda3ed447786ac85ab162c7d781f11f76361c7db8f0f08c60a5c158810b18da3a441cc8d16852f29c437b8a90852336c44ac41f1833a061c7488f5b030b00e419340b1808e001c7de8fbf0c1a00040588fbb24ee04e40b380751f5e1a740c28b7a82cf04e47468fc105aa059c0c2c69d18f20ac4547416784de3eba0b2cfbf0c1a0972058c047000e3ef46e78dd1000214d405881390b1e45bc2c484af0aaa13ac91e8f5b21563a440a2803d20e204fc04c8faf171a0614157412583b22a8a058c007008e000429a8fbf0b1215547ad907103b23e141008fbd1f7e18340584053971a0a72023c0010c8e0e5432380470002192c0038fbd027e191c2c283490c96361c7db8faf00a63ebc32385790b0a192c7df8433027212c40408e910a823c3c6e78dd10216116432d8fc1030a1bb434f8f5b1f6a0a5c964412397a20d32029c6470c963ef401e90711b6206f404c81d91f0a161421f83d3028a14d40298e910692361c7db85250af23efc092818502463d6a092c12502ca1c0c5b141239ba2059c773915106ae356c091886d1109059e2ca860d05760114458877b00d21c8c92085b90dee31320b2c12518420d049208b58827f223c7db813f1e1d011e3238001072a00043258007008e3c3c03a8129087604e483c80811f6e376c1378e910a8211647e0413f8a4a00cc13782691f820a447d640478c8e14d43258fbd1f7e16543068faf03e210ec09c90791f6e14942c680810a8615547488f5b030a0abc13d81670ed21fb48388047037a1b2c2dc40479f7e3d6c2a6813f008e41e47db8525066e165401e92171f0a08040b2876909f219442988ddb0d023f0434c8c0a8a631bdc3788c5113d6019c53941f18c8e14d43258fbd1f7e1654306814502521b2c3719071111e1afc36081bd03b23edc0f8843f1f0a14942c683d32066150c2aa880b1eb61fa410085f689df04a46d184bf953a248c37e896088d7157423d91c887370e6c1fe821f034d0e6e50f86f5142d001e1cd846b000d12ee232907688d702841154449820a27a21ebc67524ed0e6e00380010c8e0e560509070834f069c604438989de18021c3d2411899014e45a8b6100fa0204029813909720b1c21f92a517fd0d3662f86f518b10d262558b828643065c5a74117937627b2088d2c1148e288202cc32b1805001e0038059000200f490b86471b52045c6d88111027249da08bc03d242e044409c89588223428c06f92a3164d02c64218c06800f01640008cdb000e076429a803d1b52051408b864b016236c4371858f099e0e6c91e8111009e01e2058c0b120be256211fc07d010212e407c40b18b1e0e6c2758709047e08cc0584117957a0e6400e8053009a013c04080df027210fc1fb92a5099a1344371811715ca1c6216acb7d169e1c1c5bd40b18e1e31ca02cc0b10002016416a82e71d6e060c73a42e7833606047b942d5800202c402c803d1b520a640208e9d08ce11943258e6904b90a6614c8e751d6605fc754826f04d224c475e8e5b11523a8214cc181032e3dd47b78f65005e149413782691ef23c347b1829188b21b443294059807a485c6d4805901be2c9c4c88b1f0c96191c44790710522)) (q (ReplayFast.packedGroup 6 0x5c43478b8d003201744ce800707723fe47cc8eb31de6081c1ea80c71381001e0948e19020a124414786ab0d4a001a0b3cf711cea031c770412783aa091203ac0751eee3d5c1038ee0820b3ffc7cd820704023bd42cd8f7080eb01d448182011df501667ff8f9b1fbe3dc487e805880eb3e841068ee280b3080469e40479ffe3e6c75a8f45200208040bd86d11655001e7ff905d1f363bd47a290011fbe081c3688191165500060008007001a011c02c81f7020a3eec27c8fbd0c3e04e403a80811f5e3a440f88a30820b37446e785a70dce153c2fe90450cea40b202cc047001a001c00086e3034a04143278439034a1b8c082864f0866022458786c30dce016429f91170ab619d483c8fb71f7604e403a80811f5e3a44093869d0ae5041635f8637230234bc05ec13510e5011e0068047000e000405e8fbd0522059c2588dcf1ba2169c082822f0bf904167dd861f20be04e42178104852302f482f81670a6a153c6e78dd1209e10bc843428d852e0a2e379870114e9059e05e8fbd117e0e6c7dd861f117e417c09c86030d6e10bc2ad8081102a162a05ecfbd017a0a2c7dd861f02cd0a2e2a785350b0e07de8228602817b3ef445f80bd07363eea05ec61f0711011e0068047096204d405e864f087210cc21d80070002411c77380af051607dc347848a83ef0c740fb428b9b9e374445f80590b520dac14582c303ef26e47da4047801a02f432780071f76000409c8439086610ec7de81f720f23edc0408e9106ee0a3402386970da2327a146c4a71705011e7e090a1008d07de7de88bf1e6616a48dc912b0c0e3edc528813f1f821a5c36882bf09e632e464f8ccb07b6330205ec00d0002001c05e413f83ee1bf447e40bd961e18dc09a905f027239a47dc854f1f7a069443982d525d638b4956808100b23f043038fb71d22494436883b906ea3222006c0bd0522003205ec3530002001c0068db1017a00f43278fbd027e02841f1413f851a3e142cb803d1f76146c3048695027e0db425a830b0862181c27e907f037a02641d7846519f601047ad83a70a963b9c2b6914b056504fe0918323097610fc1a48fb70bf617e412f813f18423f041a086d107fb490464c4353800e000431b8fb91f7a003405e858509763edc1dc8db1072a048a05ec0bd117e016489f8fbd0d6e153c2ad8fbb1eb6187c8eb83fc817b182445f85e9014202740de8059227e3ef479985270d2a048c1a98fbb0c9e13bc28c8f5b23ae152c2b788010eba02f480f4519858633ea277cfbb0c1217a40de86951f5e1abc0c988d91a7a13bc7ad854b0ade20043ae813d0d8a3edc748838f254d13be2ad91fd19f637045b58ee713521d3c74884310152288a1a9c57f0c6e16147dc83530a3100360069276884f05ec74843e781ba002a15fc6970da2302c0568cc0801b001c00083e70c9e3eec15f8dcf1ba2069425f81290dce01d42d3853f007a3ebc90a907f0a86156c2fd80a11eb6061c00643e7857e06942a7853509dd0afe15f8058824b031c773400d9f7a146c89f80590c1210fc1b6857110021fb409281bd238e3e1463f800d1dcd049689f86cb1f7a40cc0928f84834b05140a488be80b322fc2d48bb2800f000400386e70cea13e402c842707ce069227cc6e30b4a44fc5d942878dfa2dea02cc6e700b2028404f8d77132622fa02cc6e70cea0162059c0b302ee060c7a340b39e3e063c7b940598dc6169489f8bb324c618243738059161e04e4137813501020b5405990470c9d016637386e30b4a44fc5d9853f24c6051435f82871b4634bc54d855b0bf601d402c80d9090f2b0c1764059a08e1c84097824100b22ad2143ca9d11b6248c1108862845f155c245421b846208bc10d41a5834a358c14344639ee20ee47b741b5837a06d21f4c6f313d90e6e2a786b6800f001c00083e9090e180c12b8463028a0e6c2589045108a26dc843848b90821ad21cdc487073618941f38e1f0a9e49ba231c603117e1adc2a783e7073604e4822808103f6162a1f4c00707d20002213c53513010fa612b898107120f9e312862b2005001e00083e7000d08a692982b704522c6a1f3c0a1013e0f8e03185e9155e41fc83384fb09fa40f430343c593921bd44e1436586ca045c15b828e86cb018c3818bd2864f25f437a8976861712d4193425f870e0d04597415b8e06267a09fc14520b5001e0038001027e056c3278a9b0b0a417c091853521c60a640f580010b4e097a14cce1f1c2e0ee4709425f8a6a438c82f8323024605140008a2f0a2e416c228830b04be07ac35582c705864b240408317053228f4706425f8616114494890df04ea04ec32c825f062e28420adc001000e04fc0ad843b064612d42188637064e181c27e81eb06c90ebe34782c320410e9e01e814525421c848674365896a05144db884120410c9e19389ac86af138c612415b8002001c09f828d02b6137c09c8433096204d405f86370c1202041ab85a71c3e008470d8d1d166e33ba1abc28b0c0e0c9e13790da82b70004003813f051a18dc01e8d73087e13841f185fb0bf2056c0518017064e05c406c8d3c864f018c4138229022d056e04c8323027e0a3401e814502b60c9c18b905b06570b0c3574327869a04ec4d48cfb179e03647f58f6d030634f20adc323028a056c584432390da0b5e4b286f706450a360ec85e8827f) (ReplayFast.packedGroup 6 0x189c00085d500c60a5c10082b7042e265a093c075024e08341008209843a087c08b42019eb63e141008fbe824f000403a80b300da174c2ea812701b200dc393807d0b0a121a0ffcfb90b823dc2059c0b31eb6475c7dd406d841201b47ad41278ba61754031808d1626082454c8f1e80eb01d40ff8127040907fe0008075048a17540ff407580ea0d24102d2e50e0208121a4c001041a0c9e2ea8244836f06dc380870316e90c2e5fc8a1681bf037c5db42d980ae04bc817424184823eec7d7819d1d2107ee0fd8f331d2206547dd41259f6e0ddc7dd40b18162049474842bf873200e47c04285850a18b2159cef903863b8a092c1251f710a660fe80951fd9013e0278b9485234ae4089855281b3036446b42858d3e1a9414242898d461aac0898285871608fa12fc7d70306060475b425d93da01a4629420f82f205dc7d7420980da109c79942058dfe2f92101cc5b0e0632c20ffc127041907de62c86fb18b9071e4f586fb13cd06de5a786ff169906460c8825c835712d41d288211755064637c926b0de63342006c00d032106964868df88323400c3069004801b184c30f900880030004126800c8233107c08c404780ae266a003c007008d0416082838680030004942800c82cf13ec0b841518f4a26fc4b7405d800e3fd4023c3791d65001e1b983751d6d000600387430001001e0008007008e18e4094862700ba01dc67d80f98586064202ec0470c4e04a434a8d9b0c7218ec304820d035600dc12281bd00ba1abc0db920f034a071c290817d040a3d5c7ba8ee11ef2021c36890331016203c836881f2596338c1658f63050a0c5a02ec627035600dc30481b7048a06f410681290d2a048c90781a501f201746d2852102a213b43b2841325b9017602e817d0d521a846ce8d851eea360c2318491070a4a9a07cc1a5241e06ac6d281670a9603e472981ff1d01011e373907d008d071e0e38ee103fa3b8a0e3c20904063d5a0a1ce671d72071c74040478dc61694268863b008e091404e86e70c72050c33a828f035606de8b681332145050e122809d037a366c89f86e70c7218240a18673211e06dc0fb8297040a28ec8348a42840b3bc47b681ff1f2d07de6cd8639035607dc90781a502fa473c7ab41f78dce19c437185a50996133c46d820f136e199c2ac81f70d52367424841f7a042296c04041b78d2a1b8c89f86cb062e26a478a81b703560a5c90781a511e614843b287230fd615bc278854b0b723dd20dbc68f0996133c03c8081096a2e5a0a1c28f090e06ac907805d034a05f47ab8ee104063db418b831b04f60a1409980790086050a0d2cf291e3e07fc76e414382fa3d5c7ba8f6302863c3202ec2910349011e2ad860723de05c2003c001000e1b9c83e80070002097c3228245037a1b8c35f86c109a2133c89f86e70d96182440b809d013207dc34a86710ce6423c023814705322cc428485430d1a157c02e922306ae1aa40c88297036e025478a88f30eca1c8c14480f9200a3e741028fea85133ae475d881b1d6d06de7a48f4b1e8e399c0db8f42832306447a38e67033a3cf20c8c2890322064c75b4047a27e1b8c12286450d82205c04e809903ee011c0f881ab024e0a5e58d87031649011e373867116c201d4023820f91d61c0c47341f7897e0a3c2438297028e0a640fb820e85133f840ca8ea8841f121c144820f200a3e741038ef68533132c26791771afa3704028807d01f60e5c90e4289862e0a241498270852f06ac0f8807484bf000400386e30d7e1b0489f86e72302373440b867504be121a023c0470ccd0a460c3817d1e790a3e58c8ab484bf01d4093c095024d02466108b2e800f001c00090730c8a04a401e81df01460244046907320fa419c35782c7257e017423d848d091508be1d78080841f08bc0ca8ebb1ca6083c758422f9e963b741078f4083571c94117817d0312399a0b6c8e31581001e00080070489041637b83fc81f314840ca8bc10d89001e00080f9000e1914094810502da01d4106416d813202740b68d7d135245da0b6c20d04be06ac14784b502da26a40b782c7135905b65b0816d02750a3e21f84e1051e26a425c84ad0b7e40fc266805c851f0a3c193806b248227d2147c06900ca490453c41ab841a2d846d2828f035610c425a816d02762a844d48d1f1a3a40fa0b6c4b5028e138c1a680fd052216fc0b7816d074613ec34682d885231a3c14486b4835710fc27081ab135212e42df9184851f2de43818b5284bf3a0475d82071ca5083614786f70e063012082c0070c8a07c404c809d0646083404a8104845f3d1c75b817b1ee504160938d3d020a1bb46b24127845e049c7bb81fd1f4108be7cb8fef04023db2106c14703ef36f402b89ee83e3346c2188720834b3dcc78f81931ec9049e10582051ead04167f58f6d03123ac207cc127000101761fb8857087d016612f83411841011e517856106c60d9c21f4007800e40247a481271f3e09143218ffd1c42387c0de809d008e3dd410087191a7a16140bd81791d7201647f140478b3615546e08ef91d7201141ea80c71161001e1228127013a02643218129024615e42c292df0532001c231804707723d0c7fc8e151f32080469e817b02f23acc7ee8059810201f435186ab01f1011e70c80590d461aac3538047135e0202003c1291566051c4648cfd1b82))) (q (q (ReplayFast.packedGroup 6 0x9e22b4c9f124bd01fe0e781c300fd15862068407189d157e30686132029106e30d862520390e1625183848823156413c40cd819a106c4fa8411142d15760f186e68ab307943734553a5d227ca0b7d117237d04663fb816e819b033408c45499466497a08cc119192a104c6584543815617b22a0c0651c9249a2299c81319cd123625a848c8a63172c8158a2f24410ffe03483fe8a4f17ec1fb45198dae3b6227ccf5d104a33ec6de84f39f0e3f241038ee889e3126c3c744ef895e381a22fc49b08bd0a0e344828289db2424441401980322452271d29116661b9a012cd5f0cea26d434582790d1a437c1398275181e099c66d8025182d13865c5904b11f50e060348380899701a445344bba21212b62328128889302b4467421384261df422440078842001a248c40b18c909ce0a58272891b1a34898446388620e82224c689061a3072101c4e50dfe080a222c2c904e9109e37d8a7287ff136450943c587f60f121f1c3ff07c50d5e2008356844f0b9411342ad87f60ab20d5c2b1035508a60de822883631b1c0d84423879e35c20b5c14902d5084e186821286970d2c2224405881e277a1efc6fb18cd0846108877f07bd0c161d4830487fb4a44357857f118d0cd62ad864c82e70bdc0b9422785ea089c158833487d3107420b8c4687c708c405583ab01a21f2439984bd25150f161a0849706b61e5a156c34109b20ab21d3c79d11f50e962b487c0873702ac0f9835b0d0643321cbd157173e1aba1c5cb9f069e193a1c2c2ab230d0dae1d5835b07f61f8c3e083ba868b0ac4035834486cb00ac6d740f9892e03e21abc0ab0cf21ccc92e4349a1e64322125c44904960fa21a2c4a30b5e48c2193c5630cba2852185caed14e50ab61ad8b80852f11c4585428580ce47a212fc68f01f60b1414e424b8e021122124c6fd1525090637c8c5083ff1bcc62941db8c121bcc0ed41f39746425446640d3815607cc39980d283f71bf464d41f3a4961bb433c41f18d0a21ba0edcc7d0df231ea0d5c107055a0aac60c417386120c1c55d412b823e207409540df81be26120b8c3091449049e20f806704963a5a07cc4d910bd037e18489d080db0ab4157405993d631442098c5c800f10544f040018002001c02c805700da166c06f8dc11afa157c122824d0c82175409340df81be04a400380591b7a037c0ff859b01f2189a06fc00100da0c9c126806d800e016403680571b1a47f406f81f10c99037e003805900da49dc69d8147123a00dc90680df01f60a144d440df9a76051c48e920d22a20d143fb406d800e016403680571b1a36f4094862705860902036c00700b2015c6c691fd028e0004440833103f60a3c0db85d50a2219340318247061646dc218836a80bb0e2c091405b80ba01b202cc0070002016402880df00b637046be8d8d0abe09343208127825226a404081f300f1044604c91ba81bf000402d832704bd016e00380590002016c6e0855b070a121a02dc00700b201446be8d8d1352449202cc1710252000402c81e30489016602c8171000e0004088805b01620cc431e80df072e34f202dcb61028e36941e280df0b46076c58081fb0aaa14bc6c68cfd1b9a1014348801700b6108c0dd86a50d0d044602c817100020e14093405982e2001c000855b00b2044431a824880b3001c2ad80010b3a06ac02c8172835718d42ff41118b3a17fc088863301610166000863305ce18c4003855b0b3a05c40d5810500b20d947488cdf1f7501660828007028e00042eb8bdb118a048c1a48059069e0d5a0b8c0070002097c2e985d5066222043938d8d02e2156c12280df03f60a5a12fc00700020934441820504be0e1619880de86170e14797837706150e5e44081fa87170164082438781da285a1c2c3231d210d1602884b9170905ce00380010b3a05ca191ce81037e399a185cf4306163eda15bc6fb18a100be017834484bf051c2ce855b04ae293428b41e18ba643b20eec401082e318a059c1dd04bd01b67fd8eb506ee3fca003c007036e01b40f081ff0165080604090a303e712d401d839c83c3001c126406d800242fc036407fa00e3e4a003c00100da18c415b80070baa04a419181e1009a01fc000806d000e175431886350166189a0f0c5d50c6218d41004007856e000403686330c6218d45ec800703c214ec66a41e180c6182479786c9011a00dc8d080a306ca0edc1e78f5b1e663edc1b981f2800f01b40008063056e2f6444086350c620784319859d1e5e1b24313828f0ba606ac6b8800706d72d143818b5886af3acc7fa83791fe50ade0008881056d0d4e37a892c869312ac33486ac861706fc7cc42e786760cf43b342b780020cc4000806d0c6218d405980d9052d087610e8818842f0c2c5fc870113cd07de0fb86fd0e0632ca0edc1db0a7640c204bc3e5012d071e0e386fd042d097e0478b12843b1b0c72a406d80020cc403642178e062862107c1e5011a444203fc0390a76051483f807f17b6122a100c62703c3097c0f08f5a83ff220400041e184be0b9c73a4125824a3a42036c001110201b20d3c1e10489049e0d386ff209101d692480ba80db049c0db8075024e01b41008959000207fc93b4201809a036410241ff816601b401b8abd03fe0804476822b0c5e2fe420b85dd04050806059806d1b72373c7ad8f330512083a093c075024e) (ReplayFast.packedGroup 6 0x8722f3c1bd20f506c60d8806282d705ac03145878b0e018a2c1c58300c5179688580628bbf06f484245dda35e018a2edc1bd1551175e0de8aa28bab06f455645d1837a2542115c1bd045515462a880628b9f06f44694157837a055a2e5c1bd19a916b60de85ac8b8f06f495441018202018a2e0c1bd1ca9140e0de85028b7f06f47d445bd837a336a2ddc1bd20e116be8e680628b5306f45ec455d837a42922acc1bd224514c60de88ca89f306f42f444e3837a1f2a19dc33b00c512a62e5806283cb079403141d983b2018a0efc1df00c5078e0f18062813b027403141d383a6018a0ebc1d700c507560ea806281330264031445d837a41fa122c1bd0489110e2e38062882306f42f243fb837a179a0dcc1bd03710d362ed80628633174403142238d7e1b741114015802a018a17dc3a909a24432113c0a1044e04d44c4422793d2092c37e8a1d05f604e46d885dd00c643c44bc89db044e268217dd05f13d20bf409c89790242280417d8a09085e27dc1a5898721f20d04878845b06322684040806b1d7d0d2e3398dfc85f7280482f84b110ca0f4c1d5844105f6261c339834b0cda1b8437385310d8212a217dc2fd027225e422584d9056243c44ed42b18d7a14ca084c3fb0682136422580f9077a1f043e28b110f42042422e4293893e1b82050c95909c62a2c63985bb187e028457b80830dfa33343a9879301de0bf42d480630cea0a4c4e78689054e0a0412880b6852731cc37e8ccd058631cc37e8ccd0cea16a4130c41100c5088e2ed8530816f156413b40a18b52018c04e8c7312b6300417d80a1052604bc13080b704461bdc6674261980232ec301844301da17d4809422398e6300417d82230b52018c07f826124ee19d42ae8c1f09f10a4e2d48063013231cc04e895b069a16f44ac85af18e6088c60084e3151616a40318675058609d413c8b75049a0a4c0ec82b1165a3e0a2decc73062e16545dd44e38b52018c639895b177649dc33a82c709c516ee63986f70b2a333a2d7c6fd19990be617c91b08b5331cc2d48ccf05d200022d4c59518e630fc172800085eb0bd43ab87dc8b2b0f5c85e41bf804216540e081bf1acd16566e781c51ac1163e4b88a3500d229820a8c20702a10bbe2c7846105dd16367f1869b200505be0e48f8681c303840b781c91f46330c7d7416f9f223e0c34d8f8a81474afc05140dba13e036a00ac01502dd14c600a8530816f005405b44e3802a138a1fec01507f9044600a811080a70054029434d802a0d322c5c01517fd05ae00a816a8b0f00545df41af802a06ba2c1c0151779160600a8a968aff00542e74575802a275a2b3c015145d154600a88c48a2f00543d34515802a485207ec01501f9144e00a89748a1f00549614509802a32ba280c0150b0113b600a9250897f0054921449f802a445a24cc015224d0e1e00a8582867b005482d433b802a40aa19cc0150a2d009e00a802685cf070447f40e19fa203847d942d78382398215ac4fb09fa06e400b8174852f496494489e68377375488f8d3e81db06ec07682970802102c6584297870e06ee3ed81bb081210344ff41bb8fb627f42108ca281db32ec07684171949040e36187e6819f02ac0679058817b03bc92f85490ea60ccc88c4089802a05248c140238d864a3200ec0150dce49d42588550802b008c00e8089002a25aa044c089105600562338014803b1b2c00e882b0113252c00a401d802a008c28785130a2a1424280801d12ce252c6a7401d804602244d54015804602f400e80150e162e2200ac01d017a005401185f112d502f600a8103125d007600e8089817a0222081c0230de224aa070c69b1fad00760118015003a1bd4415896a803b0b5c00ac0150112007405ec4330179007601184be802b008c00a801d12ce250c4a68665122221a4011896708c204e409a89391112249c15a88ac803b142428a85130a02143c6a780890676007482081351211007601189450e22246a00ac0230112143c28985150a1214040708d4f208a161c09c8701002a007403d8023067224ac48f891910f221442b3834111c10386081808912ba255c82289390682140428480230b0e259c24c8339002a007409c886900f6222420980671d921a5c34e921f0fbe1f8482b8259052e0382081c0230a1e144c28a85090a0213946a786fb12cd008e0448015003a15d4276857f037601ec081833d093e24dc4918067004610b417388a31566236c31a858a804716342768103093e0054011896510ba028a2c6c49f02061bdc491458b84420bec11e8e92893f2394276433d820613b404492cd10c5040e43e8703020506ee04483391795040e2c5857f093e13b42ba83390a1e008c4288899125e478c43b88db123e246c3328417228e45cc48081bb0fe21fd435c8307105e1eec19e85eb0dde11bc34488f7020612d40708918867b214424f91470ff61cec0448339002a0cf400e8b6120c2029403d891900ce0d049238e8503de3b322c5c57f093e13b43818851125e21dc48d91470fe227c489e8665120115fe2768575011221e49668703110913b62bf813509d916261b98ec28aff2374446895c8aeb12e40448339002a0cf419d8023003a0b1c09984ed017221cc5e683f70c6e47d403e907485cf0224441842d05cd15ce2b98ab905fa2f5a2b9c31105f62b222b7c6771722)) (q (ReplayFast.packedGroup 6 0x4c087810105fa1bf416484a300ce034c1248ca70156101c05e42498592004c37e80d30202128c08780ef05fa054c92f8753152a32045b34153821e2c3c23f40d38202019c2518013021e0bf437e8b0f026a104c05e80a501520e2c55f401b8026043c08082fd0dfa1bdc58782c91442327c65c84a300ce104c5d380bd08fe3302009c10f020203bc37b8b0f05924b34009801b140a28344fd846524560d144d2401b802612c4164801b10aa126200dc10f02024b3425880130696261c00d844b05fa13641d582b121e2212424c401b90b21262009d05f07f212c49668101021e0bf437b8b0f0592004c00d834b1472034c49f849881a7126c05580bd00ce01945aa401b991232a406983331745004e82f83f9259a043c08082fd0dee092412c84a300ce02f40548bfb00ce4b34587813905920d2c87c84390036004c0818907129201ec49a82e502a50a1625886e10dce436c35f851684b312c49668b0f192224cc24c4249a0be0fe4087810105fa02ac5d3835724be1d543e891a90bea24d437b8b0f17e1040608782fd0dee2c3c09c82c9020209244be8a8114fa4b342098a85015619e439991c51489040608782fd0dfa2c3c09c82c904b225ec53d8a7f082604041168357150610cc07891d309d643e4543847b06823f347f98fa7201a072404a901b0c6a0fd2080c6fd027209644bd8b0f14f60b2453f888b021e0404236895309a21b0453286e7175a2a0c21991e10a29096649a92cd021e0bf409c82c9087221ec41d835710fd043e37e86f7026a04e40878a2d10e210e4515410f84b2119c12c810f0dfa04d457988a50871096608786fd0dee04d457f846515e9043e27a86fd0dee04d4164810f131a2bac57f8067259a2bbc0b683da821f115427a86fd161e04d409c82c921f2043c12c8067045a11c42098341050a1cdc4d9832f0aba3aca238c2c915d2227c21c410f8dfa04d4087825988e6262a087c9530dce197458782c908aa43e427a84a30dfa04d409c80670a0e104c1a088fb0fbe1f8482b825906fa11c4087832f01023aca283c93515d113d637e86f7161e04d4571889b08722b82276c517093e1b8a253c4eb08ee0b2426f86c3158e0ed223fc0a501520e2a239c83d087312c424c425184a209da1c5c433259a0b2473484eb08f60fc41c584d1174a1b8c32e85b108721bf45fa44398dfa2fbc4e38d9117f90abe0338ec685531bc462841ab962a398a036c06d055206ac157441980420e561ca81c1039237621cacdcf0386387a105cec11cf2082c76941ab835629ca0b6c80902d90b2621c84eb09660b2202fc05f004d0b260388245026a263c25384af08fe11ec46f84390aa6026c04f841905920e5455884ed0b8a11cc5e186070c990e5644083950c9d13b62a9843911be263c23d847f095e129c09a809b013e091420c82c901022ac42e28423078e11cc326881525c202fc85984ed027e0c6c52182291e690b26122808109f6141c2858a5108ba0d5428480bf066a017c01382c904f10cd62aa8334892334045274445839a3584212cd6f039e359a0e6c1cd039607446ec41cd9c3e07346e744219b26366436d8d8286ff133c266837f084a386a20cc4df011e068c23b898e861f24c43698518854328e42098c4a84bb317c2098c5282cb314c62f88f913da2d4c12e890480330e4400c899c81e30594049843309be106403880f107d60a84198864a854310cc26f8165012610640ea40f189be10cc0b280930832075407884df086605940498419259a04e409a8331061e4a4c552846d0faa134c16d8e69208a13ac8e082a125d61112078c43301e110662d681a3090217520b2c43302ca16b4110d05507e1059612a843309d610cc82f816504420e2e37e86f718150886219813502ca410482f84af094e04fc11081d507161bf437b8aff193e32e466580a91dd5059621984eb035a11ec2fd81650bb611b2164c0ff0591105620c8421082a398a210c1cd039e399a20cce9b1cda072c75c441583a23a42133c2c70b15095623d843309d5094e1338276835b41541fa4009a0da1d341298255001213d40d643e3811a015c01343bf8c1a37721bfce431c82134a150c47d054109c612d82c104e1049e0838c7904620f8c628837f18ce0efc62e83ad239210ac23d812707e2027c89743bf883e019c11885b501aa1cd43e1871b077e476463743e3a08a118463383e318b910364c389df06822782204cc1b0dea30520b9c1730ae5101668984170809001e1ee8007052d0f761ee89e7083202821eec417082a27a2003c40907ba49240038c5a87bb0f7424889e88813028462c924907bb0f74631840d13cd0f76210840913c50cee1ec82ad0f9a1b446ae42f9881617d41ee416f85f205bc7e381c11f4905be0e7816e85f33fb47cb81c31f690bd67e28f5f03fa3e22146c52521a502de14680b714e21bf493d40b7851a0cec5148a71110e298c38186fd0142089c54785f1139e03d48a187530cea1e4c00e8a41054608cc17c82f504a20b9405b45f194e21bf4547828d0e06116c050433b94e21c0c09a80a085df1a2c346849f06761b92111c13924ee0096878910f058e0092031c22300c502de05b8062837b06f417740a3837a028a011c1bd00450ad60de82b48bdb06f489c4127837a049a088c11100c517a60de872683c306f40f0421d837a) (ReplayFast.packedGroup 6 0x39046968cff01ba00ba019c1df007a117427e826900a606d4010907d20e6113400490770392062c7138de71a8e386c68e80dd1c260d1c0178107010233ba017c337006600bc38b87aa80a7133c6cb82e280171ec42268071008100262268009008201c43d88009814614fc2f3805300da028c137848500164134029826d099e108483e802105c6372c69f8dc719ca242c1678a5f146a0a9400483648017002c0f280a30a7e172a005c0a30a7e172c00584210041002e051805300da00e4136814508a6050483e891d1a7e37546e38dd91a2203740198337059e021c96587770016010c04c400980121cf2036c1df1b9d014e051826f04da0db40a284cf00a6108401082e3123a2204036839901ca351c7098d1d1c3e385c0198525010a0ee48af877681cb0084137826d032203941678deb1be234546f68de50772032419689e081cb0854267826d05c609bc0c880e5065a37fc7008d191c120ee44ea40e59672274410f8bd680db08544408395028a247403681151aa235146a182cf01c904560a2891d022a05646f58def1be235ec28f85970c46043a0acc4810906121423b82cf02b234a40728a0682b30b3c8cb87770f1a1dac406815901ca100c6bf41599c0a09f46c74115828a00e422980510133026401340e5865a066459c406d842a0e546a38e131c36379c68e8e1f0066188c28d80850b2e043c3bb8d830e7e061408380e480a71084051805319de09bc6fc8197034a12148268333146d014e01081c102b2133c051826d05c609bc242904d08ee12041cf83a30a7e06440a28453090607941e88115011a051c0138053008606ec0f48197065a01b451b810b1aa907a66bf8de503020b3c146899480db065c196806d169e2b2c33a85b307c506ee0e08ce919fe33ac66e82cf03d205fc13e87fc822b028c23b848107460e7c13780210382051429f81e507a205640c884510132017c2aa8339127a164c33a81bb022a33fa0ddc1c1037634b470480c5032e0cb48f341bb8376031436b823483771204241848508ee281c197862506410456675832f0c4a1b5c63d40a3814606ec21080211bc2389c0e081e51c96133c37281611c720cdc6ac8033007a06440a28481090a11dc08a83a3073e34141e881ed04d24134707819702160cb451b41ed8042389c267845305c637d416780dd03da34d40a38d990302292c146cb3904722d020f6c141010e021402289cc822b028c0dd8e39084200846f08e270382079472585251ab200cc1b68145123a34d40f680850eee41b43d7878106860ee471f83991c8e188c1bf8185051a0454707428d833242ea051c421004200f40c8836d090211dc83981df0746269c0518139022a00040e483d883771084010836d051a06ec6ea83db110210621edcd3f08ae1ecc40885291b9e133c22681e50dca376436d859718e213dc38885b8851b1084010803d03220514267848108ee0a3470981c103ca05843728e370a461b6c1f19033101641b40428d23123a0f6c1cf43e38c123c9411a823716a50f6e229848108ee24740a383a319ea36241e88436851b0db41468d470316115c3d5906d028a11342408477130e0f6c1cf8e17123a032468e43db889a261c21083db045a08645f143db80420514226848108ee07940b08e1f07b602141e88d1d123a0e8a146c5290842008401e8191028a133c0e081e502c20f8c372854708b21b6c2cb8439123a341c042877b0e460a342dc83b90c4635341cc8d508873114c240847707460e7c66b83d1046a031468381471a6e10de0c091d516a508d652589ed046a287a210c19124c50f8e267844d03ca1b944c383db07c610ec26786e5089a02421f1c48108ee0e742c284eb02510f6e1ed8233046e31b21edcb4b04722dba1e8c6370af612221bfce391c96149472586231a6a165c042877b0e4616e4210837f030631fa0c8c0710b760f441e68071086a10dc0c88d0f08310646267848308ee41f4372848b03210f6671b8e4b094a355436984f687a31334240847707a20e7c1ce85bd03c90c7e165831e85af1b243148f2e839706ac0e582d71cc503b61fc80ed072203321decfe3030e3dd202fc4850902114c02f43a59cc20724736438b831607242a343858b4614ec1fd401f88f213aa008c01f0022352a1c0c4b913590dae3df8fb486af072c795434b869607240e28f4e86973cac0e88fa48047008c37142fd8a0a0bf21a2c4b523190bf628684ec85830cbc000410989460422158c41f07010ab620384ca84b34774558424981e60e120a3c14707c506c622181b0841f00f410741e18582161a095c4010fc904460f08952821f060c6ba40d3861204aa05ec09d0221006e200834101f203141d283bc80270b2458786fd021e0bf408080ef0026006c05e89f91406128c0698a0b0492020c88e89dd097a130489f84670b62261c15683410dd60daa124c6fd021e0bf40808013003602f40698b0f13f20b245018a0b06b6128c07787550eb21f441ec86eb08ea112c233898682a72d5c92f40d390d60b245018b0f13f210cc8e984eb130e11ec87385cd0b0215d437085fb0cba06b447d80a50ad21f6205ec013021e040407782fd0dfa2c3c05e82490866054c275925f09261d4c54a80d284931bf40098b0f017a0b24643810f020203bc17e8c8f080219e467b874508d2034e6408b5c817b)))) (q (q (q (ReplayFast.packedGroup 6 0x14602482451f7901260248035042a02345588e1f1c42068a024cf49031a3ff430e80cb006a0acc7fe80cb132207e416c8fec806b3be40768fbd006a3ae4062802280871b1409e9003111e3fda01ac0ed1f7a3d2401a804902a2010c0288f7502ee030c3b4875d031e04f47fb888f1be6400a0c7c0371562023c0848d4a82a3012401a80ed0bd606ca037c2431fc5012607685eb0c9600d601b80ed1f7a3be42f580351ffa03241ea861d14120e441fa9255019a0da409c807a806b03b47de8ef91e9200d47ba804902ee030c3b4875d00de04f47fb838f11220202037cf4901da3ef47ba81771df22ac41258a9f1fed00d601b80ed1f7a3d244a08f8120060db41c78521031e48947fb8801006a1d74037901e81db3be47a48e1f1c42054475c8037048a07547cf82bb0eee418c3b580ed1ffa081c1288f7512823e041219003071e3f8c2908ff7032600d480f42519c3e388490d817902fa3f8c6c59002840f000421d82de81db091477c81d51f3e0aec3bd87a3040e16640a88eb907aa185480180ed0c1217dc6ca854d1ee903b60a88eb9048a186477c83d503aa3e7c15d877b0f46081c2cc85eb0bee15347ba807122ee04e407641519df2000409c8245049a075458781511f3d066e0cd818d200616ec7a44041a0f20104128838285673dd40fa8d5307c106060c0819b054b3dd42cd9002811700e404584fb08b90a361c282c911290a16093838883833cd40e0835685030cc40b4420f8502172425485a30b86342c84c820f049e06fa107c4810b3a083c0048bc4850316842cf801f0b86167c1eb86e084fb0acc77342758a961eb42b842719a822faa136cab1011e078204cc0991cd609b45c78e6484db065435d4027806e02340134267951a2cd212fcab70811094623e912084970f2c01f85be846b47ec1d584c683db174c272821b044e08641168be683d307a40f68ec082bb07a40ae81eda01a0ddc80841e983d23afc1bc900e83d30dd42c441e1865211140d141dd83c2077203fcab10bce16ec29f807e83cb070474540e19f7a400c30b900880ff03840f0807f05ce16320eecfa303ba3f5a0f0cfa3039e07047d541dd83923e420edc057205d059e0b385e6813339ac0c98098839b2f245f28307185d071e2138a6e80df08540e3806f1561071e0e68424838b29541838a5e820307140808067004504060808a68838b322437b8c4680c71b9c03186e0824f182493b86f9024e04e418541278c1249dc37c81c50e023174011813515b6049c03841c58e02182493b86f90046071409a8ada838b182493b86f903b607146339045048207742d881e118de071c32e90bd186644f43a887c30e35077630492770df2076c0e28c67208a0904373913f0cba30cc89e87510aee23ec0ee41e18c1249dc71e81da83bb38f463741c7876e46e46c88c6e838b03bc2a187d30eb245ac5f44149828a052455841bb8ac2319420f8c48834f004c24841a5807a17b208bc1f7022e071a0a1c143074a07440e28e8a833b15d41fd419198aa02ac568418b988e10046244187864a00020acc68f09621ad209fcf751f3e3be496d9002823b0cf435741178802105c0ee86fd197904560e3841708261014085c6fd192d0426164800081cb190c35740df8972099a06ec3e91a49028e20e925a8133061c0ce8e5e810b23a4315841a80bf017c2c7406d9d361b5c748405f93a6328459d4053859202da013c04d004d00be25c82c50d1e15bc07d8c0f1c52096c138825f0072172c02881e08047008c0e38217005e1c0c37b8a1b000243c44ec803385ca24d2017c84d0046045c10b81c70a2619d42e685110dce2e944cb85d30b8627842b39129080a0204248840d21f23b1c21f863d0c8218cc35686af1d923a54766847b03061bb41fb8e7705a63afa011c4e5004600bc12582270e02213433a845b21e2007437389cb13a20a8c1638689060625cc0798135130a450c3a9879305022204128402f80461194011905f130e004c01789ed05922784219843b13c6277c19d85f5137900be00982c913c22134011905f161e0a1428883f90866277c32e8987081a0d744f1402389ca00bc1138013004604e44b9402f8e021be44f54023827e004c1648b0f109a27ac4f089df0d0a119c2e68987081a0bf42ba8023086604244f14023826a261416489e109b2112c58789df109a008c4f184a707560f144e880df0dd214ca011c4d90b02478437086e3075219742d883c311f500864278703109e0084380886680432184009884e801f00bc00484cf090611dc0d3803d20e6077c010907d001e093c37286b3010a352a010c02f023a014c22681df20e6069c02f806d03920084931824f004600ca036d073034e014c017844d001241dc71b8e091c8233fc6aa8377021629da02fc053005e113400490771c2633bc0d28e1b06ee29da029c1a7089a002483b805304da062c26786e500da077c0e4802100be179a042c2c90251017e04785e1090611dc01790730d66077c01e8009028a13f4298805f010204e4094406d80a61134004907704da151a029c02f20fa09d2017c44d001241dc01e888103be41f422e826909fa014c0da80210716077c127803d1102133c83e86e5089a00bc2f6803385920242017c00903be053401e845d09fa09a402981b5004241cc440844d20ee00cc71b8d551be2) (ReplayFast.packedGroup 6 0x11493b84b500a22562037c6ff124901264ac804524ee01bc024813314de31641ee8217008a49dc25a80a112b2086c233911318d606dc60a849b0a810126024813a80df12d449080518cea018a024d277004a2562022c95924ee43c4022927712b236c412680cd088e012485c855524ee19d46d8802500a20b0c1304051842e06dc0408295040a0c5c10f820b1f8a061c2484049888e033410b824d12b249dc33a86e10d7e36c401280450656123c0db8049040a0c5c10f82f5062e02042d7855b1b7a393c098898309e501268808825026d011e17a8f7b03ea404a022d27712b201140128db10cea140c2e886e1093e42e40db853b0656093c24f8081008e205415a8f2e808f39c42f48174802f005c6a540458b2a2562021d1810d4e15f414940398d5e1ad4346833c806b024c97340218042079474d40218392073c73f401f803e00e42ec85c9006a01c41e6809b013e417c33a81eb004a43c437084cf048a08ac3648001027600842ba856701fa123411f829703560b9402f401f803e00d493b401f807200d403881bd026a00e41e683c7003e1b0c01a8071049e0c6c16b81ed159a3cd201dc6bf0dba094a01cc071156200d4127402b816e118463c8c65189e029c015403580e2174c1228ab0805704d456c4029879a2ac2010c14b04ed00663cf82ea800f0dac7ad40058046000400290091c3e38840038fbd00423be42d3801909d2031475c8037027200a4219904500f6013c2ab85fe8053008477c8135000a402405780130c05008609a8019000a411c8044019800e3ef47fe80c901963be475c8001026a45b2003c0052012211c00c8eb90e863d2400290091b363e7c0038f75200600a401580210c12093a014c1890d8a1d6c84f922d05360a6477c4021800e3dd400c8eb9031200148048d9b1f3e00847fe863b00521b143ad8765245a1fac77c823b06da25a2014c0052012006475c80211ffa18ec1274027827202da010c0052012366c7cf80071eea031c1bc8ef9012a3fb40fe829b0ede1fac11d8f49034a077a00cc007000a402412686090c7200041648019161e053200cc74320063f8c34e9003077a3f8c7ba854b006e00148048d9b1f3e3d24290813f012a17b47f68fe31e9207f413f8cd902c5001e003800507924022003c005201201dc75c855b1ffa031c4648ef8800b006401182451f7a00640108ffd000a17ac06480cb045a00f477c8eb9011a069402685bd0c92001c09c813500ea44ba00cc0211ffa006400281df03b23ef47cf861d004e3be406491e4804f009c01a8eb8804f00140ef8fbd03b23e7c0f780211ffa00640658990804300847de80271d7200a47ba83e10ed242240fa8023018a3be400c8005163608a468782391f3e16640d4843d05ee0f4c5078fec805300140138eb900423ef4011803d018a3be40a380ff1b79009e0138f75005201340108fbd00863e7c0f78599000a00e400c85eb116a2af41b6838f200603847fb851f04ea043c1db81a4804f00140a28029004e00e470f8e21030a3e0425b8044805300840218f9f000a00e47de80191c3e388477c808700763dd40c28f81057e090c083836d071e400c7f18ff70a3e48943ff880520da1e6c014808b00fe09ec15e403b9df23ef47cf81ef0b3200642a6803b216d010e002804303b1011607b87bc808700847de822b000a16f48c5403b84522642015c109049d00863a18004803300143a1803b1df200147de80471fc6006475c8045018a066c01081d91f3e09a478c8141010e0aec7ec802b00850066002803d1f7a00ec77c81450bd601240c280811eea060c80183991ffa00644574049800a011c7f1826f2016041c78c804903b2498c3d883b70e3a3fda024c0471fc6046c002803d02263ef470f8e211f3e012480181830f7a3dd2024c0471fc63c6408d8005007a044c137900b00763be470f8e210a6a16ec1488289057636d452b87771fee0db407540479f7a06640cb817f20063ae46ca8f74807700d475c803b03023ef2021c3e70eed00d60028039214604e400040059e9200d40028043008e3ae40268e1f1c422af4801817d032601bc7ba4047832a05ec1524043808e3dd40248ab1006a387c710805122da3ae4001804280a3011c7ba8035009202345588149000a387c710812d034601c402180971d7201340284047806a01240468ab10292001470f8e2100ae076c023812d07ca014626984e30b560b6c05e404380923ef40028f4907c2435c0214049806a00ee04a86ed1fd900c61e5802d807e17b2002c035005a3ae415c80351e923f8c002819302f20a92002c035005a3ae47f1804d1e923c640188005009201440aa852d1fee0e4c01d807c80a300b475c80350b363dd47a4875b213e13fc28e4049800a3d2478c8031006a00b475c804d1ffa17ac80190290a42151495987610eca09e43a087eb0ae20db41b98ff7007614f41aa91330112115408380d701cd00167a48f1900623ce401a802d1d723ff42f58037004e035c0029003205214842a292b30ec21d9413c87410fd615c41b68373225e3fdc083853d06aa11540734005956200143ad824500910016836909f006a3e7c558859b1eea09140024049829e3d22016cf4900a200b47fe85eb200640a429082f2805b01440248fbd006a3d242cd8f75005a07547cf402d82f600b406d875b029d)) (q (ReplayFast.packedGroup 6 0x453c0da81dc809712bc01240419d4a009201ac9e100ce29a2007c00f00332c3c012400f86da0b7c00c84330592137c02080f123a600d4025802502724b340118135001e014c2b58a37004a15942b584a100ce0154150841306e2112c5688bdf0d0a03bc060916a80ab1dd47688eb503a21b5c1784053804a01645398be915b6019c054831119f2395c76083eb11e1003e0208023259a04e4025802523a603c421982c9001e317402c8a7318de019c1a08ecf173e3b1a007c1350046012c01291d3003210cc164800f00a644fc87c80bc80a7003c09c804b004a0104078843305921bc412e8cf114e9003e09c804b006a17e48e9804101e2003c00c8433059218e45cf8259004613e423686f1004a317c12e8a7511f20aba025d1d308660b241b084af23e600fc7034035a59a04e48e9804101e2006421982c9026a00d426886e3208a191496f81a725d60c3c0b24041886639a421982c9008244ac01f836109dd01068f9801908660b24029804b061e1b9c020404b801e006455891f3086604d4029905f004a012c36592eb017a05a402b81db012a0b74812826b0132024a029c139034d012e21984eb08f604d482f91f3004a003c00c8ab1009602f431c92eb010e0fba025c00f0032050c21991f3059211b4020c01302c9003e0a2801908660b2426f804b001e014c0ef8649026a17e41f583ed205e45b402a8ed70082009405e8161097d014e00782c90349003e02584330032193c029843300ae003c0e9813502d1003e219805300ae003c26f81350b8205a202bc4d10441014e587804b059241e40128433027204d404080bc80972c3c219905f05aa10cc00c90730c95011e0d581cb0645006621980190c6206b4023812f0636012c4a986c30b9e05a2025d2cd008e10cc00c8631035a04bc18e831b208a39a4297825b04aa439c1f784cd09a20b8c06192eb04ed011e219904509d612cc04080190c6210cc275847b07de11dc0d684df026a3c8c0258331008d012e2688110808f0064318843309d611ec1f784d105c2008c259905f208a009431f804b00ce011c00981c4808f10cc00c8631035a04d4275847b07de0ecc05c8057004612cc82f9045004a0b2431f80af0202104c023404b9d0602ba00cc05309a210cc2758477026a0b240518ed71cd20d3c01284df017a1f9c00c82e1175217040eb864d0bf6098c2a84019859210cc0518ed7004a39a41a78135017a0b2c02984d109d611dc09c805b09be0c7413d80c70ca2018413280f10b8200642488ea31d4e0dcc02540c780a61344164843301463b5c0128e69069e04d405e87e709d611dc26f81690b8215440eb85fb066a2c3205ec31b02e607a2030c2e305c2099418e4053886613ac23d90e708ee04d416480a31dae39a41a7802523c20fbc1f88635216602f4029853b097e0c6c0b9815c80a7137c02984d300c2154205ec5a9154a0c6425f4035806a0fca051c0bd0632411405140c38592113c1fd84df043a254a05ec139086639a41649175010102be009827081470b2409c855c814319f4373409f8f620f3c122826c81270c7441b81e880a7014c1d08024810f1344371407d804601f4373865d093a13845f18ad50ee644fc616407d814a1b9c32e8023081e135c24e84e109ce2f8c3fd81330e7629b4923821f169501ee7618eb7059a3a22019c58302d5009603d8087004a01f4019801321e21c0401286f7193901f6381802480f700940498025013e01f403d8ade813f0094050809f010e009437b80430e061c0404b8c9d044e43646498c8516b5007633a827300390286012807b802601ea04fc7011871025e0098026810f0094043807d002607ea049c13500f5022e0d8833c810f01ec012407d8e02009203bc4df0ab1009603e8043122e0094625808718a601f40198511056d00960438c53004a01f4019891709aa125402182b713be022c27381330fea143c5338a9500ee3042045c0a3248a0fa2043c07d0dea00ca012c07d020a009403e803321e20ada012c025184d01de9348b44804b01f40218acf023e277c0198917056e49041848511189625fc03b924507d2355c077802514cd01f64ef807d188e021c03b813914ce04d456780ef03162f74044c0ab22d617d48ce40878112314c1548089259a021a044c13914ce04d45678089184e047c35e913d06121d440458c4f0482024c344845b1821024e09a8acf0112309c08f813914ce44f43a886bd0612022c627875910721bbc2f78bdc811701f4623813914ce04d456780ef259a10cc8e98c5109d6312c342847b060a0dea044c1350d860a04371408783fe313a03ec07d0592313c215807fa0be049a03ec135159e0b2462789df0272299c03b81bb01de02ac0698c270de6314c878812680f71c0c019c033186e01ec6264033989a042c6268001008600cc082407b8dfa325c878810480ef312403b8c8b00261c0464640778e06312203ac4b120be19d449a8063088101be079893a80c3196432a827680a71b2479783790396016a028c1b51561012609c8053150101160778b0a808749dc4ac80430bca010c6d890f10bb2027c22e85d7003d010e02180450e020282022c703008701244ac804524ee080c25a84d700de01440128db10cea444c1c385d10dc206dc9408043093e2aac78d8b9310ae0fe403086ff160602da028c04900de) (ReplayFast.packedGroup 6 0x1e005804312a61b9c32e80870dc61ae4360807103ee005402d80a10b22008c561828f12be001c0158025035e1c0c26c844b02b6000419286fd197a17d4056803508de08d4168821080571384034849711f60d041ff87d90fbe15ac87990570e720ec41be8e6f197a0d640528526802b008c021800b005600bc4a986e70dc601c40fb86bf0d82197400a85630a020094050828f00d228542c840158016010c4a986e30d7e00ac017802d002a33cc37d868500e207dc243803518c617ec0188646806b0eac2fa92d1015a20d2018c28f005e33cc00586c10dce197404380430b0217ec1b3843107ee009404a929d00d215ac03d8a15010244242c8402f8df62482016c00b0b9a010a015c0230086002c4a980a10b2224a463a86e700e207dc32e8087168613843f8802521e606bc63383ab05f20bb2005c043025200c412f868f0586002c01580fb070204cc6078dc106360a7a015c001005a00ac005802f00e2010c094803104be00ac11783af004a008c1338067058612b4160805d072e3aaa017c2e505d2310a005c03104be010c094802b075e00941608001064a008c106802f0626099c00580a914a6497a015c03104be008c016802b041a04a4000804318ee1b4c02b80350ac616142bc80250c4e08240348693012228540918039048a3a7c036866b0afd00e60118043025200d42c280250c4e01a4000802d18ee1b4c2b1803104be1a4c0488a1500e2048a01ac057006a00040168c770dae04a4018825f0d1e008c10680431352099c1a280250072019c35786b5095601ac06e8bb122ae3b2c763864100aa3a52035c12900722e8401a802d0056010c21683ad21ce478408e40578062097c09482c3025200c412f868f0086408404080fb0702370414f829d04b604cc18d4039825200c4161825e806b00c412f812905860834011802d18c604a4018825f0d1e010c810802507621f4c39d8627041a0ab401140318072189c011802d041a04a401a86f7095a0b1c0188cc4806b00b463b8039006a091409480710246015c163826680af000436986cf0db20834186868900720a8c313815f006a091410a802302521a54021860900ca20b43c887950f2612b42bb87711066024422f819f03421bbc47d80e3218e14842f991b30ad900e63138023041a12b404880310c4e008c016820d0072015c16086f7050604cc57c4057804600b4106800118ee318c3678212807300e4106830d025209ec08c80430702189c0af8035048a00b4015800100ae0b0463b86d700d619ac19e855103620c5c7be406b81ca0ff202bc15f04f63d9c7b5808b062d00d6011820d006a015610f8626806b00e4106830d0d1212b4048844b04f6008c016802b0252010c02a800b063a02a407a8ddf1f963ba43a987550cee04ec79180bf0e72037c264802522aa189c24b8fc306de00d202ac20d095a0244011813304ce126c3c78626807312b40488023005a083400086d318ee189c160828315f204cc018c4f104cd00b63818023008604a4018802508ca0ebc048825f09aa0154005813304ce00b4690840b1736189a016c031004a010c09483af04be008c01684310072410c31388a102450156094846501221254018802500860ebc12f8585096a08347ca84c50816048c6908055173900e62c284b5099220841b08039058e0802018c031083a008a018c03104ce12ec018826700ae04cc00540578122189c5a187fb0e7600d61068023041202a48b8400b97aa002a018c6270062097c03580350ebe1fec39d820d0046082406a4035825213543498090806304a408684d508ca0242016c70306a500ae4b186f71241009e369915c8017340c56e40078a2a2ee2002c4671f1a091c0f48024800709140018005079e14e40038077084500160028057000614bc011800b0002137c09c905f09d611dc2579099004a46942f18099005a153c235822d0055002e01180b100020234164800f026a17a405d40058046000c0058027024a3edc012800500060f34208820f0bc614dc7e086cb00163eec34b84f71e1d002e1e6852f0c7a001e2f1820f0821001621d80008007001c005826d0b76049401280a3015e09b40f58005000617a40b3400b8f6209b2003c26d0b76028c011802700620f2c125827d018a00d2002c26d0046373c00580b88007000c13680bd01821ec47dd8f5b000a024c13680a31f6e0494904802501b2001c0d28429141d03062dd826c817b0014049826d0146008c062827d006202e62dd8026815f10d400040a3804602c404680a3088a0ca40d18ab0814716ec3d88056805b008c0588cc9013e00b204cc231083e3ee2049ce9103863a0203bcb0f0001009e1188219045a009c5f34035800a10540e192631d01009e1168057004e000475982c9001e10ec09a85e9004a371472991b9032203a41a080ab18c1009e1188035000201dc0498461004a019c01340938bd204e405b813500ce3714822802480ef00d400080c5046208b402b83f91a3a3bcc77b84e906ee00942308ed70746316c632835923f60eac09c81350f9a02dc56c87c3117a0f04618807718f500d6062822d00ae04242f48001001e10ec09c8135004a46e46e28067006a3bcc1a08a6c80c30a34227405b808604a44a9913f00b31bf43818c4080af0e8402d802480ab027c0384053807a220422e84fd0cf6))) (q (q (ReplayFast.packedGroup 6 0x4019c0330a7a00fa028cb710e1633b201fc03f00a100ce6fe803f00e200ca02cc03f03ce00cc29e8dfc801f003c0054037847208945f04017806e005c8b4403d810a00f202bc0610001014e008800a807b191c005401380460004009800b0e0200f2009c013007b000402b905f007a303402b8053001e002c379845b1869014e1fc80531672019461580590062002c670823725da04d456440599856015c258803d181a1a3c029813503e62b2202ac01300a900f60268059159209ec5e7800100b200f402982c9001e008c00c8c29185602ac0a94059800e00f602a803d009a2b2201ec0010046002c380805720be014c090827b062a2f3c08386f3186a001401e90d9185230b402c8c2b0012019c1a08db100e600d404e90af1d7d01660558543225a4aba02bc00100ae30cc02c8127001501660298135001e00645648c2b014e008a02bc001024e004c0054053805a014a02ac7010015014e0008053012e297a029c70114bd014603881e6809f013c03c400b8016013609a8000808f100404440438bbe0782010c0210005006e26c801a80771b9c01cc00512a500d6002834c80670db41a84025871a0092017c57d0049005600282ee8017002c00a803316f9002e005801515fa002c00084e5044e08cc09c80b700ca00bc24d801501de32043a5873900661bf4669905f07f20352019c6f70017000400a8ad90016316c0198139016e03bc2728227050a417c82283f900723192019c00b18b6005463d800102721394113802f016e2b645a7806509b6009468b88f5050a00cc4e782ab049226cc3a387530f8a15dc3d488fb09861b441dd4033858600d40ac400b800204e405b8ad9002a00bc24d844b001600cc012403981122f9a01ac3270d6100ce09c80b701de1394113828520be0c0425883f907363192017c015006600bc6364033802a308c00a802f88ca0a1200ac023005a005405b80ef007200cc000802f0d721b0c6188acd023e339c3a8803521b231b401e8c5b23463194822802516160a8c01d403d800a01c201ac00500e200bc3618acd002a02dc0198c3119ce1ae463c8751023e00d400087d90f6e03bc01c8c5b08ce31b48d18c65208a009447a8067161623ec34e88b6805f005401980b7006a00043ec80ef21de2f9c8b587550fa200f4017846718d900f600285dc805f00cc63c8c5b005e319437090450cba345c90f403b803a000201ac0b701de27c401a4039806600543a289f1044602dc0778035a2d62f9a019c001006600d401c86fd08b6311201cc0350002116c00a8001027202dc272822708ce00ec6428286806b00540198039000213941138acd027202dc00289cf062a0a9c01e80830ea62a540378025208a118403a8034807b000437e8c4521b230f400285e500ea30ec822802521f2017c040918e80771bf46634039800213941138139016e243c2338955190a230a019c001027202dc36187e7000a44fc1a6803905460a9c4e7809d04b603fc1af803302d100e60008139000a008c05b8b99002a43c401ac6fd01de00046038cb722d61d4c3aa8a950fa201140178025208a2eba00ac01521e22b344558015000243645788ad90e06089c2588223000a19d42f2845b00c602045738315013a00945118351231d00c621d8024805f10047f3402b886a0092002c245000a00aa00fc173063605ba002c331000a220400f402d82720002002c0050bd2000409c9124800b0914002802b8dc61b9c36086c30cba014c0284005800222040018135000a1b0c1404005848a1d24002401595f61bf456c401185920002005c461000100262178024800f004c000400582e60c6c0e040018002002c02185cd126a36c47438675000a171c00885e70a1e00ec3704005801643c4000c00b0086000475686c303ee42f4081913f08da197429b85b10b862c1c0ce859100463644012857b03d6170c829800508620ed423b8009255602cc32081be800b15ec1b1923f073a00dc23b811080030054015800118c6008c0038cf318ea1a14002800b0086174c04f808724ae00940f88486800b121c0fb8117006900060058007002a33cc02184670b22112c01586bd0b9a248417e85750bf60d9c92281f709b2000456b811f000a17b4021800b002a33cc2e6802b12420bf4233859108961af42ba85fb06ce49140fb84d900022b5c08f8f23000b002c02190a707ee04541d4915905f500060058043000e000400a85cd0056248417e857506ce17ec9228023026602d40e381b91a9600dc01e802d047a07341a581c102ae1904002402da14e0fdc1fa8025010e019c32080468057002c00a804308ce16442e6802d005e0bf42ba803100560f7a018c0230816002c00384670b22125426a848704321122016c00b000e005402184670b2200b4633802308162d0c3f890f3006207dc2e9809f010e495c01283b1090d00c61d582f9090d00b60058043002a173449482fd0aea119c2c8802ba48a07dc1b385fb092a13540118417228e1fcc3e182fb20c20fdc012807d068216c43e34015800e00041728058800f002c02189530dce021c00383f9002a257c2e6866f00e20bf419c91e1022d005600383f90016010c4a98087002a13ec27e91811e36191401180710c0e037484e84631a92013425b9124802b0fe4005804312a61b8c03881f70046045c20b89210b01) (ReplayFast.packedGroup 5 0x107c1fc8040800f001404e4003800204d400780170016000c0038ad28017004400b8001001e001c62a4003802e0004001800f0016001c634400b8002002c00b80191bb604e4007802b0062009432e801f000e29ac63083a719cd005e000800b0032376c00181390046101c00b80ab004200dc86180670fa61d6439d80d100362a24536802b25060092010c011002e000c000800b00460084024803918bd00860088023002e02ac000800b080e04e40158025004219e4399909700aa29a200bc011000600040058139026a005c013800715a1009e24b8023080e0d0407c915b00ce19740188a2c802f001c00b40198022016200bc001001604d40198ad480070044000800b026a003c011801900ce128c003800315a62b4407c84dd15aa47643dc40038022001c000800b004600640338135001e000c0c88c55212e101c067835b0e66130c1a44003800e000400580230032019c09c800f082600dc0138017000616dc369915d18c200ce6ed8e691bfa19fc295402780460004005801900ce00dc000800b0046104c003801900ce04e400780331bb631841a080731d661b5c013403980ce101c067835b0072130c864403980ce1f3c3e98a950e76011419980d4803300040058139026a003c0118007003100de861910322c500660088a69144a29ac26e90c30f9a1f0c901833f0682376c5364017802e0046029801100fe0002005c0190015001e003800a806300ec005402b8072002a014c2cb05fd00861658d32803f0b2c93f4013a1e2004a008c071003e0044127401f803e00a40478030803f007c0118011001608c4010808f09f2138c0f585c1077e3762010c00500ad007e1e6801f00060014015802100220ba4005803703920004215860316e23e3a01bc02b0022002c00280010856180c5b88fd48057008c11880528043007c0108023000204e40158067144d007e02683cd013600c401e8037003e05a42d285e709f6095c2168606807b0f3404d80310b7a00f201bc09b006216f41e684f9007900c60218028804b44fc009400d807e0004030800d007e00040048023026a02fc018800b0056137c012806b00a234c402e4025807e000400480310016009402a8cec804b000401f81350012008c05f80310016009402d862b044a08e401b8f0701562aea02dc00d007e000409a80310016049c02d8d39048d016e0b9831b03c63f22006c001007e04d4018800b004600240128063001a44fc02f81730abe016a006c00d017e01a403588d11e1101ae379816c80d302fc306861f0dae05b47834063807e0004030c0310012180a02fd13f0635017629c909a80b7405c30f9018807f)) (q (ReplayFast.packedGroup 3 0x4c00b4007800204e400140058002008c003800d00ce002c002802117d50036008800701de0014011804b004213ac0048c69008e2faa003c005026a008456e4005802e001482f800d23c612c4011813509be444c009801d0cea36c4014831f05461b8401a8007002a2b546098b4b0f122f8a00ac015112e253c45c40158022133c083849f002a1ab40279191005d0046011804d001e00b400f802500220194007802d003e0064005c00b003602a4188854880070a2c00140278562000a008c011168d00960088ad080431bcc001401f802229a200dc225000500660088bde802f049c001400f8e02000a005c0010006) (q (ReplayFast.packedGroup 1 0x8c0b88a25023e000c00b905f21b229b422584d9025629ac00484970682002c52c90270ea61eec0138a368017001400b800108b6000a003c005000e) (ReplayFast.packedGroup 0 0x3c0168011000e1af40028001026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30165 : (runProg 6 (evenMask 217) (s30165,get4 s30165 0) p30165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R Z7785 u94 94),(R u1 Z3 1)⟩,⟨Z1161,(R Z4879 u72 72),Z1161,Z1161⟩,⟨Z2053,(R Z5577 u87 87),Z2053,Z2053⟩,⟨(R Z2836 u87 87),Z6546,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4096,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1383,Z5034,Z1383,Z1383⟩,⟨(R u107 Z2232 107),Z5790,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2993,(R Z6809 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u107 Z556 107),(R Z4516 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,(R (R Z5313 u84 84) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7152,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z995,(R (R Z4770 u72 72) u87 87),Z995,Z995⟩,⟨Z1863,(R Z5420 u87 87),Z1863,Z1863⟩,⟨Z2666,Z6364,Z2666,Z2666⟩,⟨Z3545,Z7558,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1209,(R Z4901 u72 72),Z1209,Z1209⟩,⟨Z2069,Z5700,Z2069,Z2069⟩,⟨Z2852,(R Z6588 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4224,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1412,(R Z5201 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z5817,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3082,(R Z6830 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z724,(R Z4570 u96 96),Z724,Z724⟩,⟨Z1626,(R (R Z5333 u84 84) u87 87),Z1626,Z1626⟩,⟨(R u49 Z2526 49),Z6140,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,Z7405,Z3326,Z3326⟩⟩,⟨⟨Z1014,(R (R Z4795 u72 72) u84 84),Z1014,Z1014⟩,⟨Z1886,(R Z5471 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2713 113),Z6406,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3602,(R Z7602 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1226,(R Z4948 u84 84),Z1226,Z1226⟩,⟨(R Z2098 u72 72),Z5744,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2882,Z6674,Z2882,Z2882⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4296 u84 84),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1442 90),(R Z5233 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2308 45),Z5850,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3139 109),Z6857,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4632,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,(R Z5369 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R Z6188 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z7453 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1097,(R (R Z4819 u72 72) u87 87),Z1097,Z1097⟩,⟨(R Z1967 u6 6),Z5497,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2760,Z6440,Z2760,Z2760⟩,⟨Z3671,(R Z7658 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z141,(R Z4031 u72 72),Z141,Z141⟩,⟨(R u90 Z1286 90),Z5003,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2202 u110 110),(R Z5768 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),Z6780,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z463,Z4357,Z463,Z463⟩,⟨(R (R Z1516 u77 77) u94 94),Z5282,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5978,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R Z7086 u94 94),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z957,Z4700,Z957,Z957⟩,⟨(R u107 Z1815 107),(R Z5391 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z6302,Z2626,Z2626⟩,⟨Z3493,Z7507,Z3493,Z3493⟩⟩,⟨⟨Z1134,(R (R Z4860 u72 72) u96 96),Z1134,Z1134⟩,⟨(R Z2022 u47 47),(R (R Z5544 u87 87) u96 96),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2782,Z6486,Z2782,Z2782⟩,⟨Z3715,(R Z7736 u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7791 u94 94),(R u1 Z12 1)⟩,⟨Z1165,(R Z4885 u72 72),Z1165,Z1165⟩,⟨Z2057,(R Z5582 u87 87),Z2057,Z2057⟩,⟨Z2840,Z6554,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1391,Z5045,Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z5794,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6813,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z567,Z4528,Z567,Z567⟩,⟨(R u63 Z1588 63),(R Z5318 u84 84),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2513 113),Z6112,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3278 64),Z7167,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z999,(R Z4780 u72 72),Z999,Z999⟩,⟨Z1870,(R Z5428 u87 87),Z1870,Z1870⟩,⟨(R Z2676 u84 84),Z6374,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3553,Z7572,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1213,Z4933,Z1213,Z1213⟩,⟨Z2076,(R Z5709 u96 96),Z2076,Z2076⟩,⟨(R u64 Z2857 64),(R Z6596 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨Z1420,Z5213,Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z5821,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3094,(R Z6839 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4578 u96 96),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u64 Z1632 64),(R (R Z5337 u84 84) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2530 49),Z6150,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3341,(R Z7414 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z1064,(R (R Z4803 u72 72) u96 96),Z1064,Z1064⟩,⟨Z1890,Z5477,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z6416 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4006 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z4957,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2102,(R Z5754 u96 96),Z2102,Z2102⟩,⟨Z2889,Z6692,Z2889,Z2889⟩⟩,⟨⟨Z363,(R Z4330 u96 96),Z363,Z363⟩,⟨(R (R Z1464 u84 84) u96 96),(R Z5258 u96 96),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u109 Z2319 109),Z5858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3153 u127 127),Z6864,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4650,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,(R (R Z5375 u84 84) u96 96),Z1768,Z1768⟩,⟨(R u49 Z2578 49),(R Z6204 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,(R Z7457 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z1104,(R (R Z4824 u72 72) u87 87),Z1104,Z1104⟩,⟨Z1981,Z5503,Z1981,Z1981⟩,⟨Z2768,Z6452,Z2768,Z2768⟩,⟨Z3679,Z7664,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z160,(R Z4036 u72 72),Z160,Z160⟩,⟨(R u90 Z1335 90),(R Z5013 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2212 43),(R Z5772 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,Z6787,Z2975,Z2975⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4384 u87 87) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1534,Z5289,Z1534,Z1534⟩,⟨(R u80 Z2479 80),Z5986,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 (R u63 Z3213 63) 64),Z7110,(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z962,Z4716,Z962,Z962⟩,⟨(R u107 Z1828 107),(R Z5395 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z6316 u94 94),Z2647,Z2647⟩,⟨Z3500,Z7526,Z3500,Z3500⟩⟩,⟨⟨Z1149,(R (R Z4864 u72 72) u96 96),Z1149,Z1149⟩,⟨Z2034,(R (R Z5548 u87 87) u96 96),Z2034,Z2034⟩,⟨Z2786,Z6504,Z2786,Z2786⟩,⟨Z3733,(R Z7770 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,Z7803,(R u65 Z21 65)⟩,⟨Z1172,(R Z4890 u72 72),Z1172,Z1172⟩,⟨Z2061,(R Z5663 u96 96),Z2061,Z2061⟩,⟨Z2844,(R Z6572 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4194,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1395,Z5052,Z1395,Z1395⟩,⟨(R u107 Z2241 107),Z5800,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R Z6820 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z596 80),Z4540,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u63 Z1592 63),(R Z5323 u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2517 113),Z6122,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3282 64),(R (R Z7248 u74 74) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z1003,(R (R (R Z4785 u72 72) u84 84) u87 87),Z1003,Z1003⟩,⟨Z1877,Z5461,Z1877,Z1877⟩,⟨(R Z2680 u84 84),Z6384,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3574,Z7576,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1217,(R (R Z4938 u84 84) u87 87),Z1217,Z1217⟩,⟨Z2081,(R Z5713 u96 96),Z2081,Z2081⟩,⟨Z2867,Z6620,Z2867,Z2867⟩⟩,⟨⟨Z321,Z4246,Z321,Z321⟩,⟨Z1430,Z5218,Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z5828,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3101 u128 128),(R Z6848 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z776 u77 77),Z4592,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u64 Z1640 64),(R Z5358 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2550 113),Z6158,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3388,Z7419,Z3388,Z3388⟩⟩,⟨⟨Z1077,(R Z4808 u72 72),Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z5484,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z6424,Z2734,Z2734⟩,⟨Z3637,Z7647,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u72 72) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z4963,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5758 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,Z6736,Z2893,Z2893⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4338,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1474,(R Z5269 u96 96),Z1474,Z1474⟩,⟨(R u109 Z2325 109),Z5866,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z6870,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4668,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1779,(R (R Z5379 u84 84) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R Z6214 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,Z7474,Z3462,Z3462⟩⟩,⟨⟨Z1113,(R (R Z4849 u72 72) u96 96),Z1113,Z1113⟩,⟨(R Z1990 u110 110),(R (R Z5522 u87 87) u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2773,(R Z6460 u94 94),Z2773,Z2773⟩,⟨Z3684,Z7678,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z165,Z4054,Z165,Z165⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5017 u96 96),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u43 Z2223 43),(R Z5777 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2983,Z6794,Z2983,Z2983⟩⟩,⟨⟨(R u43 Z521 43),(R Z4412 u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5299,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u49 Z2495 49),(R Z5996 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z7137 u94 94),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4740 u72 72),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1843,(R Z5405 u84 84),Z1843,Z1843⟩,⟨Z2651,Z6336,Z2651,Z2651⟩,⟨Z3512,(R Z7533 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1153,(R Z4869 u72 72),Z1153,Z1153⟩,⟨Z2044,(R Z5557 u87 87),Z2044,Z2044⟩,⟨Z2797,Z6518,Z2797,Z2797⟩,⟨Z3758,(R Z7774 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,Z7812,(R u65 Z25 65)⟩,⟨Z1204,(R Z4895 u72 72),Z1204,Z1204⟩,⟨Z2065,(R Z5669 u96 96),Z2065,Z2065⟩,⟨(R u64 Z2848 64),(R Z6580 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4216 u96 96),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1404,(R Z5196 u84 84),Z1404,Z1404⟩,⟨(R u43 Z2245 43),Z5809,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3065 64),Z6824,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4556 u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5329 u84 84) u87 87),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨Z2522,Z6130,Z2522,Z2522⟩,⟨Z3318,(R (R Z7261 u74 74) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1007,(R (R Z4791 u72 72) u84 84),Z1007,Z1007⟩,⟨Z1882,(R Z5467 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6394,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3582,(R Z7598 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1221,(R Z4943 u84 84),Z1221,Z1221⟩,⟨Z2089,Z5721,Z2089,Z2089⟩,⟨Z2873,Z6646,Z2873,Z2873⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4274 u84 84) u96 96),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1434 u26 26),(R Z5224 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2278 107),Z5835,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,(R Z6852 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4608,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5363 u84 84) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6180 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7429,Z3395,Z3395⟩⟩,⟨⟨Z1093,(R (R Z4814 u72 72) u87 87),Z1093,Z1093⟩,⟨Z1955,Z5491,Z1955,Z1955⟩,⟨Z2756,Z6432,Z2756,Z2756⟩,⟨Z3653,(R Z7654 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1279 u26 26),(R Z4992 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2175,(R Z5763 u96 96),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z6745,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1507,(R Z5273 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R Z5964 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3174 64),Z6879,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4684,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,(R Z5385 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z6226 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,Z7502,Z3467,Z3467⟩⟩,⟨⟨(R u70 Z1127 70),(R Z4854 u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2017 u47 47),(R Z5535 u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2777,Z6478,Z2777,Z2777⟩,⟨Z3707,(R Z7701 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4084 u96 96),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z5024,(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u107 Z2227 107),(R Z5783 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2988 90),Z6800,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z547 107),Z4480,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1579 63),Z5305,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7141 u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z991,(R Z4747 u72 72),Z991,Z991⟩,⟨Z1856,(R Z5410 u84 84),Z1856,Z1856⟩,⟨Z2659,Z6356,Z2659,Z2659⟩,⟨Z3524,(R Z7537 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z1157,(R Z4873 u72 72),Z1157,Z1157⟩,⟨Z2049,(R Z5569 u87 87),Z2049,Z2049⟩,⟨Z2816,(R Z6534 u94 94),Z2816,Z2816⟩,⟨Z3763,(R Z7779 u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R Z7787 u94 94),(R u1 Z4 1)⟩,⟨Z1162,(R Z4880 u72 72),Z1162,Z1162⟩,⟨Z2054,(R Z5578 u87 87),Z2054,Z2054⟩,⟨(R (R Z2837 u87 87) u127 127),Z6548,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4100,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1385,Z5039,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z5791,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,Z6810,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),Z4520,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u63 Z1585 63),(R Z5315 u84 84),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2510 113),Z6020,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7160,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z996,(R Z4773 u72 72),Z996,Z996⟩,⟨Z1866,(R (R Z5421 u87 87) u96 96),Z1866,Z1866⟩,⟨Z2668,(R Z6366 u94 94),Z2668,Z2668⟩,⟨Z3546,Z7568,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1210,(R Z4921 u84 84),Z1210,Z1210⟩,⟨Z2072,Z5702,Z2072,Z2072⟩,⟨Z2853,(R Z6590 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4228,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1413,(R Z5203 u84 84),Z1413,Z1413⟩,⟨(R u43 Z2251 43),Z5818,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3087,Z6832,Z3087,Z3087⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4572 u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1627,(R (R Z5334 u84 84) u87 87),Z1627,Z1627⟩,⟨(R u49 Z2527 49),Z6142,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,Z7406,Z3328,Z3328⟩⟩,⟨⟨Z1042,(R (R Z4796 u72 72) u84 84),Z1042,Z1042⟩,⟨Z1887,Z5474,Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6410,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3613,(R Z7603 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z3992 u72 72),Z88,Z88⟩,⟨Z1227,(R Z4949 u84 84),Z1227,Z1227⟩,⟨(R Z2099 u72 72),Z5745,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2885,Z6676,Z2885,Z2885⟩⟩,⟨⟨(R Z352 u87 87),(R Z4298 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1443 90),Z5247,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2310 45),Z5854,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3141 109),Z6858,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4636,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R Z5371 u84 84),Z1754,Z1754⟩,⟨Z2575,(R Z6190 u74 74),Z2575,Z2575⟩,⟨Z3418,(R Z7454 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1099,(R (R Z4821 u72 72) u87 87),Z1099,Z1099⟩,⟨(R Z1968 u6 6),Z5499,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2762,Z6442,Z2762,Z2762⟩,⟨Z3672,Z7660,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,(R Z4032 u72 72),Z156,Z156⟩,⟨(R u90 Z1287 90),Z5008,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5769 u96 96),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2971 u26 26),Z6781,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z474,Z4359,Z474,Z474⟩,⟨(R (R Z1517 u77 77) u94 94),Z5283,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5980,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7098 u94 94),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z958,Z4702,Z958,Z958⟩,⟨(R u107 Z1818 107),(R Z5392 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z6304,Z2628,Z2628⟩,⟨Z3495,(R Z7513 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4861 u72 72) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,(R (R Z5545 u87 87) u96 96),Z2025,Z2025⟩,⟨Z2783,Z6488,Z2783,Z2783⟩,⟨Z3716,(R Z7737 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7792 u94 94),(R u1 Z18 1)⟩,⟨Z1166,(R Z4886 u72 72),Z1166,Z1166⟩,⟨Z2058,(R Z5584 u87 87),Z2058,Z2058⟩,⟨Z2841,Z6556,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u107 Z2237 107),Z5797,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),Z6814,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z579,Z4532,Z579,Z579⟩,⟨Z1589,(R Z5319 u84 84),Z1589,Z1589⟩,⟨(R u113 Z2514 113),Z6116,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3279 64),(R (R Z7193 u74 74) u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1000,(R Z4781 u72 72),Z1000,Z1000⟩,⟨Z1873,(R Z5429 u87 87),Z1873,Z1873⟩,⟨(R Z2677 u84 84),Z6376,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3555,Z7573,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1214,Z4934,Z1214,Z1214⟩,⟨Z2077,(R Z5710 u96 96),Z2077,Z2077⟩,⟨(R u64 Z2858 64),Z6604,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z309,Z4238,Z309,Z309⟩,⟨Z1421,Z5214,Z1421,Z1421⟩,⟨(R u107 Z2271 107),Z5823,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3098,Z6841,Z3098,Z3098⟩⟩,⟨⟨(R Z750 u47 47),(R Z4580 u96 96),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u64 Z1634 64),(R (R Z5338 u84 84) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2531 49),Z6152,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩,⟨⟨Z1065,(R Z4804 u72 72),Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z5478,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z6418,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3632,Z7628,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4008 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z4959,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5755 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u128 128),Z6694,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z372,(R Z4332 u96 96),Z372,Z372⟩,⟨Z1466,Z5259,Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z5860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z6865,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4652,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R (R Z5376 u84 84) u96 96),Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R Z6208 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,(R Z7458 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z1106,(R (R Z4839 u72 72) u96 96),Z1106,Z1106⟩,⟨(R u70 Z1982 70),Z5504,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,Z6454,Z2769,Z2769⟩,⟨Z3680,Z7665,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z161,(R Z4038 u72 72),Z161,Z161⟩,⟨(R u90 Z1337 90),(R Z5014 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),(R Z5774 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2976 90),Z6788,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4402 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5290,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2482 u110 110) u128 128),Z5990,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7111,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z982,Z4724,Z982,Z982⟩,⟨Z1833,(R Z5398 u84 84),Z1833,Z1833⟩,⟨Z2648,Z6320,Z2648,Z2648⟩,⟨Z3501,Z7529,Z3501,Z3501⟩⟩,⟨⟨Z1150,(R (R Z4865 u72 72) u96 96),Z1150,Z1150⟩,⟨Z2038,(R (R Z5549 u87 87) u96 96),Z2038,Z2038⟩,⟨Z2787,Z6506,Z2787,Z2787⟩,⟨Z3735,(R Z7771 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,Z7805,(R u65 Z22 65)⟩,⟨Z1173,(R Z4891 u72 72),Z1173,Z1173⟩,⟨Z2062,(R Z5666 u96 96),Z2062,Z2062⟩,⟨(R u64 Z2845 64),(R Z6574 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,Z5054,Z1397,Z1397⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z6821,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z599,Z4544,Z599,Z599⟩,⟨Z1610,(R Z5324 u84 84),Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6124,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3283 64),(R (R Z7257 u74 74) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1004,(R (R Z4787 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1879,(R Z5464 u96 96),Z1879,Z1879⟩,⟨Z2681,Z6386,Z2681,Z2681⟩,⟨Z3575,(R Z7588 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1218,(R Z4940 u84 84),Z1218,Z1218⟩,⟨Z2083,(R Z5714 u96 96),Z2083,Z2083⟩,⟨Z2869,Z6624,Z2869,Z2869⟩⟩,⟨⟨Z323,Z4248,Z323,Z323⟩,⟨Z1431,Z5219,Z1431,Z1431⟩,⟨(R u107 Z2275 107),Z5829,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3102,(R Z6849 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4594,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u64 Z1643 64),(R Z5359 u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2551 113),Z6160,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R Z7425 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4809 u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1931 109),Z5485,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,Z6426,Z2748,Z2748⟩,⟨Z3639,Z7648,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4016 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1275 u26 26),Z4964,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5759 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R Z6739 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4340,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1475,(R Z5270 u96 96),Z1475,Z1475⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5869,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u64 Z3171 64),Z6871,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z906,Z4676,Z906,Z906⟩,⟨Z1780,(R (R Z5380 u84 84) u96 96),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z6216 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,Z7480,Z3463,Z3463⟩⟩,⟨⟨Z1122,(R Z4850 u72 72),Z1122,Z1122⟩,⟨Z1996,(R Z5525 u87 87),Z1996,Z1996⟩,⟨Z2774,Z6464,Z2774,Z2774⟩,⟨Z3688,Z7679,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z166,Z4056,Z166,Z166⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5018 u96 96),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2224 43),(R Z5779 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2984,Z6796,Z2984,Z2984⟩⟩,⟨⟨(R u43 Z522 43),(R Z4414 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1572,Z5300,Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z6000,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R Z7138 u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4741 u72 72) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1849,(R Z5406 u84 84),Z1849,Z1849⟩,⟨Z2652,Z6340,Z2652,Z2652⟩,⟨Z3517,(R Z7534 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1154,(R Z4870 u72 72),Z1154,Z1154⟩,⟨Z2046,(R Z5562 u87 87),Z2046,Z2046⟩,⟨(R u63 Z2805 63),Z6524,(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z3759,(R Z7776 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7819,(R u65 Z26 65)⟩,⟨Z1205,(R Z4896 u72 72),Z1205,Z1205⟩,⟨Z2066,(R Z5670 u96 96),Z2066,Z2066⟩,⟨(R u64 Z2849 64),(R Z6582 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4218,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1409,(R Z5197 u84 84),Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z5811,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,Z6825,Z3067,Z3067⟩⟩,⟨⟨Z611,(R Z4560 u96 96),Z611,Z611⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z5330 u84 84) u87 87) u96 96),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2523 49),Z6132,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7399,Z3321,Z3321⟩⟩,⟨⟨Z1008,(R (R Z4792 u72 72) u84 84),Z1008,Z1008⟩,⟨Z1883,(R Z5468 u96 96),Z1883,Z1883⟩,⟨(R u49 Z2700 49),Z6396,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3585,(R Z7599 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,(R Z4944 u84 84),Z1222,Z1222⟩,⟨Z2092,Z5728,Z2092,Z2092⟩,⟨Z2876,Z6660,Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4276 u84 84) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1435 u26 26),(R (R Z5225 u87 87) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2299 45),Z5843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3115 45),(R Z6853 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u96 96),Z4612,(R (R u80 (R Z828 u72 72) 80) u96 96),(R (R u80 (R Z828 u72 72) 80) u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6182 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,Z7430,Z3399,Z3399⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4815 u72 72) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,Z5492,Z1964,Z1964⟩,⟨Z2757,Z6434,Z2757,Z2757⟩,⟨Z3654,(R Z7655 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4024 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1281 90),Z4998,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2176,(R Z5764 u96 96),Z2176,Z2176⟩,⟨Z2942,(R (R Z6755 u74 74) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z411 1),Z4352,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1510,(R Z5274 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2335 45),Z5972,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,(R (R Z7044 u74 74) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u90 Z927 90),Z4694,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1789 43),(R Z5386 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z6296,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z7503 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1128,(R Z4855 u72 72),Z1128,Z1128⟩,⟨(R Z2018 u47 47),(R Z5537 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2778,Z6480,Z2778,Z2778⟩,⟨Z3708,(R Z7733 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4090,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1360,Z5026,Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z5784 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2990 90),Z6801,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 Z548 107),Z4484,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1581 63),Z5307,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7142 u94 94),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z992,(R Z4748 u72 72),Z992,Z992⟩,⟨Z1858,(R Z5412 u84 84),Z1858,Z1858⟩,⟨Z2660,Z6358,Z2660,Z2660⟩,⟨Z3525,Z7540,Z3525,Z3525⟩⟩,⟨⟨Z1158,(R Z4874 u72 72),Z1158,Z1158⟩,⟨Z2050,(R Z5570 u87 87),Z2050,Z2050⟩,⟨Z2819,(R Z6536 u94 94),Z2819,Z2819⟩,⟨Z3764,(R Z7782 u94 94),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R Z7788 u94 94),(R u1 Z8 1)⟩,⟨Z1163,(R Z4881 u72 72),Z1163,Z1163⟩,⟨Z2055,(R Z5579 u87 87),Z2055,Z2055⟩,⟨(R (R Z2838 u87 87) u127 127),Z6550,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨Z1387,Z5040,Z1387,Z1387⟩,⟨(R u107 Z2234 107),Z5792,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6811,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4524,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,(R Z5316 u84 84),Z1586,Z1586⟩,⟨(R u113 Z2511 113),Z6022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3276 64),Z7163,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z997,(R (R Z4774 u72 72) u96 96),Z997,Z997⟩,⟨Z1867,(R Z5426 u87 87),Z1867,Z1867⟩,⟨Z2671,(R Z6368 u94 94),Z2671,Z2671⟩,⟨Z3547,(R Z7569 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1211,(R Z4927 u96 96),Z1211,Z1211⟩,⟨Z2074,Z5703,Z2074,Z2074⟩,⟨(R u64 Z2855 64),(R Z6592 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z300,Z4230,Z300,Z300⟩,⟨Z1418,(R Z5206 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2252 43),Z5819,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3092,Z6833,Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4574 u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u64 Z1629 64),(R (R Z5335 u84 84) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2528 49),Z6144,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3331,Z7408,Z3331,Z3331⟩⟩,⟨⟨Z1056,(R (R Z4797 u72 72) u84 84),Z1056,Z1056⟩,⟨Z1888,Z5475,Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z6412,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3614,Z7608,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3996 u72 72) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R Z4950 u84 84),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R Z2100 u72 72),Z5747,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2887 u128 128),Z6680,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z359,(R Z4314 u87 87),Z359,Z359⟩,⟨Z1449,(R Z5248 u96 96),Z1449,Z1449⟩,⟨(R u45 Z2311 45),Z5855,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),Z6860,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4640,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z5373 u84 84) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6194 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3432,(R Z7455 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z1100,(R (R Z4822 u72 72) u87 87),Z1100,Z1100⟩,⟨(R Z1969 u6 6),Z5500,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,Z6444,Z2763,Z2763⟩,⟨Z3674,Z7661,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z158,(R Z4034 u72 72),Z158,Z158⟩,⟨Z1293,Z5009,Z1293,Z1293⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5770 u96 96),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R Z2972 u26 26),Z6783,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4380 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1521,Z5286,Z1521,Z1521⟩,⟨Z2435,Z5982,Z2435,Z2435⟩,⟨(R (R Z3209 u94 94) u110 110),Z7108,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z959,Z4704,Z959,Z959⟩,⟨(R u107 Z1819 107),(R Z5393 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2642,Z6312,Z2642,Z2642⟩,⟨Z3496,(R Z7522 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u70 Z1140 70),(R (R Z4862 u72 72) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2026,(R (R Z5546 u87 87) u96 96),Z2026,Z2026⟩,⟨Z2784,Z6494,Z2784,Z2784⟩,⟨Z3719,(R Z7738 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7797,(R u65 Z19 65)⟩,⟨Z1167,(R Z4887 u72 72),Z1167,Z1167⟩,⟨Z2059,(R Z5653 u96 96),Z2059,Z2059⟩,⟨(R u64 Z2842 64),Z6560,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4112,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z5798,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),Z6815,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4536,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1590 63),(R Z5320 u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3280 64),(R (R Z7206 u74 74) u94 94),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1001,(R Z4782 u72 72),Z1001,Z1001⟩,⟨Z1875,(R Z5444 u96 96),Z1875,Z1875⟩,⟨(R Z2678 u84 84),Z6380,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3557,Z7574,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1215,Z4935,Z1215,Z1215⟩,⟨Z2078,(R Z5711 u96 96),Z2078,Z2078⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨Z310,Z4240,Z310,Z310⟩,⟨Z1422,Z5215,Z1422,Z1422⟩,⟨(R u107 Z2272 107),Z5824,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3099 u128 128),Z6842,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4582 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1636,(R Z5352 u84 84),Z1636,Z1636⟩,⟨(R u49 Z2532 49),Z6154,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7417,Z3357,Z3357⟩⟩,⟨⟨Z1067,(R Z4805 u72 72),Z1067,Z1067⟩,⟨(R u109 Z1918 109),Z5479,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z6420,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3633,(R Z7634 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4010 u72 72) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),Z4961,(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5756 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2891 u128 128),Z6696,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4334,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1468,Z5264,Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z5863,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3160 64),Z6866,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1774,(R (R Z5377 u84 84) u96 96),Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z6210 u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R Z7459 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1108,(R Z4843 u72 72),Z1108,Z1108⟩,⟨(R u70 Z1985 70),Z5506,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2771,Z6456,Z2771,Z2771⟩,⟨Z3682,Z7667,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z162,(R Z4040 u72 72),Z162,Z162⟩,⟨(R u90 Z1342 90),(R Z5015 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2216 43),(R Z5775 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2978,Z6789,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4404 u87 87),Z512,Z512⟩,⟨(R Z1541 u26 26),Z5295,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7119 u94 94),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4736 u72 72),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1837,(R Z5401 u84 84),Z1837,Z1837⟩,⟨Z2649,Z6332,Z2649,Z2649⟩,⟨Z3505,(R Z7531 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1151,(R (R Z4866 u72 72) u96 96),Z1151,Z1151⟩,⟨Z2041,(R Z5555 u87 87),Z2041,Z2041⟩,⟨(R u63 Z2795 63),Z6510,(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3738,(R Z7772 u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,Z7808,(R u65 Z23 65)⟩,⟨Z1201,(R Z4892 u72 72),Z1201,Z1201⟩,⟨Z2063,(R Z5667 u96 96),Z2063,Z2063⟩,⟨Z2846,(R Z6576 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z233 65),Z4212,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R Z5193 u84 84),Z1400,Z1400⟩,⟨(R u43 Z2243 43),Z5807,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,Z6822,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z608 80),Z4548,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5325 u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2520 113),Z6126,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3284 64),(R (R Z7258 u74 74) u94 94),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1005,(R (R Z4788 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1880,(R Z5465 u96 96),Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z6388,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3577,Z7593,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,(R Z4941 u84 84),Z1219,Z1219⟩,⟨Z2086,(R Z5715 u96 96),Z2086,Z2086⟩,⟨Z2870,Z6632,Z2870,Z2870⟩⟩,⟨⟨Z341,(R Z4254 u84 84),Z341,Z341⟩,⟨Z1432,Z5220,Z1432,Z1432⟩,⟨(R u107 Z2276 107),Z5830,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3103 u128 128),(R Z6850 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4600,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1646 u16 16),(R Z5360 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2552 113),Z6162,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,Z7426,Z3393,Z3393⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4810 u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,Z5486,Z1939,Z1939⟩,⟨Z2750,Z6428,Z2750,Z2750⟩,⟨Z3641,(R Z7652 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4018 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1276 u26 26),(R (R Z4969 u87 87) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2155,(R Z5761 u96 96),Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z6740,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4342,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1503,(R Z5271 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z5960,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3172 64),Z6872,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4678,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1781,(R Z5382 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z6218 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,Z7489,Z3464,Z3464⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4851 u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2006,(R Z5530 u87 87),Z2006,Z2006⟩,⟨Z2775,Z6466,Z2775,Z2775⟩,⟨Z3691,Z7682,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z167,Z4076,Z167,Z167⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5019 u96 96),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5780 u96 96),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2985 90),(R Z6797 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4416 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,Z5301,Z1575,Z1575⟩,⟨(R u49 Z2499 49),Z6002,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R Z7139 u94 94),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4745 u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,(R Z5408 u84 84),Z1850,Z1850⟩,⟨Z2653,Z6350,Z2653,Z2653⟩,⟨Z3519,(R Z7535 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1155,(R Z4871 u72 72),Z1155,Z1155⟩,⟨Z2047,(R Z5563 u87 87),Z2047,Z2047⟩,⟨(R u63 Z2807 63),Z6526,(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3760,(R Z7777 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7843,(R u65 Z27 65)⟩,⟨Z1206,(R Z4898 u72 72),Z1206,Z1206⟩,⟨Z2067,Z5694,Z2067,Z2067⟩,⟨Z2850,(R Z6584 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4220,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1410,(R (R Z5198 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z5812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3070 64),Z6826,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4564 u96 96),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z5331 u84 84) u87 87),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2524 49),(R Z6134 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7401,Z3322,Z3322⟩⟩,⟨⟨Z1009,(R (R Z4793 u72 72) u84 84),Z1009,Z1009⟩,⟨Z1884,(R Z5469 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z6402,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3598,(R Z7600 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3982 u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1223,(R Z4946 u84 84),Z1223,Z1223⟩,⟨Z2096,Z5739,Z2096,Z2096⟩,⟨Z2878,Z6664,Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4280 u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1437 u26 26),(R Z5230 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2301 45),Z5844,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z6854 u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5366 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6184 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R Z7444 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1095,(R (R (R Z4816 u72 72) u87 87) u96 96),Z1095,Z1095⟩,⟨(R Z1965 u6 6),Z5494,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2758,Z6436,Z2758,Z2758⟩,⟨Z3656,(R Z7656 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1283 90),Z4999,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2177,(R Z5765 u96 96),Z2177,Z2177⟩,⟨Z2946,(R Z6758 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4354,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5275 u96 96),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3189,(R Z7073 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R Z932 u84 84),Z4696,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1792 43),(R Z5387 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2616 113),Z6298,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,Z7504,Z3489,Z3489⟩⟩,⟨⟨(R u70 Z1131 70),(R Z4856 u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2020 u47 47),(R (R Z5542 u87 87) u96 96),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2780,Z6482,Z2780,Z2780⟩,⟨Z3710,(R Z7734 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4092,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1362,Z5027,Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R Z5786 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2991 90),Z6803,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4498,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 Z1582 63),Z5308,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7143 u94 94),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z993,(R Z4749 u72 72),Z993,Z993⟩,⟨Z1859,(R Z5413 u84 84),Z1859,Z1859⟩,⟨Z2662,Z6360,Z2662,Z2662⟩,⟨Z3540,Z7542,Z3540,Z3540⟩⟩,⟨⟨Z1159,(R Z4876 u72 72),Z1159,Z1159⟩,⟨Z2051,(R Z5574 u87 87),Z2051,Z2051⟩,⟨(R Z2834 u127 127),Z6540,(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3767,(R Z7783 u94 94),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7789 u94 94),(R u1 Z9 1)⟩,⟨Z1164,(R Z4884 u72 72),Z1164,Z1164⟩,⟨Z2056,(R Z5581 u87 87),Z2056,Z2056⟩,⟨(R (R Z2839 u87 87) u127 127),Z6552,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4106,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,Z5044,Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z5793,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3009 43),Z6812,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z565,Z4526,Z565,Z565⟩,⟨(R u63 Z1587 63),(R (R Z5317 u84 84) u96 96),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2512 113),(R Z6102 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3277 64),Z7164,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z998,(R Z4778 u72 72),Z998,Z998⟩,⟨Z1869,(R Z5427 u87 87),Z1869,Z1869⟩,⟨Z2675,Z6372,Z2675,Z2675⟩,⟨Z3551,Z7570,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,Z4928,Z1212,Z1212⟩,⟨Z2075,(R Z5708 u96 96),Z2075,Z2075⟩,⟨Z2856,(R Z6594 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z302,Z4232,Z302,Z302⟩,⟨Z1419,(R Z5212 u96 96),Z1419,Z1419⟩,⟨(R u107 Z2269 107),Z5820,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3093,Z6834,Z3093,Z3093⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4576 u96 96),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1630,(R (R Z5336 u84 84) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2529 49),Z6148,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,Z7411,Z3339,Z3339⟩⟩,⟨⟨Z1063,(R (R Z4799 u72 72) u87 87),Z1063,Z1063⟩,⟨Z1889,Z5476,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z6414 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,Z7612,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z4956 u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R Z2101 u72 72),(R Z5753 u96 96),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2888 u128 128),Z6682,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z360,(R Z4316 u87 87),Z360,Z360⟩,⟨(R u90 Z1455 90),Z5254,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5857,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u109 Z3151 109),Z6863,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4644,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5374 u84 84) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R (R Z6198 u74 74) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3433,(R Z7456 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1102,(R (R Z4823 u72 72) u87 87),Z1102,Z1102⟩,⟨(R u70 Z1979 70),Z5501,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2764,Z6450,Z2764,Z2764⟩,⟨Z3675,Z7663,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R Z4035 u72 72),Z159,Z159⟩,⟨Z1306,(R Z5012 u96 96),Z1306,Z1306⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5771 u96 96),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2973,(R Z6784 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4382 u87 87) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,Z5288,Z1523,Z1523⟩,⟨(R (R Z2457 u16 16) u47 47),Z5984,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R Z7109 u94 94),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z960,Z4712,Z960,Z960⟩,⟨(R u107 Z1827 107),(R Z5394 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z6314 u94 94),Z2645,Z2645⟩,⟨Z3498,Z7523,Z3498,Z3498⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4863 u72 72) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,(R (R Z5547 u87 87) u96 96),Z2032,Z2032⟩,⟨Z2785,(R Z6498 u94 94),Z2785,Z2785⟩,⟨Z3724,(R Z7769 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7798,(R u65 Z20 65)⟩,⟨Z1168,(R Z4889 u72 72),Z1168,Z1168⟩,⟨Z2060,Z5659,Z2060,Z2060⟩,⟨Z2843,Z6562,Z2843,Z2843⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4116,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1394,Z5051,Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z5799,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),Z6819,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4538,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 Z1591 63),(R Z5322 u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3281 64),(R (R Z7229 u74 74) u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1002,(R (R Z4784 u72 72) u84 84),Z1002,Z1002⟩,⟨Z1876,Z5460,Z1876,Z1876⟩,⟨(R Z2679 u84 84),Z6382,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3572,Z7575,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1216,(R Z4937 u84 84),Z1216,Z1216⟩,⟨Z2080,(R Z5712 u96 96),Z2080,Z2080⟩,⟨(R u64 Z2860 64),Z6616,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z320,Z4244,Z320,Z320⟩,⟨Z1423,Z5216,Z1423,Z1423⟩,⟨(R u107 Z2273 107),Z5825,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3100 u128 128),Z6843,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4584 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u64 Z1638 64),(R (R Z5353 u84 84) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2549 113),Z6156,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨Z1076,(R Z4806 u72 72),Z1076,Z1076⟩,⟨(R u109 Z1924 109),Z5483,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z6422,Z2731,Z2731⟩,⟨Z3635,(R Z7643 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4011 u72 72) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z4962,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5757 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u128 128),Z6735,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4336,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1471,(R Z5268 u96 96),Z1471,Z1471⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3162 64),Z6869,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z904 u26 26),Z4664,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1778,(R (R Z5378 u84 84) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2602 113),(R Z6212 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,Z7464,Z3460,Z3460⟩⟩,⟨⟨Z1110,(R Z4845 u72 72),Z1110,Z1110⟩,⟨(R u70 Z1988 70),(R Z5521 u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2772,(R Z6458 u94 94),Z2772,Z2772⟩,⟨Z3683,Z7673,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z164,(R Z4044 u72 72),Z164,Z164⟩,⟨(R u90 Z1348 90),(R Z5016 u96 96),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2222 43),(R Z5776 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2979 90),Z6790,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4408 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5296,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2491 49),(R Z5994 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7128 u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4737 u72 72) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1838,(R Z5404 u84 84),Z1838,Z1838⟩,⟨Z2650,Z6334,Z2650,Z2650⟩,⟨Z3506,(R Z7532 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1152,(R Z4868 u72 72),Z1152,Z1152⟩,⟨Z2043,(R Z5556 u87 87),Z2043,Z2043⟩,⟨(R u63 Z2796 63),Z6514,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3756,(R Z7773 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7809,(R u65 Z24 65)⟩,⟨Z1203,(R Z4894 u72 72),Z1203,Z1203⟩,⟨Z2064,(R Z5668 u96 96),Z2064,Z2064⟩,⟨Z2847,(R Z6578 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z239 65),(R Z4214 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,(R (R Z5194 u84 84) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z5808,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3063 64),Z6823,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4554 u96 96),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R Z5328 u84 84) u87 87),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2521 113),Z6128,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R Z7259 u74 74) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1006,(R (R (R Z4789 u72 72) u84 84) u96 96),Z1006,Z1006⟩,⟨Z1881,(R Z5466 u96 96),Z1881,Z1881⟩,⟨(R u49 Z2688 49),Z6392,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3578,(R Z7597 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3885,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1220,(R (R Z4942 u84 84) u96 96),Z1220,Z1220⟩,⟨Z2087,Z5720,Z2087,Z2087⟩,⟨Z2872,Z6638,Z2872,Z2872⟩⟩,⟨⟨Z344,(R Z4256 u84 84),Z344,Z344⟩,⟨Z1433,(R Z5223 u87 87),Z1433,Z1433⟩,⟨(R u107 Z2277 107),Z5832,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3104 u128 128),(R Z6851 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 Z810 80),Z4604,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6178 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7428,Z3394,Z3394⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4811 u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,Z5490,Z1943,Z1943⟩,⟨Z2754,Z6430,Z2754,Z2754⟩,⟨Z3652,(R Z7653 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1278 u26 26),(R Z4970 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2174,(R Z5762 u96 96),Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4344,Z406,Z406⟩,⟨Z1505,(R Z5272 u96 96),Z1505,Z1505⟩,⟨(R u45 Z2331 45),(R Z5962 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3173 64),Z6875,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4680,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1782,(R Z5384 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2612 113),(R Z6220 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z7492 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1125,(R Z4853 u72 72),Z1125,Z1125⟩,⟨Z2012,(R (R Z5532 u87 87) u96 96),Z2012,Z2012⟩,⟨Z2776,Z6476,Z2776,Z2776⟩,⟨Z3694,Z7683,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z176,Z4080,Z176,Z176⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z5023,(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u107 Z2226 107),(R Z5781 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2987 90),Z6799,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4476 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u63 Z1576 63),Z5303,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2502 49),Z6005,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z7140 u94 94),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z990,(R Z4746 u72 72),Z990,Z990⟩,⟨Z1853,(R Z5409 u84 84),Z1853,Z1853⟩,⟨Z2654,Z6352,Z2654,Z2654⟩,⟨Z3521,(R Z7536 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1156,(R Z4872 u72 72),Z1156,Z1156⟩,⟨Z2048,(R Z5568 u87 87),Z2048,Z2048⟩,⟨Z2810,(R Z6533 u94 94),Z2810,Z2810⟩,⟨Z3761,(R Z7778 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1207,(R Z4899 u72 72),Z1207,Z1207⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨(R u64 Z2851 64),(R Z6586 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4222,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1411,(R Z5199 u84 84),Z1411,Z1411⟩,⟨(R u43 Z2249 43),Z5814,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3080,Z6827,Z3080,Z3080⟩⟩,⟨⟨(R u45 Z634 45),(R Z4568 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5332 u84 84) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R Z6136 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R Z7402 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1010,(R (R Z4794 u72 72) u84 84),Z1010,Z1010⟩,⟨Z1885,(R Z5470 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6404,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3601,(R Z7601 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3984 u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1224,(R Z4947 u84 84),Z1224,Z1224⟩,⟨(R Z2097 u72 72),Z5743,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2879,Z6666,Z2879,Z2879⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4288 u84 84),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1439 u26 26),(R Z5232 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2306 45),Z5847,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3137 109),Z6856,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4622,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5368 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z6186 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,Z7448,Z3415,Z3415⟩⟩,⟨⟨Z1096,(R (R Z4817 u72 72) u87 87),Z1096,Z1096⟩,⟨(R Z1966 u6 6),Z5496,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2759,Z6438,Z2759,Z2759⟩,⟨Z3660,(R Z7657 u94 94),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z139,(R Z4028 u72 72),Z139,Z139⟩,⟨(R u90 Z1284 90),(R Z5002 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2178,(R Z5766 u96 96),Z2178,Z2178⟩,⟨Z2958,Z6779,Z2958,Z2958⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4356,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5281,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5976,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7085,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z941,Z4698,Z941,Z941⟩,⟨(R u43 Z1793 43),(R Z5388 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2617 113),Z6300,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z4859 u72 72) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2021 u47 47),(R (R Z5543 u87 87) u96 96),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2781,Z6484,Z2781,Z2781⟩,⟨Z3712,(R Z7735 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4094,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1365,Z5033,Z1365,Z1365⟩,⟨(R u107 Z2230 107),Z5789,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2992 90),Z6806,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4500,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1583,Z5310,Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7149,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z994,(R (R Z4768 u72 72) u84 84),Z994,Z994⟩,⟨Z1862,(R Z5415 u84 84),Z1862,Z1862⟩,⟨Z2665,Z6362,Z2665,Z2665⟩,⟨Z3543,Z7552,Z3543,Z3543⟩⟩,⟨⟨Z1160,(R Z4878 u72 72),Z1160,Z1160⟩,⟨Z2052,(R Z5575 u87 87),Z2052,Z2052⟩,⟨(R (R Z2835 u87 87) u127 127),Z6542,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,⟨Z3793,(R Z7784 u94 94),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30165 ok30165)
