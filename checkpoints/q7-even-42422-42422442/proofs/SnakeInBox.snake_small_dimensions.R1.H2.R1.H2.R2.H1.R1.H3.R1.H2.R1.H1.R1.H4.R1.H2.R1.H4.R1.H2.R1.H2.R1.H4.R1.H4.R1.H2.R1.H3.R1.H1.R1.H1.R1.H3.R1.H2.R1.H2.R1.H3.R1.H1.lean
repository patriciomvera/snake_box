import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s33854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 846774597621006374) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1116998270368808976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559201) (lf 116560312827956) (lf 12953559201) (lf 12953559201)) (node (lf 1585320401457348696) (lf 16376291444) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004101) (lf 3375445) (lf 8560145031993947045938) (lf 13490004101)) (node (lf 128654404575394) (lf 112163071557660) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560262142083443753096) (lf 14228652116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 6494019602851450667020) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 44531361898509) (lf 1008913528579162128) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288703017) (lf 9297978755151535980574) (lf 3288703017) (lf 3288703017)) (node (lf 44535388905489) (lf 1004393985495842824) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 91269397528596) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 954876383787122766) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 113260972589096) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 14161313828) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 134153036365940) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335443) (lf 3195173) (lf 6567833617236861780010) (lf 1335443)) (node (lf 3691323431) (lf 9298275985030361579536) (lf 3691323431) (lf 3691323431)) (node (lf 125908377215173) (lf 1116998272918945846) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1062937482117349384) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3440993) (lf 15839232108) (lf 11476885643)) (node (lf 97318390292645) (lf 13690830876) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 116561655005256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 1044938477039058956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97317584773263) (lf 105564056305694) (lf 97317584773263) (lf 97317584773263)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 122608164110348) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 112434676543674628493180980) (lf 104463537258516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 237595) (lf 711647907975233552) (lf 237595) (lf 237595)) (node (lf 1482921) (lf 8264952087519248678956) (lf 1482921) (lf 1482921)) (node (lf 679963) (lf 1004399485335765034) (lf 679963) (lf 679963)) (node (lf 1711436586065690716) (lf 7674593222366639472676) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 26940786663433) (lf 927833887449874460) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 116560447045686) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1098981672299167752) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3342701) (lf 130857722298476) (lf 112709673787531)) (node (lf 103915460010125) (lf 1144050653250650140) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 138552156323916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 10738581518) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850312) (lf 927848737702264884) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1387172460461703188) (lf 94569274638376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8117540287063797563540) (lf 950349691261059092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618513108) (lf 11007164452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572064459407374) (lf 6715326490739862650896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139101174472877) (lf 9371954890327439704108) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056395) (lf 104466221785150) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 96768029491236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 1071960077219250224) (lf 11208351879)) (node (lf 128104447402121) (lf 918833285130780700) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 13423345736) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 765699906978791436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228259855) (lf 9371720695450234617886) (lf 4228259855) (lf 4228259855)) (node (lf 131405532717255) (lf 9298276022413756923988) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598572) (lf 792721505279934484) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295408787) (lf 123158390112352) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 9150404808059149271080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023641) (lf 1310803) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 801737501433020464) (lf 17114783975) (lf 17114783975))) (node (node (lf 123705863954577) (lf 7822230214356251344912) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 954868686199095348) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 14161526846) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 9002947946860493013028) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 97867675353126) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 112159850332176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 6493884492663606050824) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490266249) (lf 3490133) (lf 114361155321906) (lf 13490266249)) (node (lf 1417261) (lf 1572892) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 15033958496) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 8707628891700623392780) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175837705) (lf 100066497314844) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227708629008) (lf 927847086958428190) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858317001) (lf 950367282642059272) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 6567833605142233874452) (lf 2007157) (lf 2007157))) (node (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 12282405033) (lf 9150539916047970631720) (lf 12282405033) (lf 12282405033)) (node (lf 1777877) (lf 116011094556710) (lf 1777877) (lf 1777877)) (node (lf 1040507) (lf 12751994942) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3326245) (lf 8707655929791062081578) (lf 872488965)) (node (lf 127005875314855) (lf 105563719712796) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559947) (lf 3539297) (lf 127556100358206) (lf 15944059559947)) (node (lf 103915460059301) (lf 13825064988) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 138551887888456) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 104463000387596) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 878300894658461736) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602945179827) (lf 116558836432926) (lf 133602945179827) (lf 133602945179827)) (node (lf 680003) (lf 950340894765252622) (lf 680003) (lf 680003)) (node (lf 136905641320629) (lf 129752305074196) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86871821664394) (lf 819734300642738192) (lf 86871821664394) (lf 86871821664394)) (node (lf 16711688361) (lf 100067101294636) (lf 16711688361) (lf 16711688361)) (node (lf 104576584825608356753915930) (lf 116011094638640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067245757) (lf 6494019616045590200356) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 114360618450986) (lf 13221601413)) (node (lf 57727649128485) (lf 1116985074618007580) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3309941) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 864783498035396638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 123159127523406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 93468018163726) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403094675) (lf 107215270101046) (lf 10403094675) (lf 10403094675)) (node (lf 16443154611) (lf 7527082322370501181480) (lf 16443154611) (lf 16443154611)) (node (lf 729171) (lf 1062965520469164052) (lf 729171) (lf 729171)) (node (lf 9298262528114529304756) (lf 855775199403425830) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014166282383) (lf 6641584550441164013584) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150149804) (lf 9372062976718496792620) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810525) (lf 127557510332520) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 8560090981101837107236) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 104465416306736) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 1135006070465789980) (lf 11342749833) (lf 11342749833)) (node (lf 128107668906181) (lf 954875284074168396) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1044923083876270092) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 2886000655) (lf 7600869293167915466782) (lf 2886000655) (lf 2886000655)) (node (lf 8191291231262545068174) (lf 9298276029010826690656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413527748780) (lf 1062937482922655764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954862087049461892) (lf 1597632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 954868685393788968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1004399484933111844) (lf 1728663) (lf 1728663)) (node (lf 2039929) (lf 1044931881311469616) (lf 2039929) (lf 2039929))) (node (node (lf 15101075617) (lf 9371756716550672252944) (lf 15101075617) (lf 15101075617)) (node (lf 105565935550622) (lf 1135012671294242868) (lf 105565935550622) (lf 105565935550622)) (node (lf 16980353229) (lf 14161576004) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 12617826342) (lf 1597573)) (node (lf 125906229502117) (lf 113259361976336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 78074452492296) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2885787659) (lf 3424599) (lf 134152364916786) (lf 2885787659)) (node (lf 24741897609229) (lf 918844280247222300) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 16644571256) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 7231916387398939181068) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090457605750796) (lf 112163272884252) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 1116998271308333086) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 1071972718918615048) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867109) (lf 846774596413046804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220745) (lf 1135030264486920288) (lf 1220745) (lf 1220745)) (node (lf 1581239) (lf 9150593959243499175976) (lf 1581239) (lf 1581239)) (node (lf 16711885001) (lf 950373881725190182) (lf 16711885001) (lf 16711885001)) (node (lf 16980599019) (lf 1062977066146562152) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 7010564482205951082538) (lf 1409392645)) (node (lf 1035927981128999074) (lf 1008893184392282140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 7674593206973476683784) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3211625) (lf 114362363281476) (lf 42334217805837)) (node (lf 130304812884139) (lf 15033171996) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510062301381) (lf 113263388508236) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 1008898686447255592) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089970077883973778) (lf 9150593953745941037086) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 1004399483456716814) (lf 1728659) (lf 1728659)) (node (lf 139104933028053) (lf 792723705108496420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1279072873654468620) (lf 927820693310242832) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228276267) (lf 109962706092076) (lf 4228276267) (lf 4228276267)) (node (lf 2056413) (lf 14161412144) (lf 2056413) (lf 2056413)) (node (lf 139104664395965) (lf 8707628904894762926116) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 130853293113386) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 918828887084204060) (lf 11342766245) (lf 11342766245)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 3408249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488437388) (lf 92369580261406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 9372062995410194464846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 846774596010393614) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058213) (lf 98967321215016) (lf 12685058213) (lf 12685058213)) (node (lf 679959) (lf 116009483894820) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 792727003643379754) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104918) (lf 92368640737296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 134154580099188) (lf 6510321693) (lf 6510321693)) (node (lf 140204578824383) (lf 1044938478649671716) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 9003074054247129382960) (lf 79791760605864921497911300)) (node (lf 15637815465) (lf 918834384642424860) (lf 15637815465) (lf 15637815465)) (node (lf 119311039013001) (lf 1135019269169315916) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449436175) (lf 9150395795362336374814) (lf 7449436175) (lf 7449436175)) (node (lf 1712209) (lf 139654620758136) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 6272631656766815633428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691175943) (lf 138551351337084) (lf 3691175943) (lf 3691175943)) (node (lf 12282388647) (lf 1135012670488936488) (lf 12282388647) (lf 12282388647)) (node (lf 2023575) (lf 950363985986175012) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 11812470832) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 139650796011678) (lf 109963242962996) (lf 139650796011678) (lf 139650796011678)) (node (lf 1040479) (lf 1099005866588143720) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 846770199574429734) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 9003056034351061729318) (lf 1597575)) (node (lf 8412490009117514285188) (lf 9371900831738748370960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 927847088569040950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 792721504474628104) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3490139) (lf 1062977068025610344) (lf 11476770955)) (node (lf 59926672416805) (lf 1144024264971190300) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1144050657679884408) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 96766418878476) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697059469) (lf 123158389325852) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995944592) (lf 9150485867354883948574) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 950340894631034892) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528306044981) (lf 1062952876085444628) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1777801) (lf 17047249022) (lf 1777801) (lf 1777801)) (node (lf 2039991) (lf 138549740404776) (lf 2039991) (lf 2039991)) (node (lf 1007709) (lf 1098994318696153126) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 16375873652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1044938479052324906) (lf 4630683653)) (node (lf 1384489) (lf 810740295393411100) (lf 1384489) (lf 1384489)) (node (lf 5302181895) (lf 113261912113206) (lf 5302181895) (lf 5302181895)) (node (lf 7315726437) (lf 8560081958509419560968) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136398098442) (lf 3178861) (lf 129756331606096) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 16643981340) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 747685508603494414) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844690577) (lf 819754099167117364) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412517) (lf 138549069316126) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1071972719321268238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 936838893184614436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960965571011592206) (lf 1116971880478375952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1414197357364723738) (lf 116559775957036) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1826971) (lf 1044951123972915250) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 7010555471708161441828) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9002812845468741419056) (lf 2617368583)) (node (lf 97318121824393) (lf 1144008871808172060) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 9372080996614564446262) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 3187075) (lf 2080514063) (lf 2080514063)) (node (lf 7449485355) (lf 6641602572536254922782) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967755) (lf 9371954912317672259668) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 1144021519950659638) (lf 46732801187861) (lf 46732801187861)) (node (lf 16443154597) (lf 864791195287994408) (lf 16443154597) (lf 16443154597)) (node (lf 974871) (lf 122607358967856) (lf 974871) (lf 974871)) (node (lf 16712130791) (lf 1044928582776586282) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829777) (lf 94567664025616) (lf 10805829777) (lf 10805829777)) (node (lf 8523341855) (lf 9371765743541136310324) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1827004) (lf 8389369933) (lf 8389369933)) (node (lf 1148555359906676926) (lf 8707718976887310499876) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9731907719) (lf 3457359) (lf 855787295239290930) (lf 9731907719)) (node (lf 1400875) (lf 1116992771199516700) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 13825998926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 107212047613968) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449600015) (lf 7822239229252087496734) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412361) (lf 950340894362599432) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017630414) (lf 7674584206371291693076) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1499287) (lf 139651064529022) (lf 1499287) (lf 1499287)) (node (lf 12819292311) (lf 112161460944936) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 1044957720103157796) (lf 5973385289) (lf 5973385289)) (node (lf 16712130793) (lf 1098976176351641650) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368227) (lf 927847086018904080) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 9150503893848021368884) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 15839420524) (lf 2089183) (lf 2089183)) (node (lf 3244301) (lf 7674638259462424887334) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 7010564480006927826982) (lf 90117)) (node (lf 88255274414894044227608610) (lf 1135012668878323728) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557105825) (lf 9150539922645040398388) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457348688) (lf 16376389748) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11342585993) (lf 3391829) (lf 9002866889763781591090) (lf 11342585993)) (node (lf 1053936882281627786) (lf 113262583201820) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 1117009268706312276) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 6567806579146423091212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 26939175854089) (lf 13087408144) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 9371765731446508404766) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 1004399483054063624) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 6494019607249497178132) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 1008919579315667022) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 9150512894450206359592) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 14966620196) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 1540256) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3227941) (lf 846773498377797674) (lf 1597587)) (node (lf 3691307015) (lf 9372080975723843518480) (lf 3691307015) (lf 3691307015)) (node (lf 117111478853765) (lf 1135012671428460598) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 10738532360) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3473761) (lf 15973449838) (lf 13624500363)) (node (lf 103915728511147) (lf 1117004865827602460) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344237589254090412032012) (lf 123158724870216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129196200) (lf 1062952875548573708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 114909770817679) (lf 13087522846) (lf 114909770817679) (lf 114909770817679)) (node (lf 3691405331) (lf 9150512888952648220702) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229322158224) (lf 1098994316951322636) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 112434676557187076642734132) (lf 9002947938064399990804) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 253979) (lf 756683904920027152) (lf 253979) (lf 253979)) (node (lf 16711590057) (lf 98967589650476) (lf 16711590057) (lf 16711590057)) (node (lf 1007691) (lf 1071979318270083114) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 104465013653546) (lf 13221568645)) (node (lf 57727649128487) (lf 954855485616750620) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 12617580552) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3285391) (lf 134156257230956) (lf 95117487743109)) (node (lf 130304812884133) (lf 1144052852273938460) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 139651667968076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 846766899428884494) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252833928) (lf 954870335466537012) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461588500) (lf 6715425583125804515368) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834406036) (lf 116011094409236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513076) (lf 765703206855852070) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88521357615247) (lf 864777999537651728) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 136350985551916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1663131) (lf 116011228954686) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 846774597486788644) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 1098981674983522352) (lf 13355835527)) (node (lf 11879653541) (lf 1008905279020367900) (lf 11879653541) (lf 11879653541)) (node (lf 128106595147913) (lf 1135017070146060360) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 792721504743063564) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 3441021) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600049) (lf 6715425577628246376478) (lf 7449600049) (lf 7449600049)) (node (lf 131405532717199) (lf 136354475212896) (lf 131405532717199) (lf 131405532717199)) (node (lf 1067481769849749676) (lf 801728704534691860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147925125) (lf 1572899) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 1826976) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 103365905481776) (lf 17114783927) (lf 17114783927))) (node (node (lf 123708011454623) (lf 98965710602256) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 1008911881727639604) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980386013) (lf 14966833214) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 114360215797796) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 855787294433984550) (lf 1138821)) (node (lf 99517413531813) (lf 9150503874056812068880) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 9371954894725486215220) (lf 614467) (lf 614467)) (node (lf 8302034753247350751392) (lf 76974940848136) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454313395251101828) (lf 3539285) (lf 127555295051826) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 136352327729180) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 1117015865776078944) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 9002776796880513089548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 107214597963804) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 954868684722700318) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573325) (lf 1044951121154342920) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727597867123) (lf 8707655917696434176020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237129) (lf 15033983072) (lf 1237129) (lf 1237129)) (node (lf 1499317) (lf 9298113868637915480104) (lf 1499317) (lf 1499317)) (node (lf 15101272265) (lf 855775194236043302) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 1062957274937262148) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 9002803834970951778346) (lf 1409359877)) (node (lf 127004935774343) (lf 900806791724777500) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 9150485880549023481910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3162467) (lf 129755123646526) (lf 24740957921293)) (node (lf 95119232770189) (lf 1117005965339246620) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 139651399532616) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255283307) (lf 107761535320076) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697043081) (lf 819747502097350696) (lf 114908697043081) (lf 114908697043081)) (node (lf 819754100241744018) (lf 9150539910550412492830) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1745107) (lf 950349690858405902) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 130851816718356) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279038238836817932) (lf 105562780172304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2040001) (lf 9150404810258172526636) (lf 2040001) (lf 2040001)) (node (lf 1827037) (lf 122608164405296) (lf 1827037) (lf 1827037)) (node (lf 139105067180221) (lf 6567806592340562624548) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 127554758180906) (lf 11074183301)) (node (lf 57727112224777) (lf 1134999473395925020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 3342709) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 7527028273677414498334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 136353267253326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 846773496498749454) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 918834390481076278) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 7600869298665473605672) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 1071972719723921428) (lf 729159) (lf 729159)) (node (lf 9298276040562678857908) (lf 1062940782262845478) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 6715371526736136437776) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671898681516) (lf 864791196093300788) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321749) (lf 129756533588076) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8707664933691781955620) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3375437) (lf 8707746005082144538672) (lf 1122313)) (node (lf 15637749925) (lf 1144013269854748700) (lf 15637749925) (lf 15637749925)) (node (lf 119310502109321) (lf 1008918479602712652) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 1062937482385784844) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436199) (lf 7822230222052832739358) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297806) (lf 9372063005305799114848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1098966279941685268) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 136352328081528) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 1008911880922333224) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 950357388916310052) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 1062946279820984368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454609) (lf 864791193677381648) (lf 123708011454609) (lf 123708011454609)) (node (lf 139650863194294) (lf 1144019870549000244) (lf 139650863194294) (lf 139650863194294)) (node (lf 1135030266232471756) (lf 14966882372) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178761) (lf 130852890460196) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 104464745218086) (lf 1138823)) (node (lf 125905692565637) (lf 8265096187314162008080) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 9298276004821570879540) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3490135) (lf 12752224318) (lf 2885804043)) (node (lf 59926403964965) (lf 13422362652) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 16913006716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 7674638245168773726220) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724190736521) (lf 113262784528412) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446778294416) (lf 1135012669817847838) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 1098994316682887176) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 7010564470111323176980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1777813) (lf 1144037463741677664) (lf 1777813) (lf 1777813)) (node (lf 16711688375) (lf 9298167911833444024360) (lf 16711688375) (lf 16711688375)) (node (lf 1777865) (lf 1044926379995062310) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 15570567272) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 8560090984400371990570) (lf 2483134469)) (node (lf 1035920284480454790) (lf 10603446300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 9150503894947532996662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 129755526299716) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1117015860944044060) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773257) (lf 1008913530189774888) (lf 97317584773257) (lf 97317584773257)) (node (lf 1089971177395601554) (lf 9298167906335885885470) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 116011094360078) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 801730904363253796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164980977407000588) (lf 954842291477118992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414164371210584090) (lf 7822338316140471222316) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1810587) (lf 14966718512) (lf 1810587) (lf 1810587)) (node (lf 139104127525053) (lf 93469494558756) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1105927) (lf 3506491) (lf 134151828045866) (lf 1105927)) (node (lf 92919941079177) (lf 927836086473162780) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 78074720927756) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686631) (lf 9150341752166807830558) (lf 3288686631) (lf 3288686631)) (node (lf 100948774286038799349235726) (lf 123159530176596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 97866064740366) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 9150395800859894513704) (lf 12685058197) (lf 12685058197)) (node (lf 778263) (lf 122606553661476) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 801734202898137130) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104910) (lf 9150341744470226436112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 100067638165556) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1540179) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 1062952877159186468) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 129754184122416) (lf 9740205152082650513412)) (node (lf 128104984289417) (lf 927841584031383580) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 1144026468424073292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 6493992581253686394892) (lf 16577847527) (lf 16577847527))) (node (node (lf 927820697673220230) (lf 3506559) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228177935) (lf 9371756724247253647390) (lf 4228177935) (lf 4228177935)) (node (lf 44535523156041) (lf 139654889193596) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017663206) (lf 6493992585651732906004) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237139) (lf 138551351017539) (lf 1237139) (lf 1237139)) (node (lf 12282388631) (lf 1144019869743693864) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002143725928598) (lf 950367284521107492) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988264484952) (lf 103366039699506) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 12953575613) (lf 9150485879449511854132) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 15570985064) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 93469628776486) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 127554489745446) (lf 1204363)) (node (lf 8412526037914533249156) (lf 123154966773776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 954868686333313078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 855771899257929736) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3318163) (lf 1099005865044639848) (lf 13624254603)) (node (lf 59926672416781) (lf 927853678659469340) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1144052856703139964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 846774595876175884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 88520417992841) (lf 1597468) (lf 88520417992841) (lf 88520417992841)) (node (lf 105564995911824) (lf 8265060166213724373022) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085524113) (lf 116009215295500) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528305913909) (lf 1098981673104474132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490509791368) (lf 1135043456478969976) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953493673) (lf 139649252048936) (lf 12953493673) (lf 12953493673)) (node (lf 761883) (lf 11140751398) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 6494001601647080685604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 1062952877561839658) (lf 4630814725)) (node (lf 26940786663461) (lf 819747494782369820) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912794631) (lf 9150512902146787754038) (lf 6912794631) (lf 6912794631)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136196747268) (lf 3195245) (lf 134154378182736) (lf 81000834017453136196747268)) (node (lf 103915728511117) (lf 16912449564) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 765699907113009166) (lf 16040943819) (lf 16040943819))) (node (node (lf 6493974569610265067656) (lf 878301994975412276) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 139648580960286) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1071979316391034894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 1044925284241702948) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 1134986279256293392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11585104751532353863706) (lf 9150539918246993887276) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1728715) (lf 1062965522482430002) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 8560081973902582349860) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 97868346441776) (lf 9597689991)) (node (lf 128104984289447) (lf 819754091852234780) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 918844288031883336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259879) (lf 6715389548831227346974) (lf 4228259879) (lf 4228259879)) (node (lf 131405666967751) (lf 136353669906516) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307497500845) (lf 134149948997646) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182836931262867980292) (lf 113262785462350) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 7600878305864728363048) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 116010423418930) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130743) (lf 1062942981286101034) (lf 16712130743) (lf 16712130743))) (node (node (lf 12953329823) (lf 9371720687753653223440) (lf 12953329823) (lf 12953329823)) (node (lf 4228309023) (lf 900825490670551092) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1071972722542493758) (lf 6241755165) (lf 6241755165)) (node (lf 1148553160883421374) (lf 9002866882067200196644) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11342520455) (lf 3539279) (lf 1071960077353467954) (lf 11342520455)) (node (lf 368683) (lf 1135007169977434140) (lf 368683) (lf 368683)) (node (lf 8560226109437932765320) (lf 1135020368680943694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 11142328850567661961254) (lf 8264961087021922041886) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535523123217) (lf 950349690455752712) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 8560027921910960783380) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546515) (lf 13423370312) (lf 10671546515) (lf 10671546515)) (node (lf 16577454263) (lf 9150503887250951602216) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 1062965521542905892) (lf 8120901717) (lf 8120901717)) (node (lf 16712114409) (lf 11946688562) (lf 16712114409) (lf 16712114409))) (node (node (lf 1400995) (lf 954868683783176208) (lf 1400995) (lf 1400995)) (node (lf 12953575585) (lf 9298077846437966217268) (lf 12953575585) (lf 12953575585)) (node (lf 1826975) (lf 15839518828) (lf 1826975) (lf 1826975)) (node (lf 3293453) (lf 8560081975002093977638) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 8560090982201348735014) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1144019868133081104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953460897) (lf 123157382692916) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457315920) (lf 5239505895649074839560) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490069641) (lf 3424597) (lf 104465550524466) (lf 13490069641)) (node (lf 1053936882281627786) (lf 116561118134300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 1135023667215827028) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 846770197829599244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 1144003925214478352) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288670225) (lf 900825489194156062) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 116011094310920) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 8707628896098669903892) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659209) (lf 1117005970372755534) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 8265096200508301541416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1004396186532397094) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 936853186835775550) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7010555475006696325162) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 756691601501437980) (lf 6912663591) (lf 6912663591)) (node (lf 125908377247941) (lf 1144019870683217974) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 16376103028) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1135019264605519900) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 9298167929425630068808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020815994978472) (lf 1098981672567603212) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114910844559503) (lf 1116999920575774750) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031301390908245950482) (lf 9298086841542593069086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229187940496) (lf 14161117196) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028083) (lf 114359142055956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671579283) (lf 774698303697944592) (lf 10671579283) (lf 10671579283)) (node (lf 2039989) (lf 9150395803058917769260) (lf 2039989) (lf 2039989)) (node (lf 614427) (lf 14161362986) (lf 614427) (lf 614427)) (node (lf 1711436585663037532) (lf 9002758795676143108132) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 8707746001783609655338) (lf 10000375941)) (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9298113876334496874550) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 104462731952136) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 6641584558137745408030) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9298276018015710412876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 12080930868) (lf 1812111379) (lf 1812111379)) (node (lf 12685058227) (lf 864790095776350248) (lf 12685058227) (lf 12685058227)) (node (lf 9002984002601856041108) (lf 950367283447365652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618382004) (lf 792724804620124198) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014166282395) (lf 7822131135164449013776) (lf 105014166282395) (lf 105014166282395)) (node (lf 105565801316524) (lf 138550008840236) (lf 105565801316524) (lf 105565801316524)) (node (lf 2056347) (lf 122608298721342) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 7010564478907416199204) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 12617908272) (lf 11208417415)) (node (lf 97318121808009) (lf 12080021532) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 1144024269400817736) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 103364831576076) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449485327) (lf 864790095105261598) (lf 7449485327) (lf 7449485327)) (node (lf 131405532684431) (lf 138553498501216) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930401964) (lf 103364831641620) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295408773) (lf 1573027) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 9371765736944066543656) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 950350791846445092) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 855780696961564720) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329809) (lf 9150395787665754980368) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117023) (lf 12886376500) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1098994320709419076) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 9003056033251550101540) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1071960076548161574) (lf 1204357)) (node (lf 95119098552453) (lf 9298077826646756917264) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 136351522422836) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 720654014831771656) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1138699) (lf 3359063) (lf 129754318340146) (lf 1138699)) (node (lf 26941055131661) (lf 138551351017500) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 1135030264285593696) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 93467883945996) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44533509398541) (lf 12886237212) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318390276241) (lf 1008911880251244574) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858316945) (lf 1044957718224109576) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159701) (lf 9002803822876323872788) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805747849) (lf 1117015865977405536) (lf 10805747849) (lf 10805747849)) (node (lf 16711606453) (lf 9371900844932887904296) (lf 16711606453) (lf 16711606453)) (node (lf 16711950553) (lf 950363986120392742) (lf 16711950553) (lf 16711950553)) (node (lf 17114833147) (lf 13154648132) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 96768432144426) (lf 2483101701)) (node (lf 127005875298439) (lf 918821190502694940) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 7822338321638029361206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3260771) (lf 130854635290686) (lf 42333143965709)) (node (lf 130303739125925) (lf 14227767324) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 9298276015816687157320) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 114358605185036) (lf 7315742795) (lf 7315742795))) (node (node (lf 97317584773261) (lf 105564391890984) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089971177462849698) (lf 9298113863140357341214) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728707) (lf 950350790370050062) (lf 1728707) (lf 1728707)) (node (lf 139104664576181) (lf 134150351650836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 900799095143366672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2039977) (lf 9371765739143089799212) (lf 2039977) (lf 2039977)) (node (lf 1810643) (lf 1044957720908464176) (lf 1810643) (lf 1810643)) (node (lf 139104664527069) (lf 846770199440212004) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 9003074050948594499626) (lf 13221666949)) (node (lf 57727649128457) (lf 1144006672784883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 9371954895824997842998) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 720654015100207116) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 7822176178857304195102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 138552290541646) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 7674638246268285353998) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 918841538581725238) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 7822230227550390878248) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1071947981517602854) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 864783497095872528) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 129757338894444) (lf 6510321741) (lf 6510321741)) (node (lf 140204578889967) (lf 97867541135396) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 107763951239216) (lf 40134926016521)) (node (lf 128104447385737) (lf 105565330522140) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 13691781196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1098966279404814348) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210703) (lf 8264952079822667284510) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125265038) (lf 9372081019704308629600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 10738630676) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691175955) (lf 136352529645688) (lf 3691175955) (lf 3691175955)) (node (lf 11437512784544503480342) (lf 12886278184) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 116011094540324) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 1071953479075741744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1008911880453079184) (lf 7822239221555506102288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 7527172400960118521908) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 14161674320) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 134151425392676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 107763280150566) (lf 1204359)) (node (lf 6641602578041397330052) (lf 9150539902853831098384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 900825490804768822) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 738678308946083848) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3359067) (lf 13154877508) (lf 9597722763)) (node (lf 59926403964941) (lf 1117002666804314140) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 17047224446) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 8707655913298387664908) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 88520417992845) (lf 116559171977244) (lf 88520417992845) (lf 88520417992845)) (node (lf 105564995944616) (lf 1144019869072605214) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085556937) (lf 14161084424) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867061) (lf 7674647256766074994708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319049) (lf 16644595832) (lf 1319049) (lf 1319049)) (node (lf 1499305) (lf 9371954888128416448552) (lf 1499305) (lf 1499305)) (node (lf 2040025) (lf 1044951123167608870) (lf 2040025) (lf 2040025)) (node (lf 17114816747) (lf 15839002732) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8707664936990316838954) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1116979577059786780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9002758780282980319240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 130855037943876) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 1135030259721961500) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 846758103335731214) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817673) (lf 11275624488) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482805) (lf 9371954882630858309662) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 950363984509779982) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 103365100175396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1279072873654419468) (lf 1008885487810871312) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1414197357364789290) (lf 112161729380396) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1827019) (lf 116011094655026) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 6567833613938326896676) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 7010564485504485965872) (lf 1006706695)) (node (lf 128104447402149) (lf 11543085084) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 9298276005921082507318) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 6272559594774731063308) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259883) (lf 9297915704756752678942) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929465358) (lf 9150593983432754987092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 12617629710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443220149) (lf 9297969753449839362088) (lf 16443220149) (lf 16443220149)) (node (lf 974919) (lf 116009618112550) (lf 974919) (lf 974919)) (node (lf 16712130803) (lf 103365502828586) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843072142) (lf 9297915697060171284496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516127) (lf 9150404814656219037748) (lf 516127) (lf 516127)) (node (lf 8389369941) (lf 1728700) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 1098981674178215972) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9740205152083120300038) (lf 3408207) (lf 130853695766576) (lf 9740205152083120300038)) (node (lf 15637749897) (lf 1008906378532012060) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906121) (lf 954876383585796174) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 6567779557548658819084) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764490) (lf 3539327) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600039) (lf 864791194616905758) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412365) (lf 9372081032898448162936) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877774) (lf 846766899831537684) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302679) (lf 138551552901244) (lf 1302679) (lf 1302679)) (node (lf 16577388723) (lf 7822338313941447966760) (lf 16577388723) (lf 16577388723)) (node (lf 1777753) (lf 950373881590972452) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 855781796473192498) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 417827) (lf 9297978747454954586128) (lf 417827) (lf 417827)) (node (lf 106115691421873) (lf 8265060178308352278580) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843423) (lf 15571083368) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 6567833615037838524454) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 129753513033766) (lf 1335435)) (node (lf 8412526040113556504708) (lf 138548129792016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1008911881861857334) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 936836692550746120) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3375457) (lf 15570796648) (lf 10403045515)) (node (lf 59926403915789) (lf 954875276826345500) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425576) (lf 8707664920497642422284) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 97316511015049) (lf 136352529055772) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 112160789856286) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322191048) (lf 122606285062156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329169461) (lf 12617678868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 9298275998224501112872) (lf 1581237) (lf 1581237)) (node (lf 680011) (lf 14161330214) (lf 680011) (lf 680011)) (node (lf 1711436586065756268) (lf 6567788577942053109796) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 1071960076816597034) (lf 9463472261)) (node (lf 22542605918217) (lf 105564390883356) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 9298086854736732602422) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 8560090965708674318344) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 129757942218856) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 17046683676) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 9298167931624653324364) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 792721504877281294) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 105565197197364) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 9298275992726942973982) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 14161133582) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 1062939682751217700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 1143993478645252112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557138605) (lf 123156845821996) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056403) (lf 14161428530) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 8707655926492527198244) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 1044938479454978096) (lf 11208302727)) (node (lf 11342766217) (lf 105565196288028) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 954873085050912840) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 738678309214519308) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301739535) (lf 3375485) (lf 5301739535) (lf 5301739535)) (node (lf 3288653839) (lf 8264916051025648255006) (lf 3288653839) (lf 3288653839)) (node (lf 114912858267791) (lf 138552693194836) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 738678309751390228) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645083369476) (lf 116561118781524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702859460773) (lf 7822239234749645635624) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777875) (lf 104464342736958) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 1098971778305130538) (lf 17114783987) (lf 17114783987))) (node (node (lf 15100813471) (lf 6715425569931664982032) (lf 15100813471) (lf 15100813471)) (node (lf 8523341879) (lf 918839889180065844) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1071979319612260414) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 104464611000356) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13490004103) (lf 3244369) (lf 1098981675117740082) (lf 13490004103)) (node (lf 876587) (lf 1144014369366392860) (lf 876587) (lf 876587)) (node (lf 8560262138234951729288) (lf 1144027567935701070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 6494001588452941152268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567661961230) (lf 100066161770526) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 53331750412305) (lf 1004392885984198664) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 90169885884436) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 9298077839840896450600) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 1071972720797663268) (lf 6510288969) (lf 6510288969)) (node (lf 16712114393) (lf 104466222415934) (lf 16712114393) (lf 16712114393))) (node (node (lf 1466531) (lf 1008911879311720464) (lf 1466531) (lf 1466531)) (node (lf 106115691323553) (lf 113261777895476) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 15973638254) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 9002803832771928522790) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 9002812839971183280166) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 109960827043856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305052832) (lf 9150593965840568942644) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709890896033) (lf 720652915320127496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110512261177481) (lf 3473749) (lf 9002947954557074407474) (lf 110512261177481)) (node (lf 128654337392778) (lf 123158187999260) (lf 128654337392778) (lf 128654337392778)) (node (lf 7181279307) (lf 1144030866470584404) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004648) (lf 7231889365801174908940) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44533509398543) (lf 107212987154460) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055115281) (lf 918839887703670814) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 950363984107126792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 93468420816916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237141) (lf 1135020368882270286) (lf 1237141) (lf 1237141)) (node (lf 12953510069) (lf 116559507521576) (lf 12953510069) (lf 12953510069)) (node (lf 16711885013) (lf 1004399485067329574) (lf 16711885013) (lf 16711885013)) (node (lf 1024123) (lf 1071961175657136190) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3309861) (lf 7231916403891613597738) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 810734797835190300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3514795) (lf 114361960628286) (lf 1155085)) (node (lf 130304007577771) (lf 1144026463994478620) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 136352864600136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 12617613324) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 810740302842593320) (lf 88520417976457) (lf 88520417976457)) (node (lf 100617462112403) (lf 8265096195010743402526) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 14966423564) (lf 696403) (lf 696403)) (node (lf 136905641320661) (lf 127553281785876) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671579275) (lf 810727101253779472) (lf 10671579275) (lf 10671579275)) (node (lf 1581225) (lf 8264961094718503436332) (lf 1581225) (lf 1581225)) (node (lf 1007643) (lf 14966669354) (lf 1007643) (lf 1007643)) (node (lf 139105067245805) (lf 91270471270436) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 107763548586026) (lf 11074117765)) (node (lf 26940786647049) (lf 11274616860) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 123157516910646) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 114358336749576) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 6715371534432717832222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 116562057658446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 846770197963816974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 105565331415094) (lf 3422724115) (lf 3422724115)) (node (lf 12148170917) (lf 7379508369780556333096) (lf 12148170917) (lf 12148170917)) (node (lf 9003002017000365523092) (lf 1044951121959649300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 103365234393126) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014166282391) (lf 9150296708473952649232) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551351550132) (lf 139649520484396) (lf 138551351550132) (lf 138551351550132)) (node (lf 9224371956932425629850) (lf 116011631607876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 7674647265562168016932) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 8707718983484380266544) (lf 13356032135)) (node (lf 128104984289445) (lf 1116991671687872540) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 927853686309896268) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 882793497290637324) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228210727) (lf 7527082316872943042590) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297862) (lf 139653010145376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 855771900063236116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670933) (lf 1572931) (lf 14295670933) (lf 14295670933)) (node (lf 11437260579116744491030) (lf 918839888374759464) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 1004393987374891044) (lf 2023635) (lf 2023635)) (node (lf 9372063017957968363702) (lf 936845490254381104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15100813457) (lf 9297969740255699828752) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833759) (lf 1116998272784728116) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 13154017348) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 127554355527716) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1098981674312433702) (lf 1335429)) (node (lf 99517413499013) (lf 9371864802941729341456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 6493893499862860808200) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1006739467) (lf 3408215) (lf 130853829984306) (lf 1006739467)) (node (lf 59926672416811) (lf 139650862661660) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 1144037463540351072) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 846773496364531724) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398537) (lf 13087801372) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766673) (lf 12886196254) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 1062965519663857672) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159669) (lf 96766955749396) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1319061) (lf 1135030262339436640) (lf 1319061) (lf 1319061)) (node (lf 12953510057) (lf 123156577386536) (lf 12953510057) (lf 12953510057)) (node (lf 1843417) (lf 950367284655325222) (lf 1843417) (lf 1843417)) (node (lf 16980599027) (lf 13959954512) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 846774597889441834) (lf 4630585349)) (node (lf 819747502366670982) (lf 954849988058529820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 6567788562548890320904) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3309923) (lf 134153170223166) (lf 42334217707533)) (node (lf 103915460059277) (lf 1117009263874179100) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 9372062992111659581512) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817677) (lf 927848736896958504) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929043885775664726162) (lf 123155906297886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 1004396184921784334) (lf 1990867) (lf 1990867)) (node (lf 139104933028069) (lf 765702107344224292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072873654468628) (lf 918813493921284112) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1116998272919437480) (lf 12886310956) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1810635) (lf 1071979318672736304) (lf 1810635) (lf 1810635)) (node (lf 139104664527037) (lf 7010528450110397169700) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 129753781469226) (lf 13221798021)) (node (lf 97318121824421) (lf 900814488306286620) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 6493893502061884063756) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 9298276019115222040654) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944442740780) (lf 96766553096206) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 8264952085320225423400) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 14966489108) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 11141382182) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191075032088930599054) (lf 8264898028930557345808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516151) (lf 7822239241346715402292) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 130856045215854) (lf 8389402717) (lf 8389402717)) (node (lf 140204578889919) (lf 936852087592583204) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 127555160834096) (lf 9740061023700435124228)) (node (lf 11879653513) (lf 900819985864507420) (lf 11879653513) (lf 11879653513)) (node (lf 128107668971721) (lf 1117004870659801164) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 10738565132) (lf 15638257863) (lf 15638257863))) (node (node (lf 711647915559436422) (lf 3441023) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600043) (lf 98966650126366) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092016033906830) (lf 138555109113976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 6125057704176870785044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691241495) (lf 138551351017507) (lf 3691241495) (lf 3691241495)) (node (lf 12819292339) (lf 1116998271979421736) (lf 12819292339) (lf 12819292339)) (node (lf 1630359) (lf 122608164306980) (lf 1630359) (lf 1630359)) (node (lf 1693419988264583256) (lf 1098975076840013872) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 303139) (lf 8264961079325340647440) (lf 303139) (lf 303139)) (node (lf 139650863194270) (lf 7822320306140008218676) (lf 139650863194270) (lf 139650863194270)) (node (lf 778319) (lf 14966980688) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 6567806593440074252326) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 114360350015526) (lf 1335431)) (node (lf 8412526040113757855906) (lf 9298113855443775946768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 918839889314283574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 765699906710355976) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3391835) (lf 13960183888) (lf 10403029131)) (node (lf 26941055082509) (lf 1135017065582231580) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 1135043458425127032) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 9002803818478277361676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 116561319460892) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318323159184) (lf 109961766567966) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912724066449) (lf 14966390792) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306045013) (lf 97866467393556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1777825) (lf 16913031292) (lf 1777825) (lf 1777825)) (node (lf 16711606441) (lf 136350717116456) (lf 16711606441) (lf 16711606441)) (node (lf 761931) (lf 1062965521677123622) (lf 761931) (lf 761931)) (node (lf 1144052860663513322) (lf 15973220462) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 97867943788586) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1134993975837704220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 9371864823832450269238) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 127557308317776) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1144037459110920220) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960662733) (lf 9150539935839179931724) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 81373390077966) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 819749701120606252) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 136350046027806) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 950367283044712462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 855774099891798052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 9663905808) (lf 1302559) (lf 1302559)) (node (lf 1414197357364789274) (lf 113261241024556) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 2056415) (lf 950367285460631602) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 846773497975144484) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8707664940288851722288) (lf 2617319431)) (node (lf 11879653543) (lf 1116987273641295900) (lf 11879653543) (lf 11879653543)) (node (lf 99135754527527676485877768) (lf 9372062982216054931510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 6493920523659648335884) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 3288686607) (lf 9371702681051725103134) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929432590) (lf 9298167936022699835476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 107761669537806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801122323) (lf 1116999922186387510) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148056213) (lf 9371756729744811786280) (lf 12148056213) (lf 12148056213)) (node (lf 581655) (lf 122606956314666) (lf 581655) (lf 581655)) (node (lf 17114800375) (lf 882798996190953514) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140077751713934) (lf 7600833256674315042832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1040447) (lf 9297978767246163886132) (lf 1040447) (lf 1040447)) (node (lf 6241820701) (lf 1540191) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 12617809956) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9740205152083120300036) (lf 3440975) (lf 134152230699056) (lf 9740205152083120300036)) (node (lf 8560081976655523119240) (lf 12214255644) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 1008919579114340430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 846766899294666764) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 79169333723152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449403407) (lf 7527091324072197799966) (lf 7449403407) (lf 7449403407)) (node (lf 44535523155985) (lf 950337595827666952) (lf 44535523155985) (lf 44535523155985)) (node (lf 139654017663182) (lf 7010501419716539875348) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1237127) (lf 139650862964862) (lf 1237127) (lf 1237127)) (node (lf 12819292327) (lf 8265060171711282511912) (lf 12819292327) (lf 12819292327)) (node (lf 6510288981) (lf 1044951123033391140) (lf 6510288981) (lf 6510288981)) (node (lf 16712130805) (lf 1062947379332612146) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351843) (lf 918839886764146704) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 112162266251316) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827023) (lf 1099008065611399276) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 846773498109362214) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 134151559610406) (lf 1597579)) (node (lf 1368103) (lf 139647641436176) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 12886392886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1044923083607834632) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3408225) (lf 1099008064067895404) (lf 11476787339)) (node (lf 11068532859376786292748) (lf 1008918473160097820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551661581) (lf 113263120072776) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 97865930522636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059465) (lf 139651063988252) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 9150503881753393463326) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 950357387305697292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 112434528969722038816768052) (lf 9002866873271107174420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 2080612379) (lf 1144050657881211000) (lf 2080612379) (lf 2080612379)) (node (lf 16711688373) (lf 7822230229749414133804) (lf 16711688373) (lf 16711688373)) (node (lf 1007699) (lf 14966636582) (lf 1007699) (lf 1007699)) (node (lf 1711436586065756252) (lf 846768000416923684) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 12617859114) (lf 10000343173)) (node (lf 57727112241189) (lf 918826688060915740) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 8265096208204882935862) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 97865662087176) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3309933) (lf 134155988795496) (lf 95117487743115)) (node (lf 130304007577741) (lf 1135043453861691420) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 136353133035596) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 1071944681774759950) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638247921714299016) (lf 107215270084660) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1387137825643986964) (lf 9372062969021915398174) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 116009215361044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 1098968479770247204) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777367054) (lf 6198817656675055681552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472885) (lf 9150593961442522431532) (lf 139101174472885) (lf 139101174472885)) (node (lf 1728667) (lf 14966734898) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 9002803831672416895012) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 1062952877964492848) (lf 10134610055)) (node (lf 15637749927) (lf 900818886352863260) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035271) (lf 1008916280579457096) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 747685508469276684) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854223) (lf 3391869) (lf 5301854223) (lf 5301854223)) (node (lf 7449485351) (lf 9150359766565317345310) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598604) (lf 765699907515662356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147925139) (lf 123158188548192) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 8264961092519480180776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 130856044986478) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 11409817642) (lf 16577880247) (lf 16577880247))) (node (node (lf 106113677910161) (lf 864790094165737488) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 927847088434823220) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 1098994320306765886) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 107763145932836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907717) (lf 3293521) (lf 12617924658) (lf 9731907717)) (node (lf 94569476931722) (lf 109964048269340) (lf 94569476931722) (lf 94569476931722)) (node (lf 8560262142083443769480) (lf 1008922877649223764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 846767998806310924) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 105564056190992) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 9150404802561591132190) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 950350789967396872) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 8560036929110215540756) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 16577388711) (lf 8265069178910537269288) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 1098994318561935396) (lf 8120967257) (lf 8120967257)) (node (lf 16712016089) (lf 129754989854828) (lf 16712016089) (lf 16712016089))) (node (node (lf 29140078370853) (lf 12886081552) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559217) (lf 8265096207105371308084) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 15973736558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457297) (lf 96768163708966) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493e2d391e88a8716242a148f191e221e64628878a49b43342d281b0a4971e343eb52498e7e179c3dc4813833e17cc4095247815a39ba913c5f307be489a409c5d10c0222744758813248b0f6c8675243815a39aa86cc75121b149062bf85d10c0147b62f687510f120f4c3e291ed0c0148fe19090e6a47b059c2a1523b8ce21a7a91cc78523d148c62f88753246148de3298216a44f1e1491390cea46b179c2a151858a56461240ec859103948ce2f085190c1548c61ee87c4a45f17143dc522d86d648ae46a8846a4531d643aa8634a44f43a48f452258bf20f940e885c50fad47ce8f98812a447137c37a52218f2a1e4c31a521f8a5e1e4c383506185e2418290ec0e909d1486e29585e50a8548662958542a42f107429f52158a1a122426152138c9a1b82908c0a70361483e295853e914b229c452520d8d624672905c14b065548260d081aea40f178c3dc52058cd6480e326869ea40317cc06c81bea3ff03448fec0ad1d4d47ee0c78f1ca3f30c8483f4737871a0fa2394c7290e6e18d28e4c527239147de44f88e111be47d63c3879ea39b17c48e651f391d622728f8c18103a14736300889d11d6204c47491cca3cf17d48f351ef834e03840e7484b90b2212a441d1cf110547b644e91eb91d623a28ebc15923ad47a62f8875307be1f128f3c5870bbe18328f2c1a30f0e17cc0b7832107a20edc42788e1102a06ea8f1c3cf2109472e2fa91caa3c310f423f51dfa1fe1e7a8eec8e111bd476e47188850a75476644f90d0910b235444251d78bae475629385770a76443486851d38be21e148db87c523a3237c8e7c8e111d947360dd85590f89472e2c691bea39314ec44288d5101606ba8e3c66b0fa947163cf860121ff43fc46f51c38a561cd435c86348e5f1c9439786349037229c40d51c191c220228dfc5e30c1946f63b791bb914a229c46b51b98bf21d5c3eb51b78f0a1e7a8dac1af2367204c47588068dd317d437451b1834e0742102c03b040946be2f2841d0a8143d624890f4a35b026489451ab8cf619e42b951a98d7a1bca8c1c7630fad45960fc867b22c9443e0fc910f06fe15cc33d9182a21f07e411883af0eb2443a8d3c62f0c46017411951a5808a034a8d1c0990195468632d853d0e95467e326869ca33b1934371519b822e032a142c6b701320acc1424833906620828ccc7af0caa1b9a06ac0a10b8d0346068800b01a9465e2c88572899719dc35e84cb046d465635b8280a3271934338825b0d39464632d8742a31f1ac4167518d8ce2096c8a7518b8cd61bca8c4c1c907d1461e40188c3104946162ef8542a307019c1195181813e0a0a8bfc409093e106a8bec00901dd218e44d8862a2f720ac40f44bf81a612be25784bf0b8d45e612b8234a2ef1abc36651758cda18d28b9c3f9063545c61528284a2df1104012516d812202ea8b5c4090a6a10628b4c08f01fe02ca8b3c5850ae545960338234a21f19ec2b948cb809a443a3f4c7e9119522ce46688b28fef236c3fb516391d6233a8b0c3e30de51f7e3ef8006a2bf1964370515d839a03ba8adc8cd117910ce20684bd0865456620486470a6a106a464c1f700960d6c10e483991b220e245cc5c1098d1f9e3f388c88f7f1b2430b88b911b222aa3dbc7b70b621efa8abc40d08654556335869ea2a719ac34e48c78812106c390886190c2230c463515183ee011c1608214a29f0184119483391b620ca8a6c22f0462004c311828691831fa4460482b91b220aa8a5c1f7009e197c10d4063881e018c27286750891452635986b50b8d451e0fb865d0e020874006832ea27b093c0fb91470432186430d913ca28f002400582330c460a0a8a2c6b70505450e206804f0cbe10ba8a0c40d009e197c218480582ba1f9e3f38804a27f1adc371513d8466132e0098282898b132c2d784c4a27702ec89cc8bf0ff7226c3fd51378ff244d6466885ea26707dc027865f043144c645e8823919a208a897c645006e0822896c6c101460a12895c701066144a635e82828dd3177c2c1860a8dcb1b9430d86e8a24f23ac40940f78cae1ed207ac0f5002603da892c9e5142a1c74510512397322e5c3898b86a243028c2e34b17813e1adc14346a58d4a2c5a88fc5f50b16146c30546a595a21a1459b46a38d4a18643514e29848608ec714511d8bea163430644ed8bee13b288dc099054a032a88cc46908b615ca88bc6bd0de944563e986f6a2271afc1415111a1c2075c240c1a7004911ee240855f08f5443e206853d0cb610ca35cc6bb0d72171a886c89f2217238444151098bae14e4883c1ad220b221446a880aa20717440d685ff2203202487fc8e1113d43f624284a28f9f17e42b987cf0b8d43ee0f48a28a1f3162c2fa850f21ea16bc30445538ab2154c3e250f78bee10f4244850909d113b621e84eca1eb10f42fa850f09d143ce2fa85150bc21822878c3ab074e2b4a37cc6bd050d1bde37c86230ded43be3b183eea1db17cc0d18789037a43ae3e290e99036229c47950e783420eda872c0a10509438e35786c8a1c305ec0d281d6a1bf1b4486ec6d70c69436e36986d90c694366190836aa1af15b42b090d5811211f249dc73f0e7624ec49c8634a1a7066c04183aea1a317b42bb85cb0c01433e0b781baa19b173428184a2a197025c04d85c6a193052c19750c783de0812862c0450199) (ReplayFast.packedGroup 6 0x453245dc1fb232922de0fd9170915f190c8bf48ad83f245e2265c1fb099522ae1208e28914f07bc897485983ba43ea0dec5f3037918162f68604864b07d419244178812105a20cc4090831106e204841a840707bc101420983de0822269c5ef09a514ee293853a8a6f149c29b46038bda180a3e2c5f10f8907062f981c0837317cc0dc41bf8be606fa3e3c5f10f8d1f0e2f887c28f9717c43e544d78bde135a268c5ef09a113562f784d4840f07bc103420183de080242ac85910a9210642c88408b53229c2d4488f914e223a407c8a7101d1f8646687e08fdf23343f7485d91b62172410c8db1041226e46d88ba90df231443747ff918a1ffa2adc8d50ab5226646a88d291232384448486d91c221b241fc8e1107d224e4758892909b23ac426485790ae22da432c85710c921fe44d887e8fe3226c3f848039186200a44bc8d9112d1f7e46c87de8c2f22b430b48979156185a44ac8af0c2d16a644c85a8912722542d44891912e16a22adc8910ab5223e449855a8fc7223c2ad40078fc6001a3f0c7e1000d4a463a7878903464a42113c1f1044d4c5e0b781bb8be606ea2ffc5ed0bfd4c561a48701029a0dcc19752178b0a179490b52c982ea07423e4c5f10f914a662f39298a38f17e48e352338bea48ca905c593259146c62fd91b0a37f07f490551ad8bf246fa8acc03922b146060fd9180a29f07e48a7514783f646b258bc1fb162d44ae0fe912a869f0d3c8a353138cee445a889c1fb22251be60fd86f8843b07dc10e421b83ee086a215c40d085510c620684308e0f14bc38350e583f643920a8c53102a1085e0fb8216843307dc10c421583ee085211ac1f9046908de0fc823684ff07ec13f460f8bea183a306c5f50c19182e2fa860a8c1317d4304423383f208ca118c1f9046108be0fc822e8a8f14ac2a345418a5615022a2c52b0a89124e2088492885b1034216442f881a10ba274c5f709d118462fa86108893103c224428783f60a1a140c1fb05010a0e0fd828289d717dc27544e78bee139a277c5f709dd1f762fc87dc8fab17e43ea47d98bf21f62198c1fd06610cce0fe8332865f07f4197432b83fa0caa196c1fd065943260fe90c883ab17ec0ea41cf8bf6073a0e8c5fb03a1074e2fd81d28faf17e43eb47db8bf21f6a97bc58b25ed4c463c691b8a61f0f8c93a521f8eba487a142c1fb050946360fc918ca25b07ec896513d854244f2879c58b21e543862fd90e0a61b05cc0cd41d78bf6075a985c43f0ae54c260dc85a509a54c1e21e851108fd4c1624484c6a60747bc0125253a4a61dba980c3e723e14bfe312869ca53314ac39d9298a38f1d848e352fd8f1a460a97dc5f7087a15ca97cd257102947be2fd91eea3b71c748ed52f78bea178428a860aa5eb227c46fc8e111be20262ee91f48c0317742f688090c01456e365885fa2b6217a404c89f11c22024979c5dd24114b9638e92e4a5e3067c91352ef91ca21c64538870a3b7149c2ee91daa5db222447252eb8ca61a7a8edc79f02b2476a3b8d2650ee14ba607080e50049027604e81a8a5cf11ec23c864f0cde1a72972c5dd23914b8e2f68600a5c3067c92252d98afe4b6296fc71323894b763a8876ea38b1e1c8e252db8e9e1e142ee871525b31dbc46892d791c2237c3cf52d591a21daa91bc1f7246d4b4e0a99218a5a31a143b952cf8f221e3c31a52cd8a1a1302434c8d510d14b2e1cc83e8915322a4904881190b22042964c17503b202140cd52c78ee6233c474c8eb0be223a43e252c58bea46fa961d1bb0ee548c647588e9239f1e24918484f8ea64af494291cf109d4b062e88789257f06841ec91cda39a153c2a690eaa57b1e241e9923ea51717c43c4874f0ee64a2c46752bb8afe1e241ec91cca43b17ec21e851124394ae63a88772a56f0c141108f44a47b162491e51838bf60f9c8c152858f1217c494252b5818a009229cc5270a714ace05681b0a51b1e242f8928c8a7f14fc90b84210dc5211e40b88d5108e4a5a958c6b124a14abe3428bb088af10dc22b52838bb64a0a91ac587246947260ac91c8a55b05640d752ab867606ba954d22b06d91f96003889b0fc948f639f923ca25307ec89452a78c9a18d22a1c52b0bce150a867c5f307be433a952c19b02f20eba922c5f324894a8e2b7819a9113229c444487391d621ca8a2c1fb22894a862f1926b8bea0774935529f8b4e16640d752358a5648d294ec5270af6056438d85d70a75485e2959216a35f14ac8d7529b8bd21ed294cc4210a7d48d63989234a47b14ac2f3923ca52f08841b64831918a20c294ac52b24794a4e3b7927ba4f6237a948c3d921d717c4875528fa4ca1dba946c601113a4a2e47588e925094a263c292878e2a4712942c3d70f894a0e05681aca50312242e3527f82c200928dec57f21a21c6c8de527d82b2175c38d91c8a4f723844685279901e229c47252778f0e1c543cf50eba1d606ea93ac763249717e4925527382a606ba938c5270e2614ea937c5f524d549b626f80f4a4d7163c30652698bda490444f88e110121744933c153241147c62d985ab23e1499688588d0a4c701fc03c8024a4c31c6c3b7525f8e9e474a8e2c5ed0afe173c8e2525d86d6496e1db9259908a495e470884ea4ab149c20a8536908723ac4215163a2c6210a929d1eb119d2236475888d0ab549463ae87610c69)) (q (ReplayFast.packedGroup 6 0xd02a4ac68900e21fc445a549389be1482a48c48509a9523e1819064a91b0b24a45c2d12913026414354878ba223629a5c57b269551aea33946b26f94ace2ed92b2a90b178c9e9d24b0f1a1d743dc93d30f7551be2f0946ea9070c841e8925b28cd5206289860ea8ff1d443a78a7ca8fb4d8430685610ac648929b0c5b30b620f949b0947b87ca1f5aa3cc6eb0fa951de389928ea8eb162ca39c51b0c2151c63898f988ee315ec3b8853aa8df1464307528fa51e14daa33c16f28cd223e4248437111d51b631586e2a8d7206c42454698e2a4712a33c3d121b151962e7941ca8c70f3c13d9042a8c3208c3fc545f8d8e1e82a2ec2c7162e0b42a2dc7510e9e3162a0ec71528395156a2a945d28b6408aa2ec28b052e3a12a2dc2911d1d51567db94551f59516614582992075515e149905ea8ab0a3473b54538c4a1d1aa28c04b289f197410e544d87a23dd2a25c04d22ad51262cc92e2a88f11bc22f8572a88b19bc3368572a7f7193c9fd5443a14a41fc19c8fd6a84f509c7c048e991d217faa20c6592881212e425888aa8830b1410e543f8bf617e41f8543d8b964d92a1dc57b0e36174c9b254398af6174c38d875126c950de20a8538a86b4bb48db54338e36279a929c7150f0a494c3e254318ede50be8dd85fea85b1d3c3a88c4ca857002c14154298d8e427a443c415110d509e7b983391e694f5e04c93d6a84b166c2cc90ea91eb212c47a54238af61c4c2ea9364a8430f4c86c541f97aa1c4c5eb541da52649da916c753245a23ba92cc32107a61d4c95e925906d539360d085dd036138367268e0d02123af2a0dc57f127550662bf93a6a74317449d054058ba2501446654178e9e50563c283d9101247443e253e382de4f8a474c8e91139504e4078852a21b443494e51d9a3824762454c5d7115243421a0c88b10820d02a08c84d2579503e28180ad12755036389876ea8172274a04d1eb2509501e2eb90d1280b227c8e093a0a80720248ee8814a8031d3c06c88d4a6371c2498d53e7a7ce201a9ffc04701954ff604f8024a7f719343db51b5833e46d49be53f98f0a476a9fbc89710b5457e35b915ea7eb493c44e53f38822171a900c3e124014fc62e585fea7df47cc86847c9a1d21f229f6c3fb26214fae2e5938d26f94fa638e91f4a7cf449c9be53e58cd648829f1c3db24014f860d193df87aa06f29eec1a307b21e248e653db808e08729ecc74f0edd4f5e30d8282a7ab1a4434b8634a7a719543a353d18caa4f3e3588634a79b22544318416a79744dc20b537b81b64dec26a53c981b606e29e3c865105141b683685351e1d4f1637886ef0c694f0e90c920f0f6a05949e0c657085d38a620a81591c5120763ea87d70dd60f3440e84d6a77f069c07581cea19f067c86753bd90e6134a9ddc19f03754ee62248572a65305bc99448878ba643f44438536a76f1dc429b53b58f0e224a40ec87b103a06f29d9c71d02b23c6a9d8c807224e21cc9bfd37f03714ebe2ef858f031e48629d6c6250e854eae1db885590aa239a9d4d3a1274f440497146ff8dfe1d0a9d2c09501954e8e21e84e680f701ec0bb819aa743067c0d7539f890a224a9cec5610ae2066a9cdc5c3098d4e6632d8430a72f10dc8e153958862195c263539380c208da9c8c68525714e3e9af87bca71b47cc2ff538b8d8a13229c4c78d270f1d5c3ea53858d2a18d29c1c65f22ad4e063a891bca6ff155c269537d87a2068c98b537b8b4a06e29bcc43d0a414dde1e687d6a6eb1ac437151718b0645c29b9c4130e12483a9b8d1c103594dbe2f0911ca6db0f9c0e8536b8826128a9b4c66b0de94d9e06d88d4a6cb4a3c29d5363809210ba3cdd2ed0f35134626888f10f854d862b881d0a6bf1704264422984521d9433e535d8b0a1cd4210920ea6b71d8c1f387dca6b321bc406532983464ca29abc87910314d5696785c6a6a715643b75351808600f4262534f8bc618229a6c04501954d2e94e871b251d122e86f848b09810ca63af83290e0d493e89391eb249e433a46fc8df11d9226e35486390d121b2c44d88b08fc7149c23f847b086a104c3f1910b0a6d442604f912890ef205c43b9108a6931e249a3c74f0f894b4e38492d2a68b12342615343808610b20c1c09501a505f60c1817ca6831634304533f8b961c4c868933da21a14da99dc5d125c6067c99cc89d224e06e299bd1b303714cd647884d0910f21bc44353338b961c6c99147c789ae23c43e35331913e17fa997c74f0f0a1f12996c65b085d499693285368e97122427347458e9618743a2532b8b1a1842994c78907a243aa419d0c710660c22993c5a509a54c962e58713264717fc886853aa64305ec0a8531f8cee08da98ec6b90de94c6e36287b6a6331f9444a53098ec61f5a96cc651085d4aee04c80d2a483177c2c18608a3db013c32f821ca3ab11542aa8772a3931e343ea51c3890a13428cac04d085d45fe2f08608a2f3209c3fd80bca2e3177c306514d82a6486a01fc03f00861502897c425241d05f60be802489431284268887310d5444639391c2a21317bc984453f8a5614fa881c5cf25b143ee2eb91c8918f191c46350ed8bf64442714c527221124ee2f6910291d71cac49d48e183464aea46dc5cb23a923662bf91ec91ab0f6487642058c960812469c5dd236d23362f69240918b07e48ca48c383f6) (ReplayFast.packedGroup 6 0x3f44145905c9ceb0e7473a4ea19fa23a8414b905ca1bb2ea43c685e724924ac273ac09d24961d74987832d211525565d4924b0ec21d7498d895521b639d2840c1591e0140ce225841692ab255486e49dd8bd21b5c3dd495593ba4c6c4aa878d249615845d493fb0c3602743b0875d0ae21f64988930f062207945a086f529fa0e7419692c32a0638f49578085260d38f6819900505ce42025e1cb41255e2f0a717cfcd1c7a092c11f8e2e9c7b401411e8e3ca1bb0e9c18b4e758f6e1cf45d4809d261e533483f4955a636186c5d4924b0ec21d742b6878d0fb20a2473a90dd0caa1ee42d7932312aa03429e9cfc3205e0a4474d5323975239d432c93232a6a3f5a991c78d05124b0c3ec4e758512186c04e8ba90f1a1f6498787bb0f6e16bc39e865d26464b0ca668e74a647492c3b0856d0f1a1f64a92895592aa1bd298dc09d1752492c3ae878d0fb24c4492886b10f761edc2f38747069241fa8fed1fd26363a141498e76a6370a54a9551fd9d463f4c148903a93bb492c3b0930f074e08c24aac117026213a24a5c23f04863eda494c01f0022034a484c65929e20862475c041115b196410c431f8d7a522204ec39d01390bee2bb9322813b2ea4925875d262202742f382fb0c421d1c4a281f7063e510a17dc2fb1752424a17dcba905f620c61d8903e85fb076c0e842fb975202742f485e30bce4c3c17d84072a4e076c17e8321186229dc4f88c472636310217ec2fd13c630145fb8c0115de2f4c281857f27d50bf6988950e85f709e45d4809d0bd2179c3c687d90dd6492c2b8930f05fe4b0c187830b054a0a8437c80130016006c00f809f02d243b420294a705f62f344ee8ae314b60f54a6242fb95de4df41e7881910620bf417d80d90442272204ecba924961e343ec87bb0d62158498893d301ee53ec3dc87610ace4c3c2fc809d2562006400f84110b8e06a40ed8407074e22b4475832112a923ae3b088eb2a2e24a204ec945003a02745d4924b0f1a1f643dd86b10ac24c449e980f729e254b498794f90dba033419088fb129647f448454f9864224da04ecba9013a0c3ca93409da4961e343ec8ba90f761ac42b0931127a603dca7d87610ada159c2fc86e30dea143424485c709d253e404e44bf8512101ca2a81df219606a425f55378a161822a9acea7052240faa99c1e9258954c632e8216a637056498d43438e360d0aa97d3fb0d3954b63c687d905124b0c5d48596aa570a747d65529808e0852a93c1e5080d4ac65d4924b0ac21e343ec931127a61eec07b92b0aa4b2ea492585670ac21e3498885f901a217a4a8493d2aa474e340dc4ba988022ea207bc5e70e7603dc9075331834243ea420d1c126610d0e94e8159111621041a1552186723cb2a8fcfc11cf60a6c7f4551d87623d7a5d4cba907821e343ec92c32a3709ec7af5519a25a1af4a80d0e50b8d42ae7d983390532414c3d7904e9d53410c834828b051e0a347ee90ab28823aa2a17d42f0ee54b0e35e8280a0ab09147cd4ba987824c3c925878d0fb20efca80905517514aa696192e2a0ab0ffc190874d0ae20e9c82a8b412a322b641e8937d02de3d9479b881704764aa2a8cc1d52726545e1e782211e9154561908ba4aa27299c1908a78aa23099410a51b58ba246d2a87cc4f06423032a77caf106422bfa7e5cc0706423122741c1a328ce0f44a774e759d0639d414982911d3939d67e582951ce93a0e81a8fab053a3a0aa85d50b2a1e415c1458fcaaa1f0a3c1498fb4aa1b006c0b4550ba06a408414c8faaa0ab15c42b082150082012c0cd4ff5a0aa0b541738ff4a0ab41541699002aa13432c99a80caaa0f483c0b455058af649f2a81cbab289a2b7aa80d30f077e53347bd54ff8d6212bc06581a929fb53e40ea54fb8042008c92854f981d21bd2a7bc71b0ee153d632c8216a9e701140b454f1801e004492854ef908a495c1d954ed8bb602c40d953938cee4e4a0dad461218d06ae0d5859b036953ae3368766a9d315fc97154e7a4624b8a2cbc27b207d135626a85970bfd53962e685fea9c70f94a6040eb81da03ac01254e181a239baa6fc04929bb0254066524d913e21b48e085d12499536e0258546a9b3012c0278540a9af186c37a54d5846e1d8433b87dca84b05bc3a8857f07be48c4a1292e2a46348c444e53f5a7ea4b8aa69c5cf0bfd167640c8879102e17cc06d84370ab616742695371a6e22052a68c6550e85533e86d87baa99b0cb438287030fad532e3a1865b0a811f261ef87c9219d532600480cca98f46ac11b51af8b0a46baa62c0ad1d51530e2c2847e9e9b0b747a65335808a01242a047cb8dda10dc24293350f9553060bd92e9090305ec0ea81d302fe1202a20c047288152fe04a80f2a97b187419654bb8d1252e642b882891d31e2447454b7813e1be2a5ad12725c152ce2b1856f08f952c628b847aa7df4fbc98b4faf888a039c2744ae985323eba573cae709ea2ba2a57c71b1f3152b63158746a9571d3ca1e54a99ee6529e77283371e6950860b788f5a39e23d4a10417b834a05ec0e854a58e3a236aa51d3c7082d4c860d29320a943068c3c39482a93f0f440b7946703465276424881b0381212e94e884b28cd526e00d8282a1bb1ac486e54998bd21b743dd531b8aee175c28180ad0bfe24ec44f85a510da442c252931b0a75525e94e81590642))) (q (q (ReplayFast.packedGroup 6 0xbf2991c0652645242604c8908aa230104a88536d813e09fa0c0c18126d908160f78204918b0a9c4625585854e22ea457c035115d0ed62c183b4aa67163ca99547d83c651f2a28c35f28a14d062f19340a533161494c55838af656029f6d3ed2395501e0ac9406aae70edc4299257103623b4ab9529383d245c28b3c52b22cd138627086f490df1d3c94991b68943121425044a78a06129c43793f0ab034b942d391daaaff14b420785950eae15caabec6270c3e1a72abdc5830bbe483aabbc4110c5a103c31385132aed3fee28b8ffaaaf31034318861f0b12150490781670e851e6e389879a92f73fec4bd55778de6139a7d1c6f309dd38e613282189c6717143dd48ab92aa38e44558fa3048e38caabac40d081e164c23e5573834655b61ec87c50ab206ea451c7632ad921be43788a29ff710342078fbb810a164c23c4e3992aa38e47dd823d1ff555c61339566aadf161c2a0556d82f215ca9c2c2a70dc53b8e77183391db922de04c88b68923038c24884e8a64b4ac436f86b30fa91e6e2ea879b0a750ed62ef854087670ed42d383b28f4b1a3c9c2479d8f3a16643d251ad8b1e46b28e6c57f264936be0b781b89b43067c8e64d318c0647cc0de4d2f9a5e36846d782f11a6155aeab08cfc8867012432b8432aad309fc140800b2ad155661fe83ee9a4355646904d038d8618d267eccfd1a05373631182829b5707ec141862d004935be6e68dab053235ba456c047115955a630d82189aaf355c6a94d59813209fa6abcd590516355aab3c6532acb011c10c5563824203d2ab0c6710461557e33883770461557614e8dfaaab7194c13680410431553e130954eaab335bc14e8dccaaaf209c3f8806e9af31fc44134d0d8c461b8a67eccfd1a1a091c6bc4cfd849233f26d6c473011535a6a9f82089a0735a4681824b1b5955563388234aaa70f4458a55518dfa051c192554f8ce2553602e823499fb093467e554b8bf217eca954d878cee08c26b3c061045d34066808d871a0608f46b44d019a0208ec1208cfc9a0334041238d66aa931aa4365554780ba08ca69dc05d045d34be6978d3aaa8b0174aa1c67104652dfe06f8b7e970317dc2fc8b9b0dda2e02a81c5fb2a0617e42fd8ad707b62d92994c753265155062be8c5caa7f5184059553d8bea17ec0f6553b8ff602caa9cc5cb27b954d62fc85fb15920f645b952bf8bba1e1c95f552d80aa03f4037552b87aa0f5c58a552784b2549602e95178cee08caa87c057044d52ee22986889b4712e4a494d3b9b460b5c69d42038c7e1994a5d82029b0b19943444d2f8bee17ec16c82df05ca36146978061012a03e2a81c3d307b22b1aa7fc5f70bf21bdaa7ec6d50c691bee2fb85f90d7a1beaa7dc19f0ba206b29f8c57727e11bee33b86faa9f319dc8a74369806608021b3c3690ab20d9aa6ec035082e44dc05a54d3805a431aa62c06700c213a2a53c6b7054e4602a45c64527f6522689886caa90b199431f94bb27f5488e358867724454fee01990c69c5b119c8a146158cee10340fd9129259e002c05080a31c5a171a309c6130c2a1b2a9f5c8650fe54f4e2c7923383ce48ca9aac57f0afa329a991c5710faa1f5c33b8383046d4c6e380832ea60f00f408994dc993f327c64e84f91961327e27a84ff193d4ac635886dea55f047c292517d8b0e179c398920ea1bb17a49aa503188da19440218430a043193432a87809feb15f427c85fe9fdf15f4a694fab8afa181273ac06129a938f62c4807f02ca066a713ce8f1f6e0a7482f4e25a9160a025d4c0430ca211b421749378d6e196415686e292130aac02380d2897f0ab4a7a409da4961d745d484bf1212008c04e930f066641fa495c287058d12fe04e8ba90f1a07f40fb81fb1c4a24ac25f8e27126d38b62f385e922ad389e007801d019e38f425e87ba9257389c5d4924b0ec24c44185952f1255389e71381fb175207dc007801d1c59389e04e830f03f607e40fe8ff520623fbc16d90209c4b07ec0fb81f90c4202745d4924b0ec215b42b093111c4e12fc18782c7080e049c09784790d3609dc7128955126912fe7d581fb175207f431781f70042003c00e8621013a492c3b085670ae21e343ec85f927a638f43dd86e3097e04b4a7f4e3d801e00742f480d29c4f18845d4924b0ec21d743c693111cea389c8cf87bb0f6e179c9574e2783f62ea40fe81f7013a38f47138937a7a624dc83c4fab83fa02748428937a61e0f3c49b4e75874e24aa71ec1fb03ee003c00e8ba9061638b616482c70dba0332713c00f003a032a495cba9013a07ec0fe81f703f224ac7138fab1f8a0b9c7ce492ba61e24ac1e781fd013a4212713ce2503f207f411f90009c4b07ec0fe81f91c79277632b865b0f6d25564aa82490486093471249559c4e092c11f8e2c92131e345d4931b26221f64925875d0ec2255486e83a72a5e242473a89dd0f6e436c32b839d22f9415695890649c4f415471352b19fae0a5c753517d97520e9c203924b0ada1584a9392b1032a11f24eec78d1752277430d83a7080e492c3b0856d0ae215843ec93110caa1cf432d87bb290a549c2d785b305fa065423e86f50a4a13a495882c905a202648be80cca5632ea43c687d9262254945e192c328a94abe1ce874692131d843ae92af0f6e1ac486d8908a55f19741ac8746a49300340665039a072) (ReplayFast.packedGroup 6 0x51da3b5c7130bb21dac60f5265a546499423c476b810a146c2bd85270b1e17cc0b787510ed5595e4678843252d49c61ca927108961fdc3899656a4e335843fb857b0e26163c0bc85d918c202140cd815324e22214471880915111fde64091711ac11dae3f1867f0ed61fdc4678413111a10d423c56ad80c208d2b55d30d00494a5e0b783db252d597e32b8655241d35866b08a89191231b42bf965f2ccd49169228c1ead53054c9d056a7a48a2f2ab52c71525b9211e0b783db108e4912b51c5dd0d8e5a2493c87a0aa3b54747bd56a18e121512b2fc89f2382067c2f987872cbe39329b5c48526d55a7e8ee9276ad3b1da43518f932d371a145b656998c461b82b4bd2770d0a49eab4ad32f110657cab49c8e5114a59d2b48c517083a130a97cd2f907715a3e2bd9610ad1b016c012540d8af650329c8c581272130f62758c3ca89351249a35395a72a130ab45c5190dd15a262ed80b103615a1e060813caae7068cab956858e124d4a402c14710095a0e30f8024884b10942a345a98b52214ab40c4890a1a131ab3fc63f0411597e44e889f23ba597ab3ec50f187149962099264900b201441d567b81ea3b02b3cc0ab036159de99a80cca72f108c01f933529b201429acc4f3272d128e2429359094559d62bf9666abe71754af956738d0a1db2a58c41d010a52c2b38d4a114e959be90b841d010a145c9734b79993a1a145bc566d818e050aa02c153280959ae285860aacd3146c37446ff84d24542260c5c10b62485c20e86ff0caa1302b33c5cf25c559962e794318afe50c2b31c8990ed94d4e2a79352acc3136c2b9565f8bb2224c24b87a0a32315048c89218acbb49e40d856279ee2388c1238f40a763036c24293b1036152be2a7962690f7204443d50fb8af61c6c87d4a69a95e29a287dc19f21f5596e20a9654acb3307c5f28c610ea24a3ab2bcc612b8e2db2b2ac57b0ba614dab29c1770881594674c8e3b01fa3b3ab27c7652615593615595d4ac970fa43eb5649887a1444ac8564787da59168428f21066e3f729dbc73d0e5a18d29b3c74f26cd1fde2bd93b68b17162c2878608885f450c3fb842eac871b04249562791324d4aad9c6190de946162c19184a6e7589cad98c0ea2df103c8b747f78cae0b223bac7f70fd9115644c88690eea4dcc22a56418ec61f52b1fd29117d558f6326869a80ef121403b545f8bb2517ab1dc7130f3d58e63b087dcac6f0f8499748558f0e176442a56358e764862b19c51109d958c6043847eac5f0f64647562d8c4258ae3198742ac53011cae753ad8c324eb29d5d3ab23e9589ead9871b19b958968d58234abdb1864af655a18c4e18c43b395a09f47189c207862d08223e8ab11c0d9293d588631086290d39587e30c944aac3b1d44b0dc57b26c9586613295e6ac2f528461f561580b603bab09cd831a9e0cdc6df5383809e4e0ab08c6852c1f1d3c3c483d9258d54be8e3952eac1b186c311869cac170d5cb04c04b0435581e23986a2877707cc0fa83baac0b0254077560382960cc2b00d445233d57fe117823100ca46aa0bec17d0ae557f60518286888311048b3546d8c3a51b2afdd12d0b8d57e60fb81fb058d57dea358c4cabeb0f641e88c4ca5b3119496c55f38af649c2af8c659043557be32793ad0d3957b631186deabbb1adc14354d1abba5342984c3e3261157ae3a8874f16c957a630d862b0e8156f63a895bcabcf197415b956487030e0419955e585721b92af1c2a52ba9196e32d804922ad57863b187daabbf195432b8546abbb187431586dea76b17cc9da55db89ea5392aecc6590439575e0738140abab026406755d38d8e1e72ae8d14b08f5573e32e821aa4a71d3c92955cd87f63e0aae5c78d0f7557262fb843d22cd571e34285d3082a499287ec4f521f94cf62bf85cd0e364cf25e7c7130e2a2f3a42ad45f04f62152a2fc78728bd215642a83b8ab8b0f649a4411181b20c0c08855c38d8e02bc25255c1879a0272adfc4f518f156f63a78c52a6f311f49bc847aab77036c40e55b9886611eaadbc43d092156d602e808aa67b13fc20a933d0bfd56ce3898715180152b630d94acab6313fc50355af8e3614eaad6c27b077114fe2c2853e91d30f6447455ab8b4e06f2ad4c03f033549ee93d876ca8f31d34a3c55a786620e12ad2c7510e9e3092ad1d5a30e2a1c4c5f055a397d21c6c64255a1881e14b42b9559f95261a14523559d817e030c012530d8b12058498652658af64992acdd19f0c9a3432accc4450a3941162b085710ec6434a74bce970a6a395a813d02705360a348225027a0d60a54813559782ee01a2acad4f5042e19743da55939c8a42a41258fdca547157c951557d888201a2abac0852afa55d2ac8c47f08f219448ab558f80b600f404552618b26066c04483ae922f15ec930491591da495c1db40778a4e174c4484075922a245c012400180ea000403b476d8eda15343ba5265a4ca1dd29dac1a327691e6e2bd879a80fb05dc03e819aa51f16042e984150e364a3aac6c7630eba0cbaa3bc5d9082a51daac5c5130c16157c2b184e90b86073aa1bc5d3286d080e1248202a9170a74a4555898ba24fd2a55c57f29553a0e1908e82a907068ca4153338afe4cca9c2c6b727090bee2e582faa8af0a2ca2b533f8aee4cfaabfc5f92afd561e335919eaa6f1784a9b42fd82ea)) (q (ReplayFast.packedGroup 6 0x68c07144d5891214249d144d38ec60f8c3ed44c1890a036c9bf44559032449c43c889d09a9038e06c93de80f7134c03d80832d3901ee22a93d3191201ec4748bdb151101ee544845509a6160498684c118ba245c03d815302ca038c248c5d10fee17fa071c4f109f22a244b4896509121f8c7d780a7004a038c09e407ba61a16242f492a324361c2403d84910ba22a22248c869286101ee2c48541081a13c427c8965092201ea62ec395122d2f6e5f28c5b1901245eb4e84d291d311549e98c890716134c2c08a890ba24b8c45088990b020e84b4d877310d31d4460f4813ad8a23b23f1c5d1274e53ea269c45527a6134c40980850a2e21a4474891717c6307463f871b0af64b74468910b253a1f8a48bc8e910d211544098517010a134c9e987690afe1f8c1d7819f0ba24b8c44e889f224e4704b548593010a4984951816b242211fa474c45527a6322440980850b2605e40cd815310d2115428b84d30afe2a240cf85d125c6227444f88a1224e470444c94fb014e04f406b81b90ab2245a434c45527a63224544819f102602141c584550a2e1da42bf85d125c6227444f9127238221a40a994fb014e04f406b81b902de307a434c0850b265b4428b8ffb074201f40cd92a302d611fc23c81b92c42107c06b96870049204e43488128fc7164c2f98a5d14da2a14543871b02de1d442bd85cb26ca1f8c0a9867f24c921a62698c5d08aa4f4c62f838b17b6316c53f44d388aa13043b4858909a602147fd8517242e107497389650915134e269881388aa4f4c62f8c150afe204c53f44d38b1211543b483952cde318222acc6d09a621a426088e908aa46b4ad28c69251e3202634c455098246b42698869190232545f2968f17c30e845b648e989a621a41ca88e91902571c5b648e987162f92269c4c109a6178c474486997c213044348455235a3254a108c1e88ab11546444be198da2f841ca845518d24114374851323aa233c4398c9518f21bb49ac51d5872a2f842c091d50e9e4b445b651d598d23252822c581208944362218572a08b2dacb088c8e98d3130422a91ad19112f8626085e709a623a688f8c6090d348f45f2445588aa21a44748be1182e4e046344be191d221a422a85fd09a613fc2e6933d183615fc2ff889d224e4b8454248e990d211542fe84d308965b3c5ee965917c121a622a85fd09a65b3c43488e918d22a0462dd10d21a123a62fe96cf09a61154434933d190121a62bf8bdd17c213fc2e684150bfe22841ca889910d22d1434291d488ab31b422a85cd11d25b542bf8a8f27ea29b2474c57f0b9a17f426984ff0bfe130422a88a1113a449c474819f248923a63c688990b12179c225857f14da4b7438493c288ab13042fe84d30afe0e5462d845518e62d9c540874f0d0a174495444558b9a15fc2fe84d30982179c1ca8c5b08aa1d3c27f88e888ab15fc2e684ff0bfe228444c8b730d0a1dcc2aa845498b7179c2c481790a5617e43b18573086a5a6c63684558afe13fc2e685ff1142162422a44d389a632223b5d4450d39134e2698c5b0ed65b545444c658bce5aa490c476b8b2615fc0bc8c6515021744971889f23821daa632c0850b2605e4b6e819a98b731949608a7e89a73224269808518c1134e2bf96cf09a6316c8228395182e204c54050458b2615fc3b492a502a62a042e893a8922f2f9448b8c8089a75b7c1ca85cd0afe318482281531512067c971889d113e449c43991c129f6029c0588baf061a050c09d851101ae06e42ab816f183212142695045898217342bf878d2d9e1da4930904502d62a240cf92e3113a449c9bb81baadbf5b7cb678be51512501c64056df8b121da4b6792a52dbb054c2e6857f27522a22b6dc6850f124b1ab6cc38b18355b5e1c58a6cadab15fc2e892e3113a449c9be92c118495b3e54496cf19115b4e3a89296ada305cc0af819aad9f0e2c2bf85d125c62274893937d183d5b36a4e9296ad97037c63b569d88965a72b64c43701be135a245c5e90a2e021c90b841d0e5611ec348848b27a95b1e90c85470b0a450a908c1b904e24842b62d257077113e627c8c78ad87195c8ab56c19e8208ec7a7407b8b1201ec2a0842700495afe0258168ad7b0a747b55449919e512446b56bb8cbe10c2afbd5f718153e1e16f8f86a65b15049969218a58f1d3c96356b98bd2031c36e9680ad6f012c10a55c78e36571ab5ad18704115ace19490df0f795ac67118f41047a3d3ab57c13b0286144407c53978b2605949cb56a7a4e64862a24d1eb114a5122b48c74f237959b60fe81f90709134e09d814301ae13c4269473f8e7e4612b2bc709230951de1c49392a67f0ddc3eb52718a2e59b2908c0d702811e76b2b939089831304649476b8ba2067c0429273033513063b593d319121da43b58a89033e130438985d50a66434499f8f99113e104c3a291c123ba48441d0879d0d8a131428b9270a5af1e1c2ea92d6898332043b593d30ed21304544947718c25a4464485812cce228444c96a725ba307ab53d667113a449c0cf87152d4d5a461d0969cac57226496e54778ed21dac260839524e35a7463044c18a2e46bc0b28167242e52c4260864f2c5513062c485e50a5646bc20e80850982058423c856b22de432c24696909ac30f840de47f7913e47049d0476b98da358493887f70af61dac6308c1f0ea2) (q (ReplayFast.packedGroup 6 0x2cbc251cb1d167215fca7288a111322bf4b528aee81cf164c04281e5261a1084ace807d02ce030c05f916f074e5b34187927101cd108e2e894fb2382227c30140e783ca0e441d3807d02ce054c053852b010a164c718842301ce361c03095ff046258cc2d585f50ce24eb49078cfd0826128a073c17700fa054c05380850b2655f406b811901ce11e437484130946211468092650b3521166198c49187613d479c8f67048e3872251cb9d16f62e0c5248b910bb213d425193a08b3705bc1ed9297108a2124436881b0382166c0cf8aab156643f45514e318bf60394aff9596884707940bb8391074e14ac042859321e22bfc58f8221084655acaff4423aafa046407386e916462cc427a8e311f42091c7fc442183ca0214986830f24e2164c09d814301ae13c428d945d073a0e9c1c8842308420fcc19594c128ca52cc6b3951321e22bfca7782212011544e1c883a7073a02140f2830f0286146c278813b01ae49c4a89815300fa5abc04f82cb2bda467c4558b96a9670e441d3839d0b265a748a5854502a6544c59b54658b264c341ce83a708420fcc1c880d70a5657bc57e96e70ea205ac2a794652966004c11783cf12855b96b0082caa96745bc01296cd00c222ac6809445296551965678ac528ca2b52210d201013e45bcb6682d10d6e1b7c21095ed233e11f2b66d14b0436194c23e55efabde5b943a896f11562067c5c783db2d995bc6a9196ed95761d44b32871514c95b96623952314ed57be0b5816f0336054c623849114ed52ce8cf869d0c36194c73b82ca884702142c984231c7a05942a295ef2965548e0cf857f0ba2548a248c57f09214cee2bf933aaa27544c6198c490b9a0f54b72551387b633bc6d7c787034636bc40a91c124ae0edc7e593a12a255b9e57e8aef16721d4438a966514621e1c0d08321079e4972b72ca771a62311ab6ed49f14c534c60cf8d30a8bb02140f2830f02764a642f39397247a0f041d3821b28b9580668096011155440e042859308f211f408c869d0ce2565a4a2c63d08a200049f58416928739141ff90928103076c0ba85fb07ca07442df83912de21584040809d074e2d545eb95ff2dcd0206b78856128fa0e440ed817507ca07442df85fb01022f441e783a72bfe5b948094081928a1e1cb78874d2dde5bb40ed817507ca07442d9809d22061c4c040957912850206b7796ed2dba5bc41d383e50bba076c0ba81d1033a46c40bd857f0e9a4b8c44f88a1238222640d7877302a65b7c9ce807d010200921b2c3651f115b761c883e514b60e9c51c96dd2dcd5bc60ed817524495bbe0ed81750eae4892b76c17503b60f940e885c50fb2460c9c98bd5079e0e9c5a9822120250d967a783651ef55a0e0fb96830435391683490130486090411d90a91c8a3f74b75c0412dd3194c10d56e784420f3c80956e597a208845a756e3a4ae0ecab70c5310a5605a2b6fcb510d0a2fc2b6ec06107220e9c11755a98b120594ad456098e020cb26d7c1a31b5d21062ec80ad108239321afc35f2c115b5602a802901fa01c2b68c6390cce52eab67d45d009657c410d82cd0c3639de04f828691174a740ac888b102206aa73ac00b01e5389e7138e7682ff535473a817f03ad4a562c49294a5a34b446de46058afe1812b2bc5dd23824774979965723e95b1640388dd25e62024b2bc1532cad532e2c485e52996486a97ad2f521a15ace0098232aadf1d24ab78742ad3b0d64ae7568f84924feab43c08f016d389eb438e27052e3a8ab43c29d05323a3a73bcfd31cee389ab37c78d240d596635f8280ac9b17342818602a73f17bc2e6939eac43179c3c687b4ac2314ac2978748a86f03a4a1b81e10b5e16cc274856f039d56de1bb95b6abfb00a431c849f2b8f114420b55b784a208baad7c32b065a00543128236ab5703ecac7d1d51911474e2a691d2ab171adc8c0556d8afe51928f9d37d23e659d2a84c5d125c5490e068924291d30e644a3487987d24c4240cc6930d1a48822a5c873224e23a222ac81908aa21e42a584d6a893173c301486981b6449c4398557079a1f6c3758868a87b005c00e80eea25f1cd42c3912ea86f0784ac553f38af250da9efc1132b1d01f62c9807ca7871b04afe53a78a56542237dc5e72785185637d86148b3b13ec2ce47cb89e61f2a9bfc57b287938a62bc8e28a6f71a343c051f78b9e47dcb3353778e62485a2a9c3e10aa54d960d191eb224e1e24ab653278cee46a2875c16f21d5154e89393270aa53346668924f18754c9e06c95aa88af493c993406d80da115a7d5c5051f55480616695f1058d154e8f5912707c2154c9004e77853639da993c89d0c054b9e32a8748884b513c212821c9d9b104420684c89ca339440848ecca5a314c4297832e89f313e463050eb8ea643aa8dec5872435155e439912701b606fc0de8557264d31a62bf8c68985b15fca244bcd979a46f461652a98a2256da947c0472c991b5e36b93c48e7b5acc39686350e7a5aca940c52d27e549963a68440a3ab475463052618cea1bd2922cfb31fd20a5473d52118c3e18c43a351d58a0a27fa87fc52f0e8d41162868ffb891213aa7d7c6dd0f7931a62e595ae98bf43fc3d04bcf979e311438d8bd698bb036c60c4bdb8bee4a022d1c873224e169c2d1937e884f109c2a0491790ba22c2474c0db10d34dec2ab84d681c7) (ReplayFast.packedGroup 6 0x164c05f819b02a60e441ce830f24e22ae45328a77154250e455640f9810a079405f84212aea164c0cd839d0296186c36f81690b460c3c93896490036124c30c8391002a08d40a984230bf21d3407c88ab2d3a452c422847b09e21acc25140f9810a07941879271017e052c36f85932c92186c1ce819b02d2006c24984212aea168c21185f90e9a05242988153072217f407c969d2296211423d85eb09e2171c2cd8783014e04ec06b8ad10ba217b40cf8603113a227c89381b90aa215640b7889116c22f342428b5a81f302140f2830f24e202fc0a586df0b26592430d839d033605a400d8493084255d42d184230bf21d3430c8391002a08d40a485310c3a43240a985fd0f3617ac3a2866101f213c422c87cf15a212441b28b608f370f04a46474d8c320e441ce8593033605a400a8235029214c42e881530bfa1b1436c96c32be258042f5847b0b8e13c43c1874d0fee180a3cbcb55169a1e6c5a9474d95aa43c43cd8acc8b47052418794c1039e233c1f996cf023256e2211c14b0c3207941c8839d010a164c0cd80bf02d2005411a801b0dbe0c3c9388153084615fc2d186b30fc5168e3a688ab229611ec27885a28e9b57ac5668acb28762b122d1cb2926662bba211c14b0c3207941c8839d010a164c0cd80bf02d2005411a86df061e49c40a985a301ae050409d84f1014e108c59b45a38ba202142c9964903ca066c0a983910e9a1e5c0cf80a7028613c4301889d224e33442d181b90aa205bc9cf8c32919f052400d830f2982073c1f996cf050e0464ae882c88e9b0e742c98b1f164643c4595848509ea22ac9f896cd113a10d49de46df83ca0e741c880850b26066c0a5861d0c3618641879271017e5924aba84210ca61934327865102d2005400d8531029208d424986df0e9a117c42280f88f2f1f8c2a78ae681f3050424985fd0bd6171c3cb94e301f1128e251893519b51d362c9819b029214c433f839108f213c42b994eb108a5ac43a6484587821eda3a6c5310ae61d341c8839d0bfa17ac42487cf02f617441ce8a4110891b7e68086df2246380a36fc5b70b560f043de414b83ca0e441ce80850b26066c05f830f24e2512c10d814b087e11f423c867f0ce213c4467893b288a17e46808a490dbe172c2e68b74927714c40b448cf8ce219fc1ce83910ba205a429894450bf617e468086df108b2d4c5c4940721e11b7eaf58a40829707941ce821b010a164c0cd80bf02d2005400d814b07820fcc0bd86de8f5b05bc92c46df83ca02141879271017e0e4411a85930336512c0a9869d115611ec278859b0d67029cb57459b873a0e44467414b83ca0e441ce80850b26066c05f8169002a08d40a581490a62006c10d830f24e2512cb2481532aea10842cd80a7108a0b2435992cf21b61a74b00847b08fa13c408c856d0ad6073c3d646b383ca0e7410d830f108a0b240428593033602fc0b4814924e2512c29885fd0bd61a7436f847d0d6a1acc2b585c6908b07941ce8085061e49c42c9819b017e512c0b4801b0a6205240a5859b0722005411a821b2c92211249ac5d10aee4fc43f1889f15e22cf48ee93e8908b0acc05381e5010a0c3c9388593033602fca25815307220e74aba84210d3a22ac23d847d09e204642b6856b039e2114467c849172e128e251819f2835212651d96ed149121161ce92cf0f5a1d1c3db47ad872218ac38384930e12171c2e487ad108a0bec5c448458afe50c43a887e3158d1eb651d8a492c3a290a2cdc21b03ca021418792710b2602fcb24957508420b44900869d0d6e11f424986350dbe15b42b5878f0e0e1eb42e345558ea2211a05fc0bf084307dc0fc86290c42021418783a70d3a22ac49a40bf817e0e9caba40e79af2081205fc1e5010a4c34295830f24e2164c21080c3017e56748b7807d02ce0e9c1c896cd01ce0f0494c85e72206232c2cd82b3108a01842aa484582ee0e441d380850a56164cabe9601023211fc8cf9587288a2e04a81943f1bb9166e16487bd0f220a1a2aad5ff1b0e34ba073c08503ca0c3c98684212b3a21141c8807d02ce054c053966924e2039c2cd88490aaa2ac40f2830f010a49c49868421014e567403e815302ce0e4442280e70b3621242aa9669119e176c2ee8cbc919f0794042830f24e259a421080a7261a567403e815302ce0e444228849074e039c2cd8555033e311c0d98807224e210c0b783db03825b4c5bf45558afe15540cf893a8aab233c2e6857f2dda29ec5398a5b01be121438a85ff2cca22742aa93bc948315fca1748cf954a298453887150ea25992424c59b01ce02140f2830f261a1084ace88450b2601f40b380c3017e45bc1d3839102a6029cb34927109e2050423f80d70cfe21242bf87e3164a1d443b988cf1086290427a96d3147d2906b698a40964b29cc27a8a7095cf067c99b94fa909321246258b93156a0f6cb69816f033e5272424c84916be29140b783db033e17749b881c0909319fc4248a7517a2067c2ee87150366598c405484982de0f6cb698849103607040cf96dc8b37039c04281e5061e4c34210959d108a164c03e8167018602fc8b783a72d9a0e44b34852b24e238c42cd84f1028211fc23c80610cfe232c5738afb15da2ccc56782210e2a3ff47d282471c692b9e5738b250b9e1c543b6969f11a12c9659284f51641211628895d68b37))))) (q (q (q (ReplayFast.packedGroup 6 0x26ce4f089fb13da2e344e289b303422e0c50a8bff142654cca3e8a1714321e1c5e64bff93f62d6c50b874d14322fd63c48bcd87a624525c6c9ed13c227eca358b8c922b0c8448a91ce971b0eac50a4b8b834256b25c2cde12bfe404a5c1c3ab13f52dfe3c395ac96fb1e1c8734b7787e60ffc8344b7580ce08ca5adc7512ad92c963c393aa96470a4c81f44d18dda134258dc8a511992bb601f932c95cf13d4a72939f11392a9620493cc953f1d5c3ed4a9dabbe151c90c84bd0b0a4d8a539c671229d1c8e323872292ab126422784169277119421548618b1e18421a4c6a30c9e4c541a487010d3a51142c287468e4714d48b588610e45141e2678506926b511c35145638ac60df4463492b866e0cec79f48cf86fa443a463d165046a01942b948a7867a229a425c84b1eda3d3475f484b90960b9417b8f4490973af416f8eb89093004c005808a908b3cd47b1823b1e8d1fde3fb8ef51faa0cec7e147f78fee3c4419c8f1a8fef0cf419b907c8fcf051c0ae47cf8efe11bc35143258dfa0c92103c649067a00dc10340e7805e039c03847ad8c7e081a3cdc1e128e906fe0b781be8f2f1944350477183ce49ba3a6c3e501391c86a0981b28dbf047c0d281ce8d7f07a493744c190e6449c0cf84c08d67144ca1b417782ee076407281ce88f302142c985e5083a46bc28b939708f205848b780c126891986a8e8f888bd70a4c8bb45cb828e14d437e815d0fce1c822cdc5350dfa231a251c36f0655124611e82471ffd108e77683371ef510869bc852487e33f5c78e833720fd0d967218451212903e62c8858d0a49038600a801b01e502fe2298a0680fb002400a816900f901461d3957507220e7407c8421017e0794042830f24e2164c02880a7018603842cd8153030e05a400a853106ca0fc4a3a8bd1180e2fd45ff87510ba6124457694c1079a108a248c39d07e203e40f2830f010a49c405f842100a2030c05380e1074e55d42cd815328ea2fd45ff85d307222f4460387510b2605a400a83650a62061c1e88423980e508cb0d8e4518121c241f987b7288258021f8c593010a07941879271017e0e9c1c884212aea01442cd80c3073a05a400a836502a603e405380e10b4651d41f894c107e612442518c491f96108a248c491185d0fc60f29475072203e405f8085061e49c41f88cbb185e2a7c58d884b19650fc60f28051073a02fc21083a72aea166c0a9830f010a49c407c80a701c2164c1c885a307e1166e042859300fa066c0b9959c8947164c04281e50b46482c0ba94e302d250b400a814906ca073c08c84a30ba61c6c3b8867f2ba22552251cc3f09230c84211c22120010fc6a3a80c3061e49c41f8842329820fcc25143f1a8ea030c18794e309460f048a883f10b3612447e5459b9c7e416c1238fcc8947390c832907f048e0c8425143f187e22c9a248d43b0ea2311a211c59b084650b4a1d8c3f28423362211cc4919d61eb455943f1987e3354a508cd681c3164c0f2839d074e51cc5c28b77172229145a785d302b24a740d0910680a30e9c1c8839d01f20c3c0f280850276050c06b851b00a20f04070842303ca0c3c02883c1080e02140f2830f073a0e9c1c8813b00a212441e080e107e112461e085930f1a54bcb678d67254612422d1c32b237e05340cd459b95f62cc458d8b27166a1d4ca1d44a3989229d41a18c3e892311f48a588aa81c30c3c0f2808502765b3c9054051810a079418781430a3604ec06b83a72aea0e441ce80f9084249c42c980e1241601f4951819b02e6108c02896cd00165aba028c051045e22aa028c465092201449fe82ca88472b3c2518b9081c302140f2830f0286146c09d83a72aea0e441ce80f9084202fc938859302a6061c21180e501c20d94b6783f329820bf402585bf0b365b945c28b5f16ee2e44a1c8b4e8b370a1c30d86230d3a22ac5c74551abba0b42211c153010a079418781430a3604ec06b8391073a03e4211808503ca0c3c0a1851b01f22cbc04281e5061e050c28d839d02760e9c27880d70722164caf74365846a587c1b244a396be527c5a74491abda467a211cb3119d231241e88dae81f30e9c21080bf03ca021418792712aea03e40b5817502e605dcace842309222ae459b814309e204ec06b814a892315fc0f28085061e49c405f84212aea03e40bb81732b3a108c0a184f10276035c0bc817502d617fc44e889f1086442c24884a32a464a741ce8aee894728cc52396d314ed1246594933b1559108e2e585cd0ba22a720a5c19f2672180a07cc0bf03ca0214187859303360e4407c80090016030c025804d028613c41b2814b05a20b2c1e083f3010a164c0f2819b02a60e441ce82870df2186c31186bf0d3a1f6445588490ba22e5c2bf95eb08462d34a0e8b8a884747349998b548297164c04281e501f2066c18780c30096002c938814b233e188caf683c11255052e042859303ca066c07c804d08fa15b41c8800906ca012c18788ab24e202fc0a980c3028613c40a586c500160e7421183c12d5e48942488787173a2df45c58b5528b650ea248c797172e4ccc2bf8b8d25b62e2a211c0850b2607940cd80f900960c3c061800b2bba0b1a1b2d165046a19c423e414b873a0e440a588ab2c0219348cf85ad0a5e16f4af6874707821ee20a5ca49147628e45219439147d03e607c81e5010a) (ReplayFast.packedGroup 6 0x10962ed8c3886b70d14196434f896a4b621a5c65126c5024e0f9809300aa1f7a015c27b0055089e09480d080573d542128f570c860d6c3f58f2f0d8a0a241a8834f044e09a4131826b1c2e49e47ac802b24e212ec1a542279eba0d44321844b042a454410b8009001a012c0208e610c3218743298edf1c2e127c7ac85350b96216c4158839044e3d745f682451e8608d41b183712aa23d4a5f6cb49242e2d3225dc8b11dbe011c25d45cb807245aa212c7eb1e5e013c144865f0b9608721adc7eb1e5e1094131835a8977217425d435b884a1fac79786c505120d6c7ac8c3b2ace3d2a1adc7eb1e5e0a245f6804b042a0d6c7aa4bed9cd2385c3f58f2f051244cc7ab84510d8a3b7c75d8e651cc2127cafe885b10563ddc00683512a62085c7ae861d0a6a2fb4113c33b1ea60cbc1b183711e86015c3338245044d2fb65f78bed0bca473275dc047042a172e1a88f54884b1fac79786c5051249e493880471eaa3ddc14487eb1e5e1b1493c9271008e3d549468f5d0c8239a470b842511920d6c329865f1eb23d5c2e584bb805e114420c856f0a6612540b4801b2349109614487eb1e5e1b1493c9271008e3d547348e171dbe00ac7ab91432d7612ec1a8842480570a243f58f2f0d8a49e493880471eaa4a347ae86410056172e43188b5069708e4128826b1e863d6433384510d1100ae01582890fd63cbc362927924e2011c7aa928d1eba19048b5915908a21b1c7ac8653043a0cd41a585cb1ea539a63f58f2f0d8a0a240208e6924f23d449388f551efe094c7a182dd1d76044c9d24f7f851201047bbc351042939a63f58f2f05120104362951104ca39a47a5c3511cc939a60948e689dd3004c0654e699092032a72fc25b2475388604a919a8fd70a4c7af434f851254c4a28865d289e4f6c11c8027009e010472f92791c4230ec1278e691eb63ba47c593451f223d2c0f980910812199c02b80730fd620ac3ef950f028e0d8c1a78f769cd30a547ab8f591e861144afe8e6780ae21943f980729cbf08e414492711cd6399c7038c3b049e190c7348e5f08a2199c02b80730fe6215c3444e659efe39927c6c5351f19388671082951c2d38e60208e38a6b3010c9e05337a66e02ac0578aa2a68b3e442288f8aa67316249074f7f9efe0a547aa5337941602c44dc52efa5de39841458e5ca5df0a5c1468f2ea5b74a5c73792ad9ee20a347af529785120342946c35d289d49e693c829b052a3d4293ccf5b051a3daa938ce631cd60a3c730526583ce01ea930c1dd22e14976325841924b34f1c102521980c203ca8b2d16527e5473602794da838305bc3a983df0381465e21b84fb09ad1f1e37687c686531e3c194517ba81653a28b2c88110e64d62834c1eb22e13d9e97787a098a71ce48de4c4f80260332623c5e10a16130a620c1a1112530c62f385c698530eb418d4c1fa4f2234a5e9c7311ecd29de89393ba93e3079c8e546e983ce21822a4d17b189e1524614858122ca307a2a4c9f118a6307c87e8c472a6631448bd8c4f0f0a29dc2ee81e920d217c497b8c31073a2f4c38a92db236e15242bd88dd1882224c37484852cf945ee1d58c1ea2cb43f46238a772a6631444f88c53073a4b6c5e948878b021c4c443512581b23582891c739252943f660f90fd14ee17444f88c530afe56f49465069834229da632c789250a0f5c4769257171527c64f88175183e076c1f2874d28fa5bbc0e88c51188e313c2d9969318c94006a22869e8dbf05d40ec91ef0dbe498a632ca770bba202493b87090e2641a45e949f193e2307a61cc19f015a13dc9d84afd8982201a4f8cc65188e29dc57e953303d23144949926f10c231042f08c31073a2f4c0ac852714ee177489189f128ea144c6148c3920024fca891ca77221f02b4881c0e323663932632cafd183e0e745e98c6521fb0eac6274c6594ee15fca8488a11132227c8e0889d224e316c620858928d2314404e83cd18ca5a149dd5069a52a3102800c485276a220220fc6190cd61d243c040c58b8616cc28b841f018a130a7fec5e90dba4e3a7fcc4b529bd3f5626f86f68ed7194c3b5435f8cba0d7a2b7c63d2b8d157e2b5855f0ade1594a22827308c61a7a7e9c2710d3d3f0e342874f14813ede1188d872c713eb6851903f1f430bac8084f6d8baa1c4c92f4f67a75e45c27b1d455058e2eba7a6d12d0d6e54027a3c52f06613cfe0ba81ce9e731d440b783d10b02036c0d181c18b3a07021dbc751076e4974a578850996f1c7465b4f119e222cf438e8b2a9e231c5438d8b2c9deb398c07e8e189d7f1764ae14ebda26e02ea451c5f911453ae638e8b9c9bbb37747984d69853a19146b44e31852a3ea270ec6192d3137767a882911cc5335e8928cd7136536bead18c9719061c745f34d01a6e633bc606871d19b533f62b986b924c133660bc817507d1335e389943299a3596496187d48cdb19b4a2291190862161c351475b8d3e1a743ad9196997b32f4a2c9457204532f67db8fd3051e3eb265dc71310124bb4af94cb3a3662f3261fc78d2a5d30ee133923697ff01e4042818b27712f362eb92ac971b07744304b838392558a50cc25f2aa9285e0cb81890ae52856016950f22f6431a509c2b52a21233e46795fe93f7191414e93fa93db1784b3549e1877e3e0a4d9c9fb073a26ca4e2c5b10d7d26ce4d9839113f5)) (q (ReplayFast.packedGroup 6 0x53ae1f4964107dd463e37991a9231d53a62de85670b5a0ff409081c903da163c3ea926d0c111a6e97d869aa1df43bc1f454e58bc2178c95852ef8052042c038487d92aa113c89a887d0a0d45d63af91749d2f11347f44e919d2e3a426eed2ef1bb9538e9e29388a9b71c4cb2d441988a2106290cc0950232137c90c472380721c8a2b1c5710ac535a60198d68817f043c05f54c983be538a4a2c02f1289166e19d859a829717440a548418a0621027f4c03b1fd1530e014952ca39b0aa48e653c7813e4f1a61cc3e51871497601d925c99a31d8c66849558c8625522f5c6450bd552f614b968e8837192c20d515f855a457a9e4c7572791484e358921286b70dbc1ad4ff982323fe22e5c6470b9552ce12f955e9f473e8c45254afaaee22929dac0412769528e15b9570915b0b1445640a38146590a897c5e5225d23c68a7862323011cf62f4873c894f173425346fb8b121bea20dc03b08351f0e3e188f1232d52760ca8276a807500c9be517b8ba245eaa4bc19f2cf152060ba8e3d298151ee1df8c10a8e700f49d25465807a026409580caa17b09acb4e4fe98c96528c1024e49a17a3fa41258e48a8b7012c1ab82148867012421984bd29864f02a11c645218d4e2e97f946113f54bfe019849d020202da0a7c34d029e44aa72ec2990536397296bc33706763fb2213c5e5084d41b68369076a39b0d444cc4ff58bd20f226f3d5211df9358627a8a109333085c10a861b2855074e4cc936d03a532de38a8cb690971914a6941d3909626640e981a704fd212e4cc83f526da4b0c425499993321be4a5b81a71e7d34c608f89ba93330a8c7b88f4f05be3e5a4cbca390442296a4c4c61d25fd25fe2e88d3092f705ec1958f74929f076ca358b329283201c5e649138af6149c2f78437239915862b091c88a9707aca3a41bd833e06f222ac0df1ac106e62e8819f09fa036c22a854b037122964bc8995114a246a481c5f9129d22964a085d1122625a42bf897f131223cc45285ff1fea13c44bd890293134e2c491874d25ae26624bfc913128225e44cb8de712fe26244cb4de78afe1034aed8de7113d2626a1192df13114e2e2e8857f081a104496095091332227444f9127238247749be8549261e265c3c391c51c9a379ca1f87a1014e4e2c4bf4941931625a44bc86310c3e54cc4a0943f28b551760a98709287526062f185f5130151663899458a8b71d04a2cc1e91f31515e8e887a09b830ef46e04de7a3ba47042e881a10f0e393457387a1093e379a4a7c74d129d4e2e2f2938aa8a30fcc04e544b87ca0bf2a1fc9890e26265a481c4fd120550ee2ee92f32873204447391f4a86f05d4ad054339fd23ac4148904ea85f40fc832828f2141508e2f29578a84314b420785891145134621b84f3090a1342a0dc0df27c14e360f0968aa5af1e243a786ed0f854b561da94512af548463cf91dd25a945ee9c693baa00f17143da4979875625a249fc93f109e25e24c3c7572c9526160d193ee92b70f9c98848d1a81a1c4c96b88d09227244c4ad49838b1215024a0c5df2af1244e489839d12812606a3e894f8f1a2fb2497c74f22f5244e497898112264a4c4c149138c620eac30f8335129e1d0c2f38985081a16242a092691225253e206894f0bce4ce24a7c3ab130a1034abd898328d2261a497c0230c620cd419883ab130a189c00c85330e3648441c8894f06420e9c49782350442401aa05c26d2dd544c62de85b70ae51b2635486450d9244c4a694e338b6638ca9fec5e7241d4fce09780d0a7d3193c3ad53e585460c529e6c63b08a2172a9e4c58d0f014f1e0e49614a77b0a8471c53b584d25a729d8c8072565381e07f8e06a75f5ba4b4e8780a65f0254a6494be9ceb05a40048e7486bb0d74ae748dfa65e1c4c46f53ad86423dea9d5c685258d4e7ea5e821a978f08841e7901307e6404248ac39d12292e8e110901a922b2d0448a82210f322e8c1e4901097470eac48a879903be0d8c0fc8481046208bcad783f30c324eb4004821928862e8a48acbc50e9a29545e3839d07ba24545d14bdb8bd22f6a48ac1a10f12245290ec1cf0b8648729c7c7310f711cb62c792c486531cb4194537f8f1255ca9b9c5e30ee14dc65e29533175d4d161ea8f88a51b002c10e4f779eee5932941c0ad2c9a44040d552818e361d449bf524787562eba5d8cbb114aa51d44ec92f728ea03449238bb49edb3db44d9525b90d612923e5c50f10c116860ba83eb03a116763a983dd0f95070606d81c08ab716742ad85a127912bf60cf8afd2505490e1f395e0a39b2234440965aa337178435f516b8a261ba2888c6b12b664dd2805d4d9289d400e0e480f49f2303ec92142fb82b20bea7c5c19f274246cc0dd4f7f8e360d027bbd10125653d7613095449eb30d74a984f578e36525a1a0d29d02b20d022b7c02f0add06e60dc889d0a9e17fa7aac517098d3d4e3ab8a9f27ca1f5a7a8c57300c6075a7a5d1110f013d0e2fc8d872bfe16f49c34f2f879e402a5f7c22117dd3b7e1bb8d869d770644465847c9cd3068c4234e65a4b60d9a3edc2311b0e19e43ed4e61834615523b0c2311b0e1d848e44e1790364df261cc1d503a615c42e2947a890308c46b3822f0c4e00242404bef86420f3c8014bed803e008c0d492808fd71d440ac87ea90570fec04e47eb8bae53da25dc1eb2901) (q (ReplayFast.packedGroup 6 0x37e41fb864505fe0cd42958df31bfa080c35483070896522c6f48495085610b49a1861900120e2413b443183ea0d445a083bd16d90fde2958dfd1bf2191435483070d9637a424a849d0ca224ec6f64361868a36021a8c297068a0e046d290b9051208446be958b0b950d161a88dd483eb08441c08da50aca159c0fa871f04820d141b0852d055a19f4aad8d1486c31c7c11d8d80868b0d1438f82410476084429583f71a820d846be8cfb1af640c46b98643093e0c1c45e913522b235fc1aa8d6c87ef1c7c12181f10422029c1a88d431b96373c6e4834706b21aa43348cff1b6a37446e386fd0c8214d4204889510c622ba1a2c29b068a42e41a88dca868b0a2438f8241047608e41c08da50a561fa469c8d4106c233ec1fb834506aa35ac6bf90310c9a1adc6b984310b361e6437047e991d6548a38fc1f51b390c1e354849f0d9507d611c821103ea0c1c539871f048e1fa41c5954e8fd333dc688471f847229cc6be85cb85ca34aa218c495093e35ec35b82b123390c1e42d81f5114e08e410883811b4a0cd45d9881f05120a5c85c830711e235f46bb8d2b068a0d546b58d7f1a6e051c37e871f064a20ec41e886310fe1fa42e58d730cae10c238fc2391a09172e2e585350d0a1c7a218c52b008610c4b61844b08ce12542838d74903f07d45d9885b114e00c411c8211066a33e4124834506aa36e46aa8df1028e207c41c83251a0b0d8c69d4cf9976608e46be8d3b06ee0b8c6b8485b83ea216c3388d6d049237225d9cbb30492091c6854bb399f609346bb485b83ea08e4108954704622ecc1bb885a97672ecc1718d7c9767091c1718d1090b735c41238d0683eb33e46ed83811b4a33e4296823906b207d46828d0f1a260aa414d9133176634220fac3590702369467c852d114e08e412683510062029c6e58dd11b920d1c5398cff1b6a34cc6e381f5028e023c02a84090a6a1f7c42d88ae99ef0b9467b4cff8b7614ac2d6938322821194263452d83f614bc29686b70cb218d267cc67119f209341a88dc899f3548c11c83811b4a186402082190a5a14c40fd805d004a027c1548d3304720e046d2861900820864154821105ca373a453c211070236940fd83350a5a14c46a588a71a5219c46a3824d19f2010402e8025013e33fa694c3350702369445382111a9608e46ed8cf9049a351c5398cff85ca34a2453c23903f614bc296852b1a72350414b8249048e351c67c8a730ce240c46948d45011e03fc3258209104e1fec05b8d8d0d6e4a9a108cd4d07023694a5b821086c308ecaa842119a7a357c14482111a720e046d282ff014e0d8415886bd06aa36246b28d991a5a365c04780ff114e209c3fd87f1016e4bfc24a849f1b22363c67f800b050d33fe29592d9085a36542258467049242cc67f4d898cee1be4009838904650d8614486bd03f60cd4297852d1ada3624168867724aa18d49e88dc91aaa195c1b08dd1104e371c1b88863279a08c412e8d049a7b0b7469e518984a23b7a108c35104213786329863484230e046d286bd03f614bc2968de10cee18d410892c29bc30e046d294b71a7a0b746c44ddf8cee08cc6e1c0130df136366a4849f1a89357e1c092c31b490fde14b8d6c87030fdc16982d51bc20e046ce4d55acfe08243248df09a7300cc0188d409a6f18fc31d8d7e9a6b18e436543f787ee36f21c0c52f0a620e023f2c3771acd0fde6a682d92a5a0fdc1d882d7066a1f94a9783551a6a0b4c6cc4d35851a0cd41b4881f1072051c192836305a646223f2c14700660a34124823b1b2a36246c68d2d29ee36643248209103e20e419283631aa90fde0a3952d00660ec4146833507ee370c1aa8ddf0c92082440f8839064a0d8c16b8d3487ef051ca968033051a0cd41fb8d3906d20b5c41387f10ff60a3404881f30a560ddc76f947704ba4c7c67b800900a604243f28071016e10242258495085a34da69cc2391dbd0fde6e783771abe0fdc16b8d38a7a314bc29693d09bb7094caa34d359a6a4e4c6ed51899b1a34b46aacd5507ef0fdc8c4552daa5a556416c82d706a209446e794f91a655566a9683b11ae20ddc16c82d71afa4e4c6955551848635daa96d52d06a254be1698d88aa5b0b4c6b254778cee51dc8a7552386a234125d9c0a70b5a104c2dd84c90a56343c5d98cf8aa43218c45f88b50c261a22a8ec9170d11544e13596e8aa1f14ac2b2855d08fa11fc25a9382aa0714ac29896beaa03010cb6154fb8c7e08fc3338688a9ef0d54a7452558cd649525d9c535093e2ecaa77c1390c1153a6297852b0c9e1dec3a34389871208da5ddc71d0e2a2eea5cfcba50e262e7a92ac52f0a5a19349e750ef8d621bd2859c055020601c282fc2592a893ec602296e09d1f1ebc8594e89807a14b429880952d1921f6082849910f939e682f8e8f052a408a738ce71052e0a6c1468fb09ce339c473c828b1d1139c614782991ce142e614b829b1af542ce32a9610a163186430d86f2993b141464e4b83a03e42fc1228e4a8b5f006400f80ee89bb07241fe90ef03920ff41f481c907fa04845c185af03da163c26e926d02f244c4a754ead8af249522d7d4ef039204845c185f707fa07b4a74858f0c1216bc2d8856d0faa139450b456d8ada1f4c2734eab9d5a3aac858849d21653ab675690b909363ac2756c499093e3ab2a77c1c92ab1) (ReplayFast.packedGroup 6 0x16c435f83ab180a06843c6852d181a16241fb96748b535414669452d834234048e28c0d1016336a216cb3123ca31221fbc71f113d05ae0b58be50a5a16543ab878d078e0e0417d81a10f261e542de85b10bf216a44748399065a30744a4880b18360fdc31a85cb22620eb450b8187085a10aca5445cb8eae19bc21f8781182a1c242be91f68b5320145f2442b86be172a0b5cbe50a5a1e341e3838105f610ac0b54557a3ca1522215c2fb0a5a2f942ab85950b621824278911d24d61d5c3c683c7070206843c987950b7a17e41e68399153e0cb41e788e915ea252450b818f031216a426d842b1832306c434894082d705ac2abc5b10ee249ac4e191e5073227aa0b5c1a10f26221440a816b10a6213440788dd25e64acc4e2855706c61e0e196907e8aaf16c49358595114d05ae2ca85b10c1213c493581a10f0648fc47488af100e0e643ab85bd0b6217e44a48af50376155c0b5854f183215cc972844318360fdc91049c586762022457c783247e16c4935859503424acc453c39915ea305c0de953718b922160d085dd0f06470492b91dd114e439a405c57725c920163c98363065a1e341e391f88e6b05dc981452d8f061e3417d83810e6a20143c985b110761624b01852c900b36bc4028be7238a2f8a402c805266215dc2bd8c8a900b31fc9438c828a5b16c43c1878d0f260bec1c083c70e6a22140d085dd1076054c0d791c1113e202c4578709241e14b43848805284d22be17d83810f1a17740d085b10f2620ec0a99439035d221619688851b5e1d1483e88af238a2f8c4a7c321183922be5f383211841221619681a10bba20ec0a981af2382227c40591f9183a4a1c610480b97ce59d45f147358f1a0f1c1c082fb034217743c985b124d649bc5f284311076054c0d7881111ce1cd493b8b1123ca308239ac5b10f1a1e4c29644319b5e22ba1fbc58710f61cd43c0438585ce3d3a1c0c5c50702512c21883f7070a0bec1d5888510162d6c8f28a34910b2accb388a3087ef0e041fb839114b50fde1c083f7074e28e42e2944b14ce3984513480b94f251a453a443187220e021fbc3ab07010e164e2838194ba0bec1fb8a8b0e2a1e341e387930b620e04b01883b115d0e063c682fb078e0fdc1c08a5d15161c542c488ae870329743c68431064229b40bc8763078e16f42fc8395119e0e141e683808b83054c8fd4431878e41fa1fbc3f70f2610c21fbca5d0f1a0f1c1cc83f689a7063c3fb43f7a3f229b21c4c32123c50bee3c682fb151a0eac2e2944b146e33e41c88abf28d629ea17dc5c50712512c67c878d078e0e2417d87930f2a1e0c921832d18460c8483d84d3079a439c1fb885124560d9a269ccf90f1a0bec1c4879302ea17142d881d1153e33ea1c4c2fb19f2170444284d310161e343c18a9f07320f341c48c2290171e342e08cf905f6134c64685b124de1e4c67d44d38f1a1e0c2d884d30d7e0eac40548858f1a16c458986bf166517063c685c1167121ee328864f241d170617d8cf910f60e442e08a9f0f1a221440391c1224e227ca84854f0afe4eec1e88c54910b2a7c3c9878d0f0616c44a745c18f261e342e087830b620f341f188850756253a61ed12716032274a84494f833e4e845e6815310763384a418c44910b067c2e888072382449c44f81bd27764c5c06b854f0bfe037c2788c3c90f71e343c18cf91032308c3c985b1280e32141cc8c97280a20ea40cc3d107130e2491f47cd913a449c9f042fb85f60eac3e882fb0b8a0bf46838cf90f261e343c185b10722202c2e887cd160231540cf857f24fa311441d815327511f3667c8d0705f61f341c88793065a4eb2405cb3319d2520c62547cd8f1a1f346748391129e312a3e6c7d10b8a0bf43c687830f9a202c0ac8b2d19c2520c1c88c4490171e34405881927422cb240cc78d1016206499893a11e21202e405888519ba31a467748198afe15dc67047cd8f261e342d884d7831e20ea17dcd070f9a1f443758cf90f261e342e285bd0b6217e464681a10ba2341458981752592075c0ec80d714060bec64b857f24fa32142c4883b19fe15cc0a98c7b086a06bc27e887b09ad0bee3c6897512e21f343c987950b7a16c42fc85950ae619d403184e50c6a20649ae8c7b0f02321427e870905f5341667c878d1a0e32341e387d10f2634141cc878d0f2606842d88c970afe49f4642883b031e3e0a683c7d119f21e4c3c685b1138a0f1c935926f162634141cc8cfb831e20ec642815919f534161968c2306420f4483c4cff8b8a16f4ae48f5099f71d141e38daf1e3533e63c68c0e99ef07647c14805872a452a192c147006220141924bb385ee404249dc1c707d123ae1908b5e915f1d1485248a7a556202244ad2630335216e38a943a907b136c224483b8b12464241cc17503ba074240fc061298d1fa69c990108e3f17743c185b1238247740d792d30f3d172e8a5865d2add16a63bd94450fee07dc6f0459b85d20bc4806452d832e063c1cc919088630e64196442d9ee63b9419d8f808857161c3ab85c50b6217e433a8f4a87ef0bdc1758ed11cee40ba1c4ce1710a50e063ca909306ee1f4480890a31f5a0bdc143809f1da90d862988f4686a31e1c0d085a907710d160e4812303d907d66ea83811b4a07d4108c2b1117507d62188211066a07d41a28d3906a20d8410088291182)))) (q (q (ReplayFast.packedGroup 6 0x4ad27b5d4b511393d9e0558ea69eb70774980926a864b06845be85dd10124bcc72692ab06491f0e37687c29ea306843c396a297332e643638b79197d3d2e3c2945723d11f1e21b83e101be1f1a7a3c58f03ba05d40cd4f3da4b2106a78dc3b5096a49025e3d455058e2d025ddc0472dd12e7e5dd8b9e9273390c7eb824b2139249e49c8bc7124d3c466fc94f29e0741dc7f682471c952bb62c4819115d92ffe0cc8bfe9de30cf482c4ee59e823decb0491bf1d8f3e6419e8eec9d5f359c69d813a9d5b22ac5a24e999d5e0cec74e4e95abb2513c3db4e8b8012004c0694e8580ae199ca4a4e7b9daa0b5c81e82e51d8d39e68328e319c6240fa73ace7520260b547f94e7585a60b6c8214e739ce640b476782e91ffd39ce76a84e785ae40fa207c40f0822139c4524e7184d6559a735c099050a444c3dd4b35abea2bec1e98b349be702646f94e65a8560862731ce5d0c69174e2e98eac9cc322ecb2c87ba9cbb179c3c7872b0f7139667f8828b1fed395e7138d59197901de2f780769cab13fc8bd4e31851a3a9a70bce791c2e38c41468ea29c6340ec70bc29b051e3a126fecf5f1ee20b5c7604df9803600340694df3807a034a618c52b186137c631287652b4d37b65a08f711e9e37a412192371f2537a6b608f709bc3454410a8041027536e6007802102d1365e0ac929d220a53b26b5c3bf1b2e36e46f095331ad630126f0cdb91b2e0efc51383d903461e2413d83b924ae23b41d595c514cd36e6a3d8d111b71376e00a800902d1373e0ac85d7220e4a726b5d2c115dd2ba65748d6a9b9300ac6e58dc91ed5372e0158f5a9b930a2c79e4db988020f041df8db911760a046ac8dc79b8e397479e82971cd5371e79896bd1cc536e613d84011ebd34a67388d289b2f0fcc6cb4d99834236626dac27f26da367605081ce9b331d3c409c78904f60f5c40992849b2f05d420083bf0e9a46c41e0827f04f60e44821946307ae2f626cac5890bce47b480593fc8a8f179c2a34d919e060a6c72a4d8fa0563a2c14d904c9b1b363414682951e15363672b828f1cb10a06140827f0c364a326b6c5d11ad9362614582971d1935de6bb8fc09aff1ac48c54d299a5235fc14e8e309aff39cc1498e809ad735ac7dc4d7da88a1a826bdc01b001a032a6bbd02d05223a626bad0731ae70a7474c4d71a6ca201a6b6d419036135ae833829320493596005950c9abf39ec7e0828d1f6535563d987ab1e9935061b08d409a97068c97c937c95d32ba47ec828b20812ba61478ae89a8f010410a4d43865a0cac315949a8b5716ac2db87b49a83053c2e34d3d9e0a3c0c14c8ef0971302ac4454b7b85fe043c0818e5096c70bfca8f8299052e3ac25aecf95080641ca5abc3592a6115868dd8604834f158496240f380b603d407981a705f9052e0b7814a96a7006c9244b4d8bd23eba592c1a116492d2e38e8f98968f05ac9844b4587ae0f3c5b24ad585fa16cc9354acf8eae05ac3eb46a58d4a42a2566c3ff1f050d065668799159e0d041ce8ac8959f43c45644acd8f3206dc5668acf17220d041ce8b6a959f2b3c0db8acd23e6173c1e881a302de29247c5937d27de054c40a9127168a47048ee889d15aa06c25a2d1f317112b56b3a85cf0f0e202497194490f421c242ba849d24362dea567c799036e2b345b08341073a2d62566c3ab074a2b345a785cf27ba261c5ab4acda3ca0cd451d8b5f0bba4f745b2898782d6261a1a0c76906822d4c56743418ed20d045628b5514722d0c0d1816f0ea20f445a28acd169a163c0f487130d7e17843088b4915aa34f495991b327752b56a3a8513168e244c5a54acd8bbe1afc5a2434195aa0d0451d85dd24ee2394444929d16ba177c35f8b588683528451294a10e2a0c841a08acd0bbe1afc5644acf959e2d3a5a9cb531a8251a456acad528d62d8a6a0cac516aa47cc5a14acf96be2e4ca508ace96a72b4c5a98b6123ca2e7269ec9d5139627244e994a1137d34e628886f49a6f038473a4d2d89124b32695c4131ff934a67388fbd20520a4474a485f8c86335442f86cc91d723ac5a74d1187ea0272687d0e52bf5343693c92709a170a749c546978d2e435a684c3cf07aa2bd2683d0cb234934162f3963499ff1c041ad4cfb88023dc267cc05b09be047c65d4cd58c8600d420b4cbb813e03ca63dc659057238e425982b9228244cc133847e98d318fc12590c698bb015c11e8070984318646864c198e4a1c1a60ac5e9098d2cc608b94be964f00ac7358f5b05223cf2571c5e5260929de32982670d3d017e2b9805f22b9271632982670d39130e2f484c291930954a7c48af8cb20b0c46444a58b4a169c7b384a4914f4c1c721485b86420f3c592483b879e0f54571483183421774b2e88089017424c418907e8cdf201c2a78a7687030c841c044d7a0ca10b676a83f785ba40421c0c3cf0442399217dd27b101105ae0b583ab05f60e040b583f70cde135c2d886bf0b8a512c3c9878d07220cb4405883b02a6216c216480b8e8a202c38e815919763f2c7bc480b99aa585c593466f87ee17140b5944b05f619bc405888587562cda405cb5b0b9520161e78b7c8cdf47942e5c3910a910fde17d838107ee05aa2d4c6a3213914b616c8f9689af16a41d587930f1a16c426b852c8b530fdc2d886bf03421e4c3c683ab031e20ec2d48ce287ef) (ReplayFast.packedGroup 6 0x42e685c8c4aa5b322940748fa2a5a72e9c5fa8ba0864f057c1939320a59b38f4b5552b5aa0a2ab2953d1c120514a6e06885e5274d4a36905816122dd21ee9e082d0888314ac22095990ae51e2e80482d3206d1a7643d869c84fb1e2c13e83b8a507177493b436d84460db293ec49f21410db60b8836ca4f7175c2ed8cb4a4f3054c7a3453b8af61c4c29d52718e8a0f1c8524cdd99ba49aa27dcf3909f61d8c2a4526fa6d60ed292dc1d929012bf627b8afc942b08f450a52598c72552267dc3ff19f521f6017887c883318f420c4d0b811e342a77ac29d1de915a609294928ac715a42b15257848a5b42260c4f7098131a60168c6899ab127c66a4c198eaa3062926c11328e5492608d93c692ab00bc4aa524380c256da917c63f29792a160c08a84884f1624213434f80920d3a912c12524d9250e11c89429f2312547c8466d8c3219b25c2cde317093aee0c98eba86931dec1a44e458472391277ac08f25fd12060fc8480910f13cc443489b8cca226a706c5dd292d381e7068ef50206381a910d0cb2ced4856a6c82c69c2303fc708520f9daa0b7483251fba3da4b528f1ccf1109e30328c2c35306aa461239fc1530e7d477e2c19232a3a7595c40a51d1909e3122447c6ed111d46ee2be8c2aa3674c8444a519d899a0374b3d510d8bee1d948865197a66a53641654b01a24e15f4580489582ea07648f78894a1a705d40ec90d2a32340b41738ffea31715244f1884f143d40061bc9000964b1774592514d8eae163481094e48b0f45f491a87310b0e14ac2fc8757271258843c083ad030e44649024faf9f5e26ca870c70922993ebe7bb8660884f05942134f8b97a24bc4605479fa7423e2c8e0854f1f5d038607090e08b4f59349418f772316227c0a985a708264774b50879ea31702b4926964ca2f716cc0ce96a6a2c7013c23d515d85d240fa8a4c2e9202145062a48221171d449613d8bc0a22746bca2e9216a20f07ec2cb50fd82a61c248de50e9a2921b825c5cb8b28263982873c5b3245d01b62bc806c972b31341108b94a1cb0e342a447c98ea61f2286bc5e9242932ce659912496eb15cc8d58b74a173213c60450a98bae1c748e993f88a7750d429d507d8c9a397a83dc159115141e60ba81d923de073c2d981a50f721ed493182bd0275419e0b591828db71b6ca7e506183ba3e0a82cc5e10a164c12811d1c90da64942765cecb20c2408a820c4f720813d167a28f69048a3862424c03d10920332826c19f09f5367637c94b71b39410e0ca8f82a07b3f5c832823b202140ae00a8173277134f613d8d3c9d03477cb334bb98c4a2ee26e0d221270d364e1cc85489ae34f1407a4cdf8b7e073a66ec5b3039d336e8e385bd2889331e0ac94a49943535c34f4bb98c561bd2594c6dd25352b9e2298e84907349ac2d9883881db4efc0768024955b0604640488f81ba465a034c0e500d106060c08aac902f458c9c8459d84f60c0c74041818b3a06043a68cdf2a66223c66941818b3a06041c8854928fa205c66f418199a6060481e488f872243f440bc84f073a30020c0ccdd0f0e06842ce81db02ea060465a96ef07ca336c0ea857f108226cc1c880e921fa331c1e7885516b62b9c5dc8dc1180116760c08cb5102e16744d98b29194254cc4474ca1815a33745c3cd711c99167640b859d2a662ca4447d2c119a516760f28817030232d45948cdd0f0e4afc6699475111e4cac1c985130b39223e5948cdd19b61d3ca0a839d1a0120668e895c4902f2064a998b2919be334c98790fd2056205c91583a707562e1cb698cda9033060440c89b3196a02b4594910319b9206666f81e50342060465a85f9165217cc40c8cd30b1e51d41d586bf074e328466d85ad10c20e445c386a30b0257fc28985490d0a0884b698cc702de1d446c9888e903333741ea878710aa2ee41c88f8321fa0ef440c8c00989f00246275041815a176c24284c124b540be9b293b08b3b1524663859d19413ef63ab9021264939860d09688903b4acca04880689f7036c21b84fb1039120e2418c149bdb449487496369b9702ac7374ce19ab23a9a621c3d92b8a4d9499488ed100e237492b83248303466c24a818119a50ff683283fd212530e61c38b4698070f5c8494bcfa25642920c0c6611559031636e878d26b60f9c0ba87632cda17a406381d923de3b340c081d50df253042e180c48b3f3ef40c040c5982a132406281251b9510e62cf878b263205c421c888c8cc319846404b2d874a05aa575d2c1190d27861c583c68cc340f4330817503b60f940ea874d2dde337466d9469073a0202330ccb5207a0e441d58661073a2baa330c5e9013a402c33083bf205e26cc4f083fd291e2ee2330c82b013a0e9c1f983f90ec239842cb8dec86670f94a258c39244a05ec2e287630eba0ccc3ec94b70cc12bae5758c03119a2274596912726fa2f3a601cc4319c247946014b2d913a227c89391dd10122cb281ec3ab19be17444978cdaa077213c2a4502f83ca27826e5d1410595204e3a98812988b09ec6e54b2d988a4df4596502b8a924df45945029834259e2812c3d5201b227444f884d23824774192500b8bd20f0436e95ca9ffb0e947fbc16b270d3fc61cf8ace9fb346ec96e4b2ba0aa2be6142859695d72cb457c8b2b16b62baa7b5cf6b11993ef62e291829f5f227ca844f738182)) (q (ReplayFast.packedGroup 6 0xeac14483c9181e1d1414486e51a0250a45fb44a5a52612941d5818105121d141e4839118161c6c85244a5a52606040ac85c10bae07a43c293f911a614ec2a688dd11ca47ac40787c5079a1e849958ad509e22c7405886c709491e8656a8b368b834a4c2e081e926de34046068c0f07ae497a396c1590bae4fe429d8579194d17061c8903a8b334bb4a6d43cb86ce0f84144872d079616648e593410f424fcc4f885c08f43163491989ff0862364a2ccc3cb0b32178c3b8828901a2170659283c51d4d16662cc819f155a175c2e08be701564eb40d845c1833e49c22ccd1df079627fc2c192c50156204475385c11e3510c60cf924f205e201c2cc967887970a2421889410dca2e5459183cb27722fa21e5c28907960e643d08c8518e205640588f191e223a8a3d0d27b033e1e143d08f4b11ca203c60d8c1702b253b2591c2890796479c1448bd292834f4c0cf89411646277c9808a0296472f940cf8c1f196632124a0d3a7192510c614483cb086203ec93293d303ce2f9c64b8c6f22e202c46d7874527523a9478893b288630a241e5894105120f2c218858f22fe0a241e591fb084e2e247eb80ab1d4e12e406590a101322c8a5c4d3a714051cb61b38b890e592f4e0688b250dca3a8c5cacc930d8e31b25c4c399260925060688b251d4d1cb639683e090b7318420a8c6c8e5b250442d872d03ba079c5728b1113862e24585494190b60a241e58daf0e8a25047c04b25815602c44fb494183ba2b945888b132b062c2a42dc85b22e1239e71394552cbe44fa42dc1dd161d204614483c486cf0f841b38ce7192a0eac4084851851203ec05594e090233044a9992930e8a06040f4819f02b233b4428885b1b2e53b467a881111ce574a42dca1f27a6330a428c28901f602ac7758e6d1af653ca1b3cc1107c2216c6478289072231341909125079e0ecc428922b06ce0e9c5ca485b90b60eac42d8941030254cc3a2953319da0a241e490a4894b1294a764941a526216e58a81dd10b6472c62c932490b72c549508b2519310f8642d83ab07c1216e1f08bd323c60f845e9885b072257d44a083c118d5250667595f52bee250499890b898d7573484949419f1630221f0cbd310b62f8c6478c6b07c231fc0cf894087c30f8491a8153191e47440cf902f249e201c94f4c6b90b62f4c6458c8f0e9e2ebc1f08be3191a58bc46a937f2522176c63596b92d95323642d8c8f13fa500464543e197c632341f08c8b191e4bc48e843e187c2323a5e9c85b193654cc5e950eba42a4802817c3df21d52f4e5e9839917a6325481793a097cf2f9c93289dea5235714477889911da47040cf929125564d4a938d2b5192140be938819f205d49c664892910a9e583c8798c61072a5a6a910c52b244140be8178c6c97a732549388bd326522f2a5e9c19f17a6213c60d8941a6ca2502938d27117962f9c0b7963ea743324493289fea4e340ec64a4c9b90b6326c93883ab10b64a4c1c893a0a4231e143a7857b0e2648441d396dea74306040cf93a1277e541460553a1833e4e849788bd5283e505a9dfd32917ad49c6608885b19360eac42d8c9b10b6067c949818102b233b4a82943b19e9326e64d8be917d649c49dcd2f107322f2a938cbeb17d2067c5f392651bda277a64dcc9b073249c2980d3a11365307e6409301183d479e0f391e6a4e3325464993a71b5e49c29d6c553100d4ea664192651365489e34282fa9937489c64d53a7a6ca5b1264dcc9b23ca3092913cc93033e489c2a453a18e3a307e60f8bcc87c30f84998538b85ae3b529b5c84f183913466308c6d18f21e24268535da0220b7416982df1daa40fc9add4b721454b4e2028f82a507213c4fa4c0b909e31525e0d4092d89216e5e083ab1782216c9418c0b23a30e6460e4c0b991e213c5f14bc190b64a0c9ad8391178206046758c0b285a06044418c0497830e449ae8bc103424b4a675cceb23a2301a9aecc0520760f0462683210f0739743c1535b90b64a0c644534baa0a06029a3c84f13d54a0ea9991f1a5422c3a441d28511064a728f1cbc103420e449694b9f87922f148548745173e4292854d293175d302e6058c4d1eae33aa676c71d0e3633d2469c71d11a5321e57a884f1629216e42d8c87072232345f18c8f07ae4cc41cc8c8a990f321c1c88ae517d22fac1eb81dd07322f9c92f91711b5d321e1c88c8716262c541eb933107322c42643c1dd18b20e646438c970f120f5c9a388ed22164a748b88c84990f0e6462c8c8703ba0f5c85491711905321e0ee9331079a47c49354c59964a0e6464c4b259936077494188e511124a748b88c8690b7216c62c8b2519da312c5e883d726620eac6244ced964a213c6024b2599da302c6268321079e2c9438a83ab19d5316642d8be3183a213c647485ba64a152442d83ab23c5216e42d8c5907ae303c92f8713268531663a7934a90b7216c62c83ab18ad31665ec8c5925062394444929d2685216e608935b10b60eac67a485b8bba4d740c0871d0342216a9aec787079e48fc42696c4a6b71d449a5d34b26874a4c0c053318e2a497a992d32515ea2c544278ae4a64b0fac41c5305a0762f92981d40b1c854c065f2871d1901497e2ee925e8fd307a47c1474ba1461fa476a46d78e121c4c94a8aac8a1b17a428693050dae1d2a97fd05b066e3f0297cc5351559) (q (ReplayFast.packedGroup 6 0x112c2c2807100a6015402b8ed5202246348f08b30a64b03ec28195e3264a1b2a9f4cfd70c8a390c0168dd51bb2113c24c89551fd2218c11c8939047a209c80882090ce2158cab0823306e2019c9f49442a84f0b64851941985ae0b4c76a901104a653e2a0bc0b30a0602ea998c0290ff61fc499880b2a82b00a47528775216531767eb8ea71c8600a432b840d0896463c62e810b212e3e2c232863f2139463e7eb8291270a40fa62ecea719da3f5c01480b30ff2208c3f78c69213a463c76a918d18ba40428c7d385207e3f5c75396d505e208e411e90a32022454c335937503f23b7c7a9918ea27702443578f1d0d9600c489d5413847e53eca5c89faa813390c014844b1fae0a74a0490650212091c42588270ff600163f880b3000a01c2a04cfd7053a390c014844b128217f4a04909708ca427449c8c69104e1fec7528ed50ad2521485154099fae0a743228e43005237546ec810b093a44e405e90a30ff2208c8638239127208f432891530cd640442b187792231500681f94011daa047ca02d4931021500616e82d920224dac85153cda77240fa07fc44b224a190c66a829b226e218c9e58ebd01fe22fc84b80911daa4f3481f53fd8cb20ae471c53f9854244229f0d22f0492209c41487fb10ae45a46c28ed52146047ca4953cb806a043424d93cb01794f760809300870737546ec82eb20220bbc12c914f1ace424c1c191aaa7a315a4a938dc29d7b00d475e8416a79b11cc67c909d24b2428a9e3c24d11661fbc6c280712166428c02b8ed524464042209c44b1c86042489b90a1082611ec9dfd3b9126e40fa9dcc2d320220b5c3388255275b453c76a5137806a0a6c24f8cd5226e02f28c9cea720ca042401a8fd720aa091c10280e7104e0014a9d502f857233b472184130896425c23d93a904ce30ec32395e52b361ccc8524f8b928217f47c5909d18d2209c3fd8ea51daa15a4a538f83214640fc26e902e9f1733b44a085fd1baa37643269385207e3e2c05987f91046534c11c823d2022464c33885630ef2511a7c5c0fb01fa148476a84df231a3e2a9d4c10b093653729d3cfd71c8600d424f8cd5053a3fa44328939047a1ff48088ea5231a3b529d0c11f01154dfe22684168d433f5c3258035040a48bc104823904764274808864d2a9e19c435083710ef6510a957cea7006a41944a085fd1fae41549bf88270ff645a476a93a1255e425a9d0c10d249202f29bfc205245e08e411d909d2022193491d536f826a3e0a9b5c2532a494bae335826d25d506d6753802920ca04247eb9055048e192c0da80bc860f425c0148109128217f414d8643093e02f43fc87fd226a23042b78307213a428c28e84df1daa0b7417090112966424a998c00525dd2f3e78e8bcf1fad4c96357903e88a3093416c903f0d6e114431e8d85116222d441087f1245e5b547eb8ed5055a46025e7c369040e0cd45e783f0a60b56c45045301889a4c0289cc0bd22725522981c1370a494c0624d863d29b933b6048808f19da40fa976c5fd0a4a425c085849d14114ad632b9362a557114c227909d0696425294fc2d725233b5493ec1151f0549c60998f82a4bf0b948515249893a126c8509359212948560938f82a423133c5545201893a2a828fdc6e30d6e165a097c12f1f05479e17890a2a3c704e47c151df902240fa8e8d249227f0b8c8495125893a127c84b90b988ce425281dd03f205f0bbc8494f91857224e27c5cfa121453e067218fd7127208f43268e5f20213d2e8518cf91da93c6e81f826504b20b3c80893071e330ba476a4ea5811e03f40594e7d85e63b52736c371288539368a190949b87452476a4c4d84ca099c6264d97848a4272676d4a71da933ae26f911699bb13747c14cc1819a02642734cb39b864c7a64dc2df2021326654783d314d9325e8088c8d85ee428a62cc3cf14d931361b2909c9887178cae54c1f854e28ba605d09524fa3a9a5f4c17519b92f9e11c827104de098c12b909d1c863f5c808863f29a652e4a7d4bd385b240fa4fccbd301b2037c4fc4bd39386037458448a7821a041c08788a6945f0bc481f4a2d848608ec120909d26063f5a515ca2d145610545174b9589ba3b525c4c2f11da92c8e1488ea6963b549c808474b85a60b5c16c874a95ab1adc9e180d581aa0a1a508c3d7151d28364d580db1505281eac2903e92832a243f48ab091cf096c80848d398e60f6458348a79daa229c753485194aa2a843638aba90230b64851480f992e01ec58947c7a39e2eacae28ada8f43393441887a1100e1c4c9b28b108f43320c6218b0a8e5b270c0568b068c1739ac2cb45c185120c621f0c2411f4d0f2e14488e686cf0ff47c141c187960eac1e5839103820d9c1f08d9919d512960a985428863088473e43cb83822f8c1b383e107960e649b543cb9b32322a0e0c36707c20f2ca9984a5075610c40e09293030249ec2e0854b181e484460645c183d2170442889e68b8307a414486e517ee278c29dc6c71f2107060f4858f13da4bdc9e98431033e30345f889e317fa16040e085ca886307a40cf84312526060429d854b0e5a33046cb8cee8a7706040ac828901a249ec3a2885119ae3acc05893370a762832218d3d30b8210c450e45c183d2163c2f0860b09e227b497b93d30f0a10c450387c7142110c621885ca894b54cc94985c1094a) (ReplayFast.packedGroup 6 0x147481f82d92146481426f82551b85046632c81f71cc61b9a073ca5109ea294a05fd065000a242481f8093058a011c0c1938a800b41947218dd51bb23f5c12380bf01f6039c2258005212e0464753905523264cc484a8827245e4fec1b4909d0c920cd4234845b214a232c1f893150ae60dd4b0441199c8602fc073800508963f5c8328119213a11ec024820105124aec2cb4201848e00b422f8c6882330014832809312822be42258fd7048e00b46ea8dd90ac6046484a840d08be534c1008649066a429446583f103fa1c041a4877b0d22436ca68445f904e1fc4948411981f64d8a002c44b01f641947eb8247005a024c08c8ea720aa464c84a8465213a18fc91793c7104e1fe40024119a0ca3f5c123802d02323b5485987ed0fe6208442b845f213a18fc6348d8505124c142cb445fa0ca3f5c123834f24ae4254144820481cf02fc72180e7212e117c82a8ea701f641947eb824708de4cc4230446f81f6091c016894109fe02f43fd8461906e0c2222fc0e7060f425c72192ab1525039e05f8e4320ca3f5c016809301ce3a9c82a8307213a12649174307812602fc07390551d4e390c8328fd7048e00b43268499040a42549e09195001a2f3a073c0fb1c8641947eb8247256a046484a8ed500aa0c1c84e8365264a0a240734307a0ca495c15984e6817f390c8328307017e3a9a183d0651c86024c4a080d105120c1c225845f212e229c4db445f9fae41942fe8461213a36b46344307a0ca390c4a0846f212e229c95589ac813704847c14093a142026c75384e920860c1c8f1887d01363a9c7218029060e428451f844b08be3b5407e88f7135e127c84a8465213a22c411c913322960a241508357068e3a9481f8f1d20fe1fd40a38092916318e407e80291346093c742901088bf21f47218307128217f42b490a308be427445882452022490c89e903a91630c1c4a085fd0ad2428c22f909d214218e451f844b10fa026c7538d851162217466a90950cbe013c54d828904c6086254dc307128217f42b4887d14aa291c150824f1f5928fe4a0846f8bfa149222fc87d1c860c1c04d8ea7214225046ea8dd904ce4bb422f846f1f06285c0c487790ed521f604d8ea71c860c1c850894110fa478c976487d860e026c75390a1089650249d39094860f026c75390a1060e13a6900909686ff0b7476a430786fe0c1c9b78e42860f13c41bf80fb01363a9c8509065053613a4183844b226e4254232909d049a048e09194151da90c1e04d8ea721420c1c72644e99d4e00a4850906505363f5c12389fb0933209c3fd8ea51daa048e0918f8286ff419404d8ea721420dfc84b88a7093a26ba1bfc37f1c86419404d8ea7214225042fe849905a238b484a80ff0a4912661bf8e4301363a9c8509065053625042fe8a51224a14921bfc09b1d4e04be83280bf821226da04dd0a1128202fc04d8131022e04a484b8ed51c8604bc48482b7294640fc84e845305d240441279133212a11ec24c8a90825f390c7eb915705120a4c81f80992252034c851804910fa425204dc0bf214225042fe80d1054a0adc81f8fd700e64c1c01e8f1b019a212404d812f212e0dfc274909d047e2c749f444e9a12e25045d48463212a13a424c8a9b09fa26ba1bfc9a30a0628fa097c37f1ac101ce06882b71fae0a242fe8e4322ae00b484b85211096209c3f8812f1daa0154292844b00e504be0688289056e3f5c425882910ae1914152903f0ad2428c17585252022112c8c68d85213902fe05f9215017e4c1c76a803d1982419205fd065017e2424023903f253e04ba9d1c8c90d6920464089064825f4e8c06640bf9c8641948508fd7005a091c14c884b104e218c3f89429025e419405f844b252342cc94854299c8642848328fd70532091c42588270fe2218c01689410bfa03441648099019a012484a8955212e50a485194930a4a3b5422590b2a853390c14c8247109620a442b864505be0b948088ed5285242741b28d84a853097c53953e9a3ce3b5235ac2d32021033e832803d02561ad4aea80cf207e4e8e04a938a8d6b17f409582b3207e0b6485194932715158e32690970dc64dd435a93a30ac54d8e12380e700aa4a42992cfd70c7e390c02a9065048e00b484a83652166039c3f9859710ae3614982d1472145495e32686e326ea1adc8fdca2f2145459e1bb90929b5b18fc123802d104e20a43f888572166361476a949321453276ac58ed488c33f5c832864d08c20a248fd4461869e425432585fd0a4a112c123802d29a6209c3f890b31daa524c85182d9050a40fa1bfc239025200f46ea8dd9193a427411f9011031601740cc808b2c4a11841bf85729ac300f409495e3207e0a4c3228c9d213a4c0c2258467212a4f4410290a31052215c6c24c9d88e64c0a01cc41700723c725dbc03d025636b25dac4991fd1282698287cf8a0632722b1cbb509ea2eda1a5cd61141102fe83290a1212e4aac4aa90b3212a3b541a58f83213a045405f45219fae390c6ea8dd9047224e411e90110a42149433887cf0ac610f492b8572a2af3f5c7218dd51bb213c49f490950092455c11c8939047a0d2c234845b20225644338856322ce495e1bf95fea2af012427886451c8600b4425882710521fc44608857264a455c30c8651213a114c92b80712022014c5f38232a2af0124721936322ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4964320909d217a4292100c29b0d5e4ee469a909c819f125414d80cf2146063484e824d0401081e16e94b71da90806a5b94c31da906363358ceb025f3b541fb866b0ca64c4c12a90f70d3d033eaa482df24b2190c3209011213a4254852867104aa013c23287972b9e1ce49cc4093a142021c8328093051250bc8a38e43031a425c0878005092a428c09791330472033c84e863908a6361445a887f0a0e06d69b68ed4831b001425a9305025f42543218e43000a1254097909d049a05f61b2856f122e3612097d567019f095464d409394aa41947218093212e043c00280c7136d024e85080871c8641940028495096a425432180cf0126427412683652a4215ba049d0652142024c851956704aa404408cd14701a70b4c81f40cf800a12d484a8643010e390c24a82ab207e1abc067909d22b615ba067c087055640fc00280c720ca390c04990a30ca6033c06982391776454c1cf89aa81a7021c83289a304aa1ad2067d065010e390c08193a31da9024e25a90950c861254aa488bd226a0b7c2b79011213a19c412a9567055640fc16b93ac810f390c8328005092a37546ec8fd7005a091c04380931d4e41540da8109212a02f420686570ff2208c91794d306d2427432490a501a6033c85186b1242619ac3d38119207e0b4c808874b03f235fc8ba872f26464464b1e41199baa442430a842c819f0b64067903e81a70cd42069065012657e416386dd019e428c33586db0e020fc43bd91a0819f0b9458b8ed4812741947eb8247005a125425c84bd212e4254325844f1fd2105c144859710ca1fcc8598c9c810f001424a906521423f5c32282991c8600b412394231052230436586a70d5e389481f40438d6a40fa002c093000a010c9fe8043012600140438ea719da3f5c067909701a604bc08c909d02fa0a4481f94a71daa04049ee90950cae4dd485184ed099e49c44d8417d825e295208cc0cf212e034c2258fd70086024c00280871d4e33b43268ba9270a425481f8291023104be067909701a6112c7eb8093000a010c0438ea7006633b44a08dd51bb20a241539417207e1fe44118119212a2ea4235909d0c7e4fec11c823f2022549c85182f11daa453c0c591aa8233192c24d8ebc81a7024c0028043010e3a9c9248aa0819f00140218137136e010c0498fd7019e1b9400289410bfa4c0c2339095010e3a9c0698291015e40fc9c286552532429465a8f830a6a063478e40d394aa033e00289410bfa010c049930308e20a9c81f93d121460e0c5c44087857e089a021c0050126419402186590082046484b88a7019e034c10c8087136d034e0218005012641941569427207d033e0698ea70232425c067909d008600148a19249212a11345484119800a010c02080930cb24194097937504320464851412f800a010c0499065128217f415694008247086408cc2531935033e1a48043a0ca001404989411baa37647eb80cf212e034c75390550066046484a840d1752195ca809359008642742c2844b08ba18fc9178249290a209c41490a30ff6215c3589169282e53ec3448ed5011a404433181f9272618d43af817c82333f5c01988a7000a024c325849b279602f422587f910461a82069d065000a4c1c76a8093050a139a067cfd720ca001404989410bfa033c75390550066034c2258473213a18fc9f040d39282001404980cf26b24abc84a40bfa07e47447c140058126390c00280bf0cb20ae49ba90a301a63a9c0919097081e08048179095270644cc2c28267049e11fc808843f05d6046435b903e824700148f18123136e024c00280bf01a63a9c0578aa08247001405f809305722952073c79904ce29dc61d89c5043244cc22583350ed21ccc0259095214a1c8c78e40d38cb20ae49ba8909008e22b481f8e21049e166c76a40bf800a390c04989411fae039c84b80d31d4e33b405f909d0246112c62e90950c964ea205fce4301ce425c0698ea7021600140498ced1fae4c0405f90950cae463a091c64d1cbe4e145049011207e0bac851920d061a4812069c0e7000a024c15f80d1022e3b54091812f08f6012432b80d326ea02648fd412f9daa425c049920d214613b49084123860e039e7218fd7005a001404980b31d4e039c2258c5d212a192c7c582890522463ca36903f0caa1934a5390a5213a24e476a96d50fda1fcc410885d10ae1eb41038419066a1c6ca218f1d0d1643241b886672021039e00289410bfa478c29240bf805a54fc63440b382620afc06840059c86024c4a09065000a02fc7538123212e0804097909d08f6093420693830b0a478423f843f0166046407386b71c6102ce100844b021200a404980b30ff21fbc000412f9c8602fc753812301264194097813f06ea104cac58e30882729541bace43000a02fc7538123212e080483280930cb207dc1568413207e4254206938305b2428c33592b11cba436a100d143212a126c2278a908247390c83280bf1d4e0014049820108960d2484e824d06ea24dc73c812286eb390c8328005017e3a9c084820106924274126844b01260dd44d288bb1c610dd604989410bfa0a241569415207e501476a434981264efc83242019c86419405f8ea7021200a404980050cb2450c84a8201213a0d9431e93c70ff202cc9ba8451214502ce14482ad0166024481f4201a0ca024c4a085fd126e) (ReplayFast.packedGroup 6 0x4294091d07f22b21bf49fb4087a146000c08980050006428c85080871c86417c808811904e6047402d8cbb09aa022c9a8960707560c6a08dc129007a446a043d0a3010e3a9c091811b2021048e00182f705ea3b5466e909282373f5c0018dd51bb2463412d86711daa08ccab0808f01fa019c0328d690eb6193c7364087a146000c0438113a07e3eb4078d18d1711021e00182a5010e02fe80882f70369021e0018039a31a096c76a956106ee0be48494003a0ca02fc01c8003010e044c32c8041055a44240784113a83240fa05fc00316563f5c8328201213a092405f90970006001424a81128073000c0439065214600e41448b2b008219640914039a0ca428c5e9803900060ab452a4039817e425c0019065000a12547eb8039213a0924089c3691d4e12f4067ce97212900e683280391daa05141fb4039a0ca428c64d8039010d02fe001808720ca001425c80bf0082196408982891c6208641299011019e089a08cc2f71da9044e00180bf010e001425c8ea70966425425b9065092a033c8518375213a18f4089903f01223af4225936b20220b7476a811f09be148c935926c8227021c05f80cf2146000c32c804120ca0ab467c80f184323b5412983f6819f000c05f8659010e010483282d9207e0ab409140bf8006001425c8ea70966425401a808720ca12547eb90550c9602fc3fc8823226a40cc35040bf817e428c00180050972415475384b3212a00d40439065092a45a405d8ed5012233e481f40bf8006001425c90551fae3a9c2599095006a021c8328495019e427405f922e819f000c00284b920aa3a9c2599095006a021c832849508e61a8405fc8270ff645a405d8ed5012202fa01cc26114e5000e0439065000a12548508119030a4274067909700723a9c14d810d0006428c9b5901105ba3b544db80b982363e0a001c63924b244e445f80030ff602e201cd0650232021c1c180cf20ca046404390a300720a24a1780f1193503fe9268ed481e3428c84b800504a623c40974039a142428c067840f030a419484e8087023201040fb800502b60254089805b004a326c02d90a3008212546ea8dd904a6022c22584d50b2605cc01c80f12c4a4254193914a819f419408c808701fe428c9b580cf202103fe8508005010e04640c283491d4e03fc832829b213a125492c88bf0ff6326c0208005092a0174129841301163b5407d808f017103fe043906501fe42e21a4c495096a0d248328383a6d64044169903f0556451a1a4d095213a41948518c9b02560104850805d04a6022c225803905125194a1740398c72496445e9135032200e20c2c3490232021ca05826d0ca601040028dd51bb20e0c262903108da1a7c351866d030a314a1c1d065010e04641368653008211cc1c1901106fe104e02d93a0870711cc91d437588e64baa1a4d0650232021caad82ab207e09b4aa286b4823342848328005092a3f5c14c8119212e080484e83491d4e0da6086803322f248ba1a4d0650692404416d8c6b15110d267eb9065040204648508087000a4d4414c834906d20b2452a43698d7a52348a34349810e0174832909d04920a6400284952146056c44d8113089609740454201a0ca05149ae415ba146425c002812f9daa3fec9084119a14241947eb8299000a125408c8ea705a200cc0979011028a4274124922f2916209c35486af0ff6428c81f80bb011a44a2097c03320ca0a643228087000a125411d9423104e20a43fd88c105a604ba0a2cf5d010d04be8b495491e9640fa08cd0a120ca3f5c14c8645010e001424a8dd31bae12d484a803b0126427412494231e7a209441485331006230442b86130d9e1b2c34387990baa1aac35687690e2658ec85288dd11ca1d144498889066a57cc0a2815a81273f5c01d90a120ca0a643228093202208eca1188291182552485180cf81a633e41bf409380ba09845db4087a0ca001424a8e43010e024c0678289025e425c08782011d4e38c435b8119213a0934229830723023b52183c029011e5b543ba80b48233390c0029065010e024c0678289025e425c1008e3102324044162c2df044f428c884837e8403043c24a84bd115a425411c8e71128a4272097c289000a125425984b9212a3a9c718802f021204bc85191091daa023c05a87f9226a15bc84e820107ed04be00284b91d4e12cc84a8451213a326c08cc67104aa5acc8a240cf8126021c7219065000a12540679097021e04647538029017a1fe43f7812f213a09342298000825f021c832812f2799080633586b111920954902818da1ee1bd2097c093000a021c8328e43019e04640c682ad221204ba0c6d06521462f4c85190651c86425c08782ad2b163b5409f8ffb099e275a08cce43019e425c00284bd058a22b484a844f023211ec527411984aa404416f81192145033e0028495096612e484a8ea7005e042405e87f9226a15bc84e80cf20220b7c851818d2799033e259909503ee125433882552406467c2258509082e229432393b9214a40fc35b8729097d024e0438e4320ca001424a90a101263a9c014829b021202f43fc87fd11661fbc4608201207e033c84b84c5009e184c1138307213a18e412694ba860f3a9c14d8029000a125408480bd0ffa23043fc87ef040240fc183901100ae090403743078d7a19ac12a96b3050d089e85090a32a92)) (q (ReplayFast.packedGroup 6 0xa8418b40bb826e137c9128fd506360f940794059800a000c04390a10076427401b8ea70c7200a402c90110176425c0858ae6817701648088003010e023405d8ed505d240fc15092c28177000c0438005214200ec84e80371d4e00a404684951baa37649128fd527f240fc0f787f9226a15bc1739095212612a425881cb0fa2171a02cc0050006021c850803b213a00dc7538029011a18e424a824f017e53e489e82891daa40fc75286af00b21ff2046c03b213a021c0018fd7011a24e411f8b1c811b00140018087214200ec84e80371d4e00cc14e849513f6209c3fd8145017640fc04686f8806f18e424a8173207e07cc35780371fae011c15b80ff0472579c10a9133214a4254204812f1c86549c8088667024504be122901123120d1c40540ff806e3f5c15b8173207e04bc721952720220ba407f412f806e3f5c15b8047092a02fc8088173207e0ba47108ed4817f01ac33b824f046644cc029909506ca15bc01788650fe604bc038403782e640fc3578495052602f47219527202208fc0b9903f05261abc31c86cb117a208ca11803702b502f631c8495291231a202cc8c10d9500ee85080870006001433580bf202206d475380bd007629dc1008003010e08e432981f1207e19ac53b844b138a001424a8dd51bb200a40f787f90ef244d466a82e9212a3b54173914b2232424c1cf838d039a0fa201dc0bd0472000c04380bf202206d47eb823d1c8600ec81f82cf05d23b5408e8316807702fc80880bd1fae08f472180050006021c0da8ea70066428414e82390cd6125488b81571daa43dc02c808f0d3e02ec32887f9007642520abd117091246a408e805b19d6027c18d80ef098e10149b040bd800a000c04380bf202206d4753866b214202f47eb865304ce29dc0f8903f02ae0806721837508da13120abc005092a015c01481570ff207ba0f8c2a10d7a39920f7c091052a02ea0abc44b226a1fbc66a92ef212a119484b40bd800a000c04380bf202206d4753866b2142125414e803313f6209c3fd8145017a02ec81f808f222e3b5426f8ae3212e131408590311c8500ee01d8156836b05cc81f8f1902e640fc0c2cf8309ba05f6173909282e71af445b40bf810e19ac00180051baa376412d8d870466019c032875b0c3642c437a8763091253145ba85951269021e00190a3010e02fc80882f71daa529c7d640cf8cca390c24a84bd212a0d9431e951d0add02fe067909d0006021c05f93fd0572001424a824f115a44cc753909506ca33b431e94dd025f03ec18b40bf810e000c0028fd7017e033c84e812f202205f476a94a7207e0a4475384b9097a05cc84b909510c6113445a94fa82fb04bc64b41738c7e125425c84bd212e425401d937e825f428c067909d0cca3f5c31f80bf010e000c002849502e640fc1488ea7097212f484b90950076113420b8863116a0bc43448ed5025e24e20b9c087118a000a078d09d000a1254721893901fa0c1c22983650966425a067c0870006033c7d68003010e033c80890a3294e0462067d0a3231a3b544628a2e817f3f5c0438005092a03c484e863f017e40fc0b99011047e033c753814528c24fea067c495097212f4067909682e7021c0b98e432146000c12c82f11daa0bbc8b38d6682e7001424a8c69104e1fec43181450ade05f205fcfd701e202fc04390a30006529c76a8173176505f684a84bd1d4d05ce7eb909d0c7e001424a8dd51bb20a148a28ea70026023401980bb0ff2208c8638239127208cc117811b8cf20df40cc8b7481e3046c81f8fad000603c4851411b8006021c85194a71daa046c82f8bb282af44d441181ef0812192c20d87e10412055c0adc1911e39046e0438fd7017e000ca538ed52146390c08d823d118a404208dcb4105ee239a05fc0872146000c002849505120afc1538ea7207e05143fc882305e23eb41778ed52126463484e863f18d24fec7218239023a45ca043d0a30006001424a90a10d52021c14480bf023640fc0f9829505263a9c7eb94a32c320994a888e39213a429489986370cca4254204812282370a2408d8e39227a186c80891810231048ea2d834702463c7208dd0a11fae0a7408d8ea6817f021c14490a321421aa40018005092a390c0ad80bf207e07cc14a8ea7008e528c84e86390cca05cc84a8365022600bc55282392bce085485283470dfa41fa0b9d133049e3e8205fc003227a02fa0add0a1010e3f5c149903f053a0a2467041139c8605f484a4087a14642840018005092a021c84e9259117a44d4089815b1c8605cc7d68265277a0a8432e865f214a42548ac945b1e3905ce02082651baa376489e805d207e0bc476a811d229e022c69d81790b2646aa0adc1132146001424a9259117e1fec45e9135000615bc84a815b20220bdc7d68ed505424db20adc003000a1254127913d226640fc15b8ea7012200a405d4113a146001424a9259117e1fec45e882300063f5c6348e43022640fc1788ed5028a3a9c0978fa0828b00cc8b6412f84b2016c59884d527bd044e002849524b222f44118fd718d2390c0018113202208fc4fd82f71d4e3b54152924c82273f5c6348e43000609648d38d3b116e3a9c019967f06e206441f84087a142021c00190a3000a125408982670ca61aa489e82a12022086491b913303e219a402590951e3a10243218359068e) (ReplayFast.packedGroup 6 0xf631c914701a2446c8518495009200f4089406fa0220bfc1738366806f4044850803720ca01bc753829b175e0234166406fa08601bc01b90652022000413b820905560b1201bc00104de00047218263006e3a9c037909d0006428400082391fae0a744fd8baf10520c3416788c103e63b54a5b90a324b206d605689fe806f01bc84e90a1000206d40948265007a446c7eb903f05262ebc78d80371f5906d68088261056e011c71081b484c342748088fd704c240fc0b982a521460bdc76a81170631098672182930d5e0ba45d78be7017a3b5418694df06c9081e273906480df08cc83280012022428411c82071d4e0a6c5d782d104da390c02b8109005201ba119c2710001081e832901105ba3b54103820924fa0462104c0d320c9081e850901120ca0b7476a8fd705322ebc16494b704e5080684983451f0507ce4fd88270fe21fec14e802d1a16023c84b41b59daa06d4646411981320aac9ff40e78afa395205cc5c701421be2047c08f01fa5b5405b844b092a1492049c78d2931001601695571095000608c90a120224194000909d04860014049804101ce2d040f98ea7059a02e416e8ed519f2104c851844b224a226a05cd06504863a9c84b810d05ba274405c8ed483e7419484e82431682080404940e782324044000909d000a4194850809300820a24a17829b04324f5c7534093a0ca090c8508fd705322d04164808d85ba0b7c9ad8ed4800b41941218667000a02345a082df2146081c12182a0811b41948508289285e0a6c75393d72ac9001672190a10c7241947eb8209053200b400290968003046480890650466039c0008e43011a502c1cf8b6c811b000472190a120ca07cc1198b411fae0b44046909708e604ac1a78849212a1254049408d83e60984225846d176a4252000d065046642841338001212e0b7c85181cb0896119484a82bf1d4e042404693eb19a90afe0f98233054308045a04001846607cc08782df0612428c41a81cb0fde112c0004267a14241940f9823316823f5c16482671096112c413886305be428c33591550ca242544aa909719d60dfa073d0a120ca07cc1198dd91baa1a8c22580e71c86581c2368475212e42545da8fd703161daa073c6a30896428483281f304662d0413380e704e70b7c851426780ae41948508fd7059200b442588270fe20b7c03890b32146043c76a866b19d6425a119c23b04823f5c7218653276a582c1198f1d214a1a8c2368475212a151497c4207840e0b32130d3df06fd08ce1d28a2c80df0c2441a87ef00dd082672190a10c7241947eb8299005a31a45a0883310520b4408188571daa1a247fc836484030aac06941f385120a6c14c8ea72ace3f5a090c0412b9d046608c90a11d4e04840f9820904023f5a104c29d16820c3c5b6420196da3a9c850830f04022d02046c057011907ce18d81f1880a2b32090d01103e608f41228fd7213a194c7c1820902423b5417b90a303e24572113c40506350826969831a840b285c7c14201852a55a481f41f3a086390a0f7c5b11171075e2d8935e839b16cc9cd417d82ea075a08cc17d02e640448518119054a0c5a0bec17d202240fc08b8f1882fb404481f917302f9046608b811880cb01943ad41cb8ca645520c6c129007a56d20c2c231045e1864004821882b708bc11880131b99055e35e911725520a1a0a2c5131941035605180d4825f0e7c10a412396da0c144ff40f18c4a107a073c65322a502fe66884ca81773b0c76883371d6902d62b385bd0fa902360148070810f07745f440598532426201dc305136d00be32294891095001608788328007000c043803b0d6201649fe82b90cb2390c370808d213a001411c8245043240440049516800b000c043803b00b20ae432c86b10dc2023484e93fd1c86001424a802f1d4e33b401480bf2022015c05d84b3212e042c22980b50eea01c205dc005092a000c043803b00b20ae49fe8e430cb21ac4370808d213a02fc808802f1d4e33b4ac2903f05fe42541b2863d29ba0b9c07d83670631023633580e6805f4ff47218495097a528c4569095213a093c626802f0ade399c8084059810e000c01d80051baa37647eb8059047201ac7219527202208fc84e864d0abe4814ac384750ef2062c2b9406b9fae1ac4035823d12723e04808866b231a063202ccfd70076021c0018005092a0164721808d207e02ec7538033052205143fc8823218e081431f9095213a09cc23692048177549c8088f19057e4932046c03b2b0a000a02cc00300d60164808808d207e0ba40c28ed4811b00ec0438003000a37546ec81fb054e529c1429145225a3b54753801f014203c4326866b21ba484a02cc06b010e00ec00180050cee43bc2448059298a095c1194059800600ec043867721de001425c92230a123a9c76a907d01e100ee0438003000a1254850803b213a18e401b8ea7011a016411c81231c8602ec262865f22664ef4b058289227640fa05dc0870006048c72195272022023402c82390175048e02c8239011a000c043803b213a091480894f9227a462476a80ffa07e022e176909280b302340028003010e428401d909d006e18e424a80591c86549c13280412022199c07f84c50cbe44cc9de8289207e1abc17486cb1daa22f408e805b1166022c225868881ff549c8088265017704dc05d8ed522ba))) (q (q (ReplayFast.packedGroup 6 0xe2ea87130af621ba000c03d0002000c021809b06350006001803d00860c54721806b212e01bc84e8453007a3b5402480550006000414482b91fae24e46348d79005901be01e800300860c54000864d1daa37646ea82a7207e02f48a4406b9c8600f476a80490006010c000806b00de0c747c889cc80d7390c01e80011daa0124001804300d6428c0378c1f063901be8f1803c80d7000c01e80431c8600040f9831d139a0ae40358520800700f40218e43000201bc07d80491daa023400190972b56042c23d8ea7097a537a001c08d213a00f40008e4300de012476a94a7207e03ec021800300e23a9c05580ad175e3e0c15c84dd1fae424c634882710c615bc84a84b329260bbc851408d84e200f2024c049000101be037803d0086026c4ff406f807a01bc12b901080df3b54133803d807a41940218e43011a01bc01e808f14e64042047c03d20ca010c721824116d901be01e90650086390c037808da13a09345b6406f807a000432684d71baa376405e403da0ca010c721800100de00f407d8109021e3a9c84b8f831b460d1489f90a2807b01bc11c90651c86000401e909d049e0234832803d213a08e472182511fae165c089408d800200f4832804300de404413b82df21460a6c5d782d3055a40fa01ec06f0002023412a8b1720ca010c81f8f6305aa00f4849408d8002023403790651bb2375480882df214619ac169903f222e13942718d7f05b6424c2b68204811b01bc000808d2446428c832804305c60802046c06f20ca0004808808d04ee096c069408da0220004037827320c901be83280431c86000476a810300de4274046909708a632244ff8c61027e11ec25e843318da10f4adf408da0ca3b5492f84d700de42748328e431daa08e46ea8001040e4c9c9898285017e13647538289055a00a47eb82e1245e424c413837702361fec3f8931f096e023cb6a80090a224f041b2406fa41e097c808404380860bfc03780010166561481f80cf29f2023485140cf8002010cac2903f1daa479c059806f00021ac46ef820901fd02ce03782570085012608280fd212e01c47534043a0ca01bc72180030002010c84e824d01660124a7c826521462e3c2e881e513a204240878ea7212e180c06788ad27e608cc7fc889f26f203e47eb8289089642548858b9704064a7492e40b3a0ca390c021909d049a01bc00080490166428c136909708a60b6481f958b04b60a141448fd7290a3a9a136c00100de012405990a320ca390c021909d049a09b407d81091d4e033c7fc82330b264de2136d065000202cc851824d05b240fc127d58b04b60a240898fd681670e3c9c94049a0ca3b5492f90651daa01bc00086b10cee0b8416b86f30166424a021c06f0086428c024906500022c5c5e94049a146012476a40439bb23754000825f008502ce81f83e31965010e3268043049d01c625c80b2805b000497780711d4e00b44568fd680df09b41508001294e01bc81f42a184da4044832800105a62c5c81f429b851244242cb427384e61ac426f936884db404426b8ed504cf0004ac2915c84cb1f9420342618ec64cfa12dc2ad2b15094e1a58a1a849f555400c8671233e193434f859103f21ac492a94ff2452231a119c4b90a49082633b91611b0d07ce358866b1a7248120c5c52f0f26046c3eb417399222c3ca358be4829b327c6518cb909e63322098cd7b0351046e2fc87d10171045e0a6832a822b4b3c38390da822718fc016883280e70034195402f8db2408a000c02f0002094400080731bbe000401780732146044c76a914f0c4639da089d13d00930b9483240398d7a3892017c02f074e00e2017cfd7214200bc832829900e62ebc16880990df200bc7eb90a120ca0a645d782d10002428c17182e521263b5401ec0491f0500e6017906500e600046ef90a305c60b9484987e51da900be7eb8073000200e40178677007a0c2c05f91a8807b4284039802f02e63a9c14e800104b2390c11c8baf061a52dc0f98ed4805f000412d909d047201cc85090a30d5200f4017830b0622044a01ec00104b6427485090a30d520964721823900e6322401e8ea7053a522ca428baf092a112c18692ec807b428c152803d225a045c0988ed5212e13ac2678c78807300040398ddf25a600e2089c03d01170a74753403996da00048518dd91baa00e449c9547023634ea039c001011609440394049822a0122039c001214240fc357807301163f5c149802f1022081c1c793931da900be11c800304b20c2c1888e4313b200bc24a91fe80bb01740c583910332589205ec0432ac1023656682ef07f901ce81f8001011601cc127825320ca50bc7218baf040e0b3476a88112432425c087927d13fd01ce04590a1207e1abc0008fd705262ebc16782c904b60964186909d1c86322405e8072811740fc000808b20ca0234a7c938a811b022c8ef9064811740fc000808d29f23b5476f808a811b40fc8518f8305de0bc45ca909280cf359c032cd871cf63b2a024c06103925812021c6712a86019c032403780123ba2000d01100024194046800100864192000c037202242840008233213a01bc81f823906160c4401e8ea705fe01247eb811327f2428c17a836682273b5417b92c321450126001829d13f6504c5de89d91052112c28280ad1182425c7c192590a460ff485184df1cf9) (ReplayFast.packedGroup 6 0x32d4389809a84073adc76983371d8906ae0d5800300da05ac10182a103d641a415685e30782069c8e584bb22221ed4a5686f50c32514a156c203054206ac001806d057241a40c0854b02d64c24a3e916b15422a4c51985491572340455482a78ea205bc48942a184064dcc156420380060a841538203055606ac0b5930928fa0ae45338abf146a479453c42b987e62b3a101c00303560a9c15692a104060d8c4c38a8a84070a9c1018a8a855b06ac1e342a7854206ac001816b151251f498482ab054e26ec4d389a1294226a2155c79907824dc2153c1ab000605ac544930928fa15243a882a72c4628dc4689342854f06ac53242a1851206ac150953307910a9613d8e8285430a240d583c484e71c6c54241ab800609cc8d6806d15120ef413981aa85370efc544427383d22a22132cf5f049f3d3c1698f70840b1e1c620402d823e021a001c02d0756000a02ac51b0dd100b602a85fd005a07020d5c6e510a23e5202aca8f0006015495083990355080e1cc8a6c811b38447054055878e00b61d28003805a17f40e0839d192200b402a85fd0382000c1df85e3011a1dc4502408d8bfa00b40e0800307861e640464003805a000c038c5fd007b0e740e04003992a01c401e90690302000c016803d0bfa07041de808d9b324dc201ec071005a023401e81e7016745c4556403d8f0a17f401e81c0811b01c4046811b19090236016897112ea01c42fe81c100da14cc0f386e928ea023436f804880e317f401681c100aa01b403883bd0166288c4ed8f51141d02ce038805501664a4c4d940b3800600b43a785fd038201c41de8c6526e101c602a89fe805b01b402a802d00e226e49b98aa3157e17645338ac11922152c8348a95155e10542bc871d286a14da038c0b32a6602cc949820501660154036818104062af42a580711575081655e80b303c645c40c080031575080e4de8003137503e63d790728167015405980f88237079c8b840b3805a023e95083c6805b0154036808f01660ef412789b91546295c2a590690bb21b1c54a8aaf082a00b451a811b0346215452b402d8d662aac2798437005a1282059cc91011f015403680b304060efc1de8abb040a152c8348a8500e22a9c52c808f153101c654287130af601c48db88dd11ca47ac44485372c6e28aa102c9af134226f44d2881928bd080e059805501f303e44d540b3a30a02cc02a8b8d1072021c02483cd023e3db44de40b380aa4a845c680871a62012202ac055252617f410182650f3202cc02a81e90302081453387451695081603680fb077a034452b93370f320812133ceed1f1a3e62132c0b300aa01b4132927b030254cc67a8cc5015a099c6098159072231540d08721257909b60568425033e38a4667850f1959099e0369533198a02b407d83bd01a24dc43c48267167a0f645c542679072021c1fa936d0b390996a998abe849f0efc55f40b38bfa02cc101c1c1073a0152059c0552a6602cc3a2818128b2080a059c06d00aa1afc2e481810406099c07d83bd01a21c4c0f49533049e09940598bb084cf1c4c55391b711ba0e448f591cf14e1080e02a82670bfa07040f480fb00da0ef4101426780aa07a40c09533073a1d14534426580aa03ec03683bd1586034452c8713049f01b4057824e840b1b944288eb0840703446e5937080ab324464a820500aa48f41324055840a0154101420995ca222c58542038b1e4b142f1874f01f601b42fe81c115022a1452e88590e3623549b28a0d1102162c2e98a7e80ab081403683c3175e4a84133927b04060154587420391a6080c1044267871606aa102c20504cb17f412ac1c1151108168c2820484a3461c3f3420580da09441328255015a08143d0806d010e077402493071cdd09566388255196909965468a8504ab1e2401e42518bfa070454680031509093e3638eb31d6257a48cc42058e9e0814546406d8bc21dc48cd89ff04ca094412a858f2a6e22942f0860909e249ac8cd90f319222c3c4b28c6118f2099c3ab88690f261e540b58867049e448c33f87a5190201b45b6426799222c3c6308c790eae4132132c5e123361dc44ff90f323361784935858f2a6e094464a825b961e318463c819f111e4d5c22a425584b609543c6825104ca067c2f0858f2a6e466c3b890f313fe318427d8c7884ab09942f0858f0c1213c4a9b919b0ee243cc4ff8c6118f2036c12a89e10a9109962f0926b23362c3a12dc58f2a6e466c63c85e10ee227fc9358b0f26ce325212ac4370b0217cc0b787510ab621da128d19b1511093e1aa93c8846717f40e0420998e64d2463740718baa01c2103cc73239e305a102c1a1103900f601e88e311320e2cad2940c84074a9c476413f8716202446e9127106204fc9be80ad182d04fe4e1813f13d508062ef9122835728a49948a6c819f06c40d585d7019d02fe05f81b083e70e2c4f5413fa6fa500c89387132d8a2ab208dcac107b228d2089c92b1ef20cf4799410d9c323da41258f30817b02f4aa98c2481ff0f644e140bd87b202f207cd2651451034e9f39028819f1cfc55640bfa96a201a05ec3d315e902ce2cc91b6811b01ec4078b0516162c1c3c2808c813732dc5fc408f8b32517a046c599007901c62ec8cb480df041c0868e0480d7042c72740558aa6067c9d8404986a63d1a01ec5d52c7500b656086ed1555)) (q (ReplayFast.packedGroup 6 0xcac17e85c50b86120402886a3061e4b648f7819b273a074c95185890cfa1d14383832503ee0b0cb4182131a050c9635188ab168a3e22191c2e100850c66482884f11f50c469418a2286171d6498543098b2e39ac82a43078afe23343848fd885f3450c43d406580ca39ca17bc22107ba404a033c8c300cd0bd6969906485df2e5c46c8b9a805b173c016405d874e0172098c097026104be023812e85db001c0e041ab8e7606aa12cc1811615063612c818c85cb48f46ca42e3800e3fd2170c00707910b7600383c485b7001c1e342c5897a4ad215fc78f18310ae60038e8e855b001c7d842ab800e284a153c0032cdd0a860039150853f17bc21c429d866a3b9214dc0070e7909f6298902a84db001c6f04225869a3502111ce591f3d082663d9382840b127c42f405380064192018c003150d001e00383bf0062014a0d8c57119b21f5a0d5c4290a8d00c6003829b040a00c4003923d077e0f0c5d78c6d190247647304031800e48f424a86610bd2068401885d1077e434444e889f224e47040d880a7035617e43c68bed04124df44b285490652088ca0d8c78844717a4b40850d0886437a104c00700620efc58741ab800e48f424a866121a2227489383a500620efc1e18baf03564b049be838b184906ae0d58b14806300c4102c1a1000e48f42e883bf07862ebc7d790d1113e470481489fe8063001c1df923d006202a40d085d125c6227c8e081b10742001c1df81d902ea0f0c5d783151b6a4ab20dbc1d909e213e40748489027a01fc9ca41ab98ca1d3c64841a7aa3e2d8c6b98b5c82ff2d8c6ba951e82e735dc6c48d5e82ab3a3414e8fb2800f001c001815502e60e74647417382aa000c644800302aa0ef45de8ab1075636646714155873a05546494171a3de4b649314155871605520b3d2c1161d05561d28549073a173c0038c9111b23252003c39d000d02fe785906b0a6a41c2054c5772a81001e1d280071921026e1e88d4a811f173c7404007873a001c029c003191100c61a9920a800f0e740038a8d00622c4c7b580528063001c1ce803100a70e2c6114031800e0e740298a03079e1d4454681a10ba225bc4b9857f25c63ddc44e889f114231c4421884d2382226413e81af0362054c01880a9013632140aa83a116e24b7495c836d0e1a1c5c341931880a7001c1ce8a8d034217442bf92e3113e22848e08899035e054c90583a118c64e445b84007873a001c0298a292cea2274893937d2dad014e003839d2cea014c96f900d07163422029d1f3161d001e1ce8a890afe0e74b3a91c525be227444f8709109a47048ee8007064a0f34b6c91c10b9e16248bd92c903b20e2c04740078bda173cb3a889d017e227c8e092f3034206c4018884d238a1c4438587090f0e00b496f857f066a0d8c3a88007079a0eec5be83b906461f9c35780911002225c3ef8663044a10ec029817102cd001e2e781a1238206c42f680070cc23ebc24b81d9079e3574102400786c617b42e780bf23824bcc0d081b1006221343c385890e3e45ec0bf83cf04fa0eec5be83b906461f9c0488803000e185c11181710876362c4464167846e366c44640bf881614a4102409b8b120d5490d408f94da27ac60d884102ce162490d8c1680db09ec36380af053e20b4417884d10e22dfc2d28ebe809359d496f9024805b317cb3a4003805a000c0368049057101b60169533005a06ac04790690302152c001947d00da01240b59309013602fc8b5816b0a4e2cdc6068d01194e152466585f302b215e42e9816f086e45944409479111904468f28c2a817f01b400181ab005a023c024809b02d64c2483481810a9651f48b580bf1a02152459c8ca9054e333205fc08f005a01248348745005a41a40c081eb28e1026e65f816b261241a43a281810a960e9c3518b7901362fec3f58c348137026c85f408f800600b403685f5011e178c3c683c108023444155860d034e1574a8c92da811f000c016947d03564a4c2c781e90c220e44024808f017e04444e38a2113ca47944f94111830251f40888b370aae3032088cb3d04da304a05fc08f005a4a4c024874503d20e440d5818100da49ec05f8cd71f31033e4f38f5713e902fe016800328fa06ac0568549017e3d5c57740bf833e02fa047c049005a000c1c8947d00da023c5fc8cc5163e4794619408f8092000c01681e903564a4c0c0947d00da1d140478b2121f62fea047c09b1f3101261ce802d800600b4024808f159e0fa41cc80498092178c0d58003005a05ac036808f0ee2033c088813f82e61522088c52b0b1e4d3c27885e30ee217d43b192752c82228c1e686eb086a136c33a851f13f21bd422c86b9076a06740a981110bb606bc403912710e606f48e18b08822327dc58395bb18cd033e55680cf033e3244a828be4819f2c44396820880930f1c016c3a5192201240d5802d033e01b42c7813f0f32178c1e1934f0ee24dc42788b25019e20343ff811113fd04fe0169265027e00b40d5806d19261c4c0db819f13fe216c95991052ca906de0d5802d0006163c0cf89ff084a4acc63c88070b1643e421e91270b5a035c45181bd036b0f6c2a4413f835600b40db806d18e21c4c932813e80934614556402d836a2c3c024802d171906d658781ab000601b40ee8049010e167c63681b5260e0e846b3831b0a922db409184308137) (q (ReplayFast.packedGroup 6 0x2ab429585891c7a496c86983af079a054c0c88161259a03940bb85c301d20314245928d02c6015cb2991a504be08ac3ae8ebb21b65882074c4450ae61f4c27740c598c21d44190896712c615fc0d085d109f231e42ff94311482227444f87190e1e1a04421884d238220fc86c923f076606cc19f816d012200cc14f406982ea07648f780a900b62f944b48965000a17ec2fe80690b26482c04280e9072a054c0af8c7916da03142958e3d02c2233c02b40c580b62ab438d9333068652ac27a81ff192a0314636406980b602a45f2896912ca00142bf81a10bfa01a40d6925b072a0f9c031928b192906b602d8c61155a4cf46e7815918da029c99985e9036d058e905816102ea076471e80e9114a02148f792cd00ae039412b813a82bf0b6c00040c5818a2eba034c76905b600040418068815300142bf81a100b6174400380a913fe233444f91c1221640a45d7815f192648f4556816307161524a438c950f1a2f846498baf119a228444c889f10da259c4b1857f25724b7431d86830e121c3429a8b4d18da02b486684a7090e1efa0b1c5d1281e236c0d6853918da1c240538d2a82bf016c05489ff000a15fc96f91f710821b5c55685e518d902a6054859300b605d40ec91ef2416021407483a102c6057c1c588a512ca0ca402b40a980b6001400383a10ed201a6351909d00c75a6c630400580b6324400281a100b605d42e880630eae02a4103823d02a601a40d795c92382227c301827d89fa31e211ec0a90342016c1038f77047a3ebc8d78c6c847b016c1d2907b17c9081e02d89fe81530e941cc81a100b617448ea8603113e470410392730151081e02d83a50b0e17448ea8603113e47040d081af1f5e05645f240a98ba2016c8ea8603113e47748e0889d109a16540d085fd05b606bc0548f7717ca324c83d91f51f5e1c248de854517ba14948a1833d1f9d02a64ef89eb14060c844024063800a068402d85d1074a081c1cc80a9047a48d49bb815300c606ba11ec1a10ba201a47d7857702b208f2054c5d123aa180c44f91c10152499c91a40a983421744054823d20f63eba11ecbeb29ce2f2a103c05b0bfa0b6c8218000827b4d1c5024063900e47048f5889f00c6593410340698ba206bc8ec8fae80c728148e789ea800b016c0028c9080af00948b78068800b09f4177805b0b2a0e944ad83ad0b0e3d0c5f28cf705ba0014474892d12ba36e41109080800b016c2ca8757074a256c0ba83ad2712161c7a18be52afe03ec2fd8063241602148df813d057e0a2496890091c7e0c2c97d805721b61bd4846861b2c163f3411e800480c705d42fd80630ae64b4409ec3210a91018e0ba81d923de19d403181cf034a498c44a94f31bb620f409e42ef80b60bbc4bb896b11d2213c1d2893c85df016c648817503b247bc02d85fb0b2a0eb41d2839905de2f9418885b30b7e06941959263112a0c946c9884f06422dcc71f8fcd047a233c804431183b21682074c0e924390bbe49f894884fb016c16d8cf680b7076c0ba833300b5084e67d82f483a7496c0c040f3ab02314202dc3a701e60e440ed85d10756074c02d83f905dd016e0f8827d073a074c0ed817b02ea46c40ea805b042606441c88b4512f63b9c79b833716a109f61ce81d303b605ec0ba91b103aa016c10985fb05fa16fc02e8de883a70eac079839103b617440e983f91ee20c1413e41d383a603cc18881db02ea07541c88319168a386c7b28f49021e3e147ea8f86863303cc18882fd0b7e0eac0ed81750bf60c6419183051e890c8e35185930ed50c660ed96268623076c1c8848085df34ec2e592b705dd09f6177854884270104b4141d383b62b32079c391073a462c076c3a707220e741d580ed010a01fc03c817503b647bc10940ed8bfa074c2fe80ed01e60f04021419982ea08bc118832902ee186431285890e8e439a079c1db07220eac1ce854904fa03b40ba8db5122a0c4417e817b01e616cc2df819886230fcc2cb40f383b60bf424080f3115509f65a8884f1735074e1ff8042833305d42fd86a32416164c3518989288a1a743b394f3288e050a079c5c50b665652076c3ab072217ec1ce81d304fa06441d38199064603b49da914b0a8a060466b8e011e5a429402e815907e60d144a140ed872205d41d585fb04fa0664ad0839d03a60e9c1918199074e0e440ed8175065203b41f983f9207903b60ba81db07220e9c0cc832905fa05ec0ea80f3128616cc1a283110632331c07695a9030109f61c885fd07560e740e981db02ea010c1d3827d064e0c8a1a2c3d713d10ca62fd8d6719be57fa193c17503260e9c0ed83f307fe0bf42d985bf02f60c940ea85fb090222ac3518989288a1a743b392fb1a6d0c961af914b0096541a191c9c91396274c5ad89d484fb066c2c485930302335c3a286a31e5a42fc0ac96df13c9074e1ce83ab0722076c0ba91ef03a601e403f8083010a084e0c8819904260fcc13e9683064509f60ba85fb034a4c840e7832d01d21894381827c8647020c03c822f03b605d4195817107e2249a109c07f25b2076c0ba85fb05fa0754a6085bf01d218a4319876717fd074e2fe83910646010c1d380510d460c3c0ba81db23de0fcc0bd81d50902039407486f703a6064c1928b451156582c1099682864b2e145bb82df2159074e0ed817503aa03a437b80e502f6) (ReplayFast.packedGroup 6 0x2ada0eac57f03aa2b0cb6d8a9683ab15fc3c38b5b14d64eac52f40818722014c01d81e5046605d4a2583e503aa06943ed808106560ccc5f78a79067e29ea119c39100a600ec02883250466296c53c8a7b14de1c542e7969684670e44192805304662afc5338a350f0e068c1c04233807601443a88233152e1e7451b423396b629920f8c09d038100ee1d381f1000600ec1948233070e2d14635423383e20d141198329868a00ec0f88347034230e41ce832925264d2c5a14347874e07c4a99834503e201c41ce83ab03e251f41a281a1000600ec0f4929323362b342038181079a0d1c7ab8b9d022243c21a3c9c916aa2b148878b48868b0e9c01d82f5007607c41a1c39d075654cc51c8a4914965284512947d05fa2932193d07f237e3c7217fd04300850bd61c88a3a819f039c06742f3874e0c9a067c39d019d07c61ce83a700760bcc17a83c103e20bfc193432987560e445b0432787222d7a17fc00507222b1c9608c6b2b822d920f8c03b05e60bd40f882ff07562e4217fc3c1000a0eac11e8ad283e30d8c179803b05fe0c9c4758b4f1efe06040e0809d07f207c2193c00516a2521c0d0946b1eee2b2c8058ad685ff273c4e4800528d626fa17ac3a7148d0bce01d839d019e039c1d583a707222e445c98b4f11d62d7c38a878703420f3c1db40cf8722014e1d583a71492292c51c8a4516b628ea01dc39d075600ec17f805307820bd201dc03b019e0bcc1c88c0d0a92213c67842f38076033c1c882f3064700140e042f385e60704a43854885e72cec2a48241a8d6304201dc391047200ec1938fff04421522067c053013a0fe441583c1047246b40f880cf01520ca20f8d00b0f1a17e41e0852b0bce162491095cb15aa43aa067c053105602741fc832280a707c4029840500cb000c7c1405383e2033c02980650bfa0e7c0e04111a5ca19bc5e6406583e2033c2c68393073e000c11c947d1fe21d5c0b58f4307f61f54995926d00ca08e437c800b275e2112067c39d019e014c11981f0819f30e41ce81f100a6466c94981810222033c6778c0f03423d5c6e780ad1869033e0678a20822308e40f885f50b1e1afc2d695ff000607a49498745030221840298111181a1c4c852411184721c74182900f20c61a8c23982411c81014e1d581f10006014c1fc840505e604446018ac082230bcc8b881810bea08e41ce83910b1e1afc41c87450b5a57fc55e811107ae1c6c85742f3a8fa0bcc9a28a3485e751f48b8818104720e741c8886102d61d147db87d9022249b438d8edb215e0bcc80f405380a607c217ec3d311ea153c92940538076014a14fc3cf07ae29f20f8c1f1053d06760ce8a79048f51fcab6419d96b60c84560824717ea067417e433f96b61522033c06720210cbe1e78e44853f0cbc19f829f19f50cfe073803b19f50cbe1978328866729d45f78a62865f039c01d906486530a7c83243279186361c6b3902d20ea0bc4767432594622ad453a8a6329422aca191c03b1ee106de80b8245216d043608681b71c2a093479d42ef809a0be2088ca5b0222289a15fc2ef057e12441f04319887e110c28f430b8afe4f6458d88d6848f28d41238a78860b1c749d98dd120c6426c0c895ff0486093471a42ef857e38ac11d8e36857f38ec2488fc0853f0c1450d4231846208bc3128015065d095e1078844848f05bc1ef922d247108f61ed8c6a8457067c42392e10a9a30f2103cb91000a29220dbc10d0492091c70f41b39e06194c5c141ad8b5e3e8a0afd6df1819044611083db2025039e02b80051672015c1c880c5119a2274893937d18a103160d080570756057c6628c5507a24df40b780e7102a32b48e08e6125662f140288a2080af0e7402b8005018a51a457740c580ae0eac0624057873a0eac0af80a90a6600141c880572cea51a48f9883b2019015e1c88787033e02a429981ad23ca30ccb518f77175627cc02883d50222403402b41ad87221e1c0cf8bf917aa5a8c7bb83d102de2e944f280e700a204420bbd2e10a9105b62a48163909e2cea0afc3ab02be05dc1ce8c0f072233bca35854882bf058c0bb92bf073a02a4889858902be15fc2be8111168e32ba0b1c17702c602a40b6881501c505de0028b3901521624002911302be15fc2be83ab163105b68e091dd25e643f4404416382c605b42bf9509113a449c9be85ca82db001459c80a90b12058c2bf815e82c702a41d5816d02c628844cd839108f231546568b0126f9058e05485890bca058a0b6c0050756068459e878707222bfc1ce8af1070243c20b1d11302be15f41c88163022304445f94163a52a0e2c38491f7280646ea0afd1f721c21802072c84f138102a6054818101ca434444e912726fa057c987854882bf06041ce80e507560e44868889d224e4df483d941f25ea2f5a072c0a9073a06042bb800515de560459c930f0a923d5c44240a9875606041ce80a9000a03140728af31eae0e4458140e5818a00143a7888315dd03160028b3681534344960889d20f6449c9be839117b101a60ba81d90e69016e2e885a680af13fc7f740058342016c2e880050afe02a45f2805713fe3ddc466907b18da227c4508aad238222642c481af02a6486c8d7870918c24b74b398549072a2db202bc05b12d225940548be5000a1da40ba85fb03b247bc0348549109e2d6c7ab8c951926))))) (q (q (q (ReplayFast.packedGroup 6 0x189c2f3852b0ae6111c0128f7301460af416e40a3891a1ed460a85c5024a029415182dc804f05e42958589004e0e44a2291ab247a179c1ca80ed01462db20a3c6290c4e07648f792cc814722ac0ca8de8804f48f42f3839501da009c3318363028e1ebc05181650cd636cc6cf82df1bfd05966fd8db31b06367c6fa86390532285468b81951ac5028e33b86711b66028c6c141478a8600fe0c78d62804f05e42c4852b0722009c8d583772a963712013cdd90722009c172803f028e389c5d74147807e009c1cc83950a5616240bc964f288a0b942f38e6b197a2f0c5a08fe720de08ec80d403f8012009c1ca852b0b1205e4b2794450eca15cc223803f0c52189c2f387a7028e0b14865927f0a81051e004802707220e54295858902f2593ca2287650ae6111c01f87a705ca179c2958f4d1ec500fe17286190bce150c99c8161032246544558b41007e12f445d8bc6807f18a43138e271ee6083a013c0270c46523491e85e7007d009e91e85e7004e00fe1ca80ec804f1b7400481790b12179c29580270566051c99c803f085d051e01386dd0eca18a4313800902f216242f3852b0f4e051c865964f0ae64cb422381612b3a43120a3c2b31b66369ca7f82d91bfd028e6ff856b045237d41248b80804f1b7416380270dba05e42c485e70a56150c99c82ef007f593c2db87b8804f00242f387a71bb216242958179221a028c3b286290c4e593c2b985c7265a111c050927e801316242f3803f0012009c9a78000804f009c00481650a861cac0d585e70022003c079852b0b1205e42f395a9272e109c886851d03ce147a013c0090bce05e41ca83910b12536499a95a9084e1e64013937103ce0c741e54027801e004421381650356150c0048147246a179c9cb852b02f216241ca823d1afa0e44a6c9335007e003491e912b004d051e39585e70f1a1d8c3ea93c522221eea013c3f1175e009c51c8a6314d629845338a5f0b9a13fc7e1402792723a9c0588b66801300241c882dc801305942a187af0f52000c0d592350bce4e5c29581790b120e5411e872b007e53641c895a9084e009c008800d001e002c004923d2256051c8d981a91862090431a86bb091e1b04b208449232e285c09c837b029a54ac8534147800614ac6be81ed2306051c122c3231479051e14485331c9209147f38f27028e422a122c2890a5614cc1228e131c7e38ac19b82512cfd09161258245119e3e9a11ec1650a86179c1c8858929b24cd4013800d247a14cc6ec87af047a0a24895815d9b06353c6fd8dbf028f051c32283372d6a057211ec23d175d0906311910d092508f66c1955d1a4d08ce0ff8f3484430c047dc8fa905ce3e6a0eacdc703aa3722107ce27234632f2103cea11ab240e20eac0992699074e38d8eb8836f48f4054419d8bca4ce20ccc5d11b41019e0338a09143505b648f80a9132503ce96794ce81db16248a594d92b9e4ce2061c9a9000a27ba046c1b71c8d020655e8ab1284a2ae2033c7cf00cd01c6a1e85af1ae1019e65185011971014eb28808d0206042472940518da6436c914937a80770e9c1d58051172e014401d80532a66019c038806720d2060461c839d0af62d447ab80f280cf0e441a18a3a80a30e7401d805320d2060418780512a661d14033808120d254cc3a286a30b1e0e4400185f5181a0c146774081a0d254cc3a2858f0722000c2fa80810332303a040c6a30e260c140af909a80cf1a8c5328ab90006567c38d909a80a7014c033803d0101014e1d580810076019c02980fb01da0f041ce8391018605b462b92c115fd05b611e8af1109e2cfa061c549018605b457740c3a84a0902033c08100a64c3c06181810152019c5af839d07562d3c7ab8b9080cf014c987803b061e06741cf8066833b020406180a90302014c98783c1073a06746038fcb02b20c9a0cecc0503333d5c2a440c380a6402c01d83c10bce161c0288aed000102061c8839d1562020401d80c3149a28ec51c87890ea60f4c19087c511de48ac1d5805106d629242a78198818702040618a7d0f1200ec1d5805114f20f5c2bf8199ab3e4b1a061c0810186088401d81df00a60f041d580510d46066480d959f1571030e55e8a330ea639a2040c081148d01ce039939e810300ec029930f0ec20f041d58051187e152455c959f1745014e1ce80530102039c0e0408180a6039c01d830f010224c45c9893303aa532400580c303a6001c107819c83a70f94b778b47169e081c499893116be3d5c0e941d586820d8c179408180760c3c040800703aa0f940ef838700a6039c3ed823312a2254c12b94c88467001c1f291411e5d075602980e70102001c1c38c6b079e0f5457d4081968e014c07380811322263c0b5803b189608cc59983e529920024a6a81d48467039c6048c4b075601446748ca5102e519a040cb470101075601d830f07ca0cba040c05301ce00ec1878067010201445e88c49184e1c54913406782d63fc49c383f31b0e019a040c05301ce00ec18781a10f0e02041c08c0681030f3c2fc875111a2060429585890101014e1ce8052833b15445e34081abfe39141f9806680a70eac0294067a0ca010c808823b04863f5ca05909c80a700ec187839100a202040298a7514b629e41238a7a80a70e4414f805303aa2afc5598a67033a08841f9806683ab075455a8a6305fa) (ReplayFast.packedGroup 6 0x29945ad801915761d3455e40198076018c1e991cf064223b413d96e2802322942fb8979003200442f389691206007c1c88023120e1624a1b4023803e25a4008953312320e4448580190bce240c48f94250045007e00c80110bce25a44818023081a007c2bf83910b124ce42a0870902a601d4a848057114258ac4ac4075803e0014491405792d2007c1c880230afe00ec0318011114a10343f19589014e02ac05888fd21ae253200fc023003200442f38969120654cc4c9874f00763194031401192d2004403a803b00c618b430f86e71252007c4c8891912fa1b1c0588eb0803f0064206800325aa04b2008c03b0032229420680110c5a007c30f85e500ae032c3708d2c80eb039c48d4057803218b430f85e50299008e4bc8023133a24740b6807500ae263203ac16d0076008c00c840d002218b400f861f000641a496a80cb01ee0592011c97900462634a99816c804700642f38979123a05b41c880050ba2240c4ab8925133e115c3e484f10dd6103a00cc15d00ea000c31889790c3e0064011407580ea25a20b6c97912d901d603a891a82bb00644bc943f1329008e3a090a4803325a400c802300eb02a44c540198046006403a8979123e24744838919121e0e44a12890a804701d4a5781ad003301d4008801f02ba00ec0c0801902da4b640658023000a0bb4480803b1ece018a011c03b0022007c06589190722242c47c802324624fc2011c40d082213c428184c3122100660ae803b00c62294008862d0046007c30f80190bc6078c3078dab0a161b8c622415d82ba4a844b041a9879a1f5c3b18d0880eb01d40d4890e80eb260404e83cd0e9a4c3c0d480110046007c00c80751216241c4c28918835325a448180a90bc6262a0d3c03b034e018a0c6c403164d0596373812c82c300ec170415d800a243a0a6c6e11d9904b6316801f05060302092ce17059a018a07bc8a5081a104462340ed9f6a3efc19d8ef2818b12e48bf40c1859e47f403140a58f1a4e3a051c4231e81018e9238a55024a02940e08063024a2e7c05280a300c604945d780c117422efca508bc480c7028c052812514aa2ebc3cc9371177e2e84062809d261e0f345d38f570642527c741806305ae2ddc3c140c5814a04940e08a54814702940928a550382028c0928baf02d603149848ada818b02940928baf28fa03065a38ba6814702940928a55175e070405180f7177d028e0608a55175e04940528363038203147ab80a315ba0f94076817b05c20cac8fc40c5974251f456c40c1814a049452a8baf0f324dc40608adc814b049452a8baf000a02a41c880c5014a2b6c56c812d029a213c570414d95b22b6c5d7809d06420fcc3c1412d94aa2ebc1c8800515b62d6c5e240a5818a29545d78391025a039c5d780a90afe54244508899113e470444e91eb224e067c2e880050f8e48245d68153013a150c1e680a4828f4d4c0dd412d94aa3dac062ca55175e0e440028adf018a29545d78391175604945d2800515be02a4172812d18d61004a8a829c825b0f341ef809d179104a60db80e6824b0e745d740f7a8fa2b7a076c1db175d03063a681c0814742a4031c181175d00fe00481fd03ee0e641c5962d127a0b6ca2140098a561624451876302f2002401f966d07ce17e43c68021003a06a4618862f09c2472201fc76328421624004803f0f1a179c00187bb1cba03dc9e791c8807f5084051930f25fa2c3c1cc8c911912030437583950ec605e42c4803f267649a42a18d050e564f1406f8c78807f322458788cd114222642bf855926a61dcc38480630a8657240c7807b007d03060cf878d0ec61f741e688cd0f3e22744508153224e22642a180a5ad0a06ea051d30f151100fe64489ff161e06e463c4027800a2432004c3910a5616240bc80092c9e16dc01386230bce00fc05187b9057a14fa051c03f00121ebc295858902f23764b27403f8a5616240bc80092c9e16dc01386630bce1e643dd85ab1bf6112c1b1853305ba0a2415d82a3056a349c6d38d830d5e00cc32282051bd614f41ca815d06e20dbc6cf8de3142a54d468b823f08da37d2004c02707220e5418d8395072248f42c48027014648d405280090bce4cb401f876502f203043dd913102ca07ba052c12d02524a92051c03f247a179c0bc86290c4e00242c4852b02c203b405280a281db1d9445186752391029601380a501831b7418a40a58bce1dc42c4852b02f2443491e851d029a37bc0bc852b0b121d942b98447235605846f883ef15da051a051c7bb1c6616dc03491ab07de37c201fc39107321a8c2f38179004e1d9400485890a56028c33a8573014a00fc2a187af024902962c4803f2659028e3b281790b1214ac05180c10ae619f405285b906e20542060c0a30a861ebc00485890bce4cb45b6876523920e6491e80ed02f218a43138027088e0594060802505ba0aec0e68151031a04cc08e81cf06de3244a95807b0d4906362238179028e0dbca959592818303042468c14814748f40bc8161014a15ac223867b0322051c05187a90355028e0b08179004e1d9430c80090b12179c99c80a3232902965b68765247a179c07681790c52189c01380090b1214ac2b9867d045a00942dc85b5041e063408e93e50149083e6c18df50496345a0d5d4eb1be1059609b8139254504962da8d63027204b460a40a38c52)) (q (ReplayFast.packedGroup 6 0x50cc922829302a901660f5806480170e9c02c839d075601d403c800b00ba0bd4524801f144a00ec152806280bb0e7403c800b00ea0e4402c80050ba2017403e857f15a215249fa8b9a80fb0eac5cb407980ea17f402c80ce80eb0e7403a83ab00f241a43a2818100764f4c372854b0006016403180570d46074c84f8b99213501e602c8b8e80eb0e7402c9533001629140c2874d00bb4c3c2a4809d079a00ec031832104f60ecc429881b26fa2b4202cc3ab00ba016411c83910002390c6ea8dd90b1e0154aff86a31b2e404202ec0590472079401d8063010a0e741d58d47035616a202cc3ff0076018c02c80751ad607fc015807d0da21ecc3d5839d047253d40f28391075601747e08d811fce360c121824d1a1e3e9c715807902e501f601d806300fa05fc0f2839d07220eac02c807d028600ec015823922663d641368d47042e067430c96ad1a0206ca0a1c02b047200ec2f481432266075caca41438076371c031407d80b208e40f2803b00c60a846ac8dc880eb058402c405d801e08e491b86a3010a11e403e8a19057d01661d5823903ca00ec02c86a3010a01740d3959b0a2e050a02ec03b00ea0e7411c8059246e018c713809907565834141405980ea0e7411c803b1332004403a839d001e0eac11c803b00c606b404c816d1ade06bc04292630a62017402c815f03fe252c7cf40599fa2016482e41af83ca04320d6c07507560e7411c81e50076018c75081ab115623c409d41ab84720214119815e82db0a1403ac2390076018c0b6839103ca01d203cc011073a003c1c88239007601e402e954d0a623dcc610416d8076018c11c839d01960eaca2a80f902da069e8cf959b0d4610fc25e84b91f7505b611c839d0076032c0318223129640e203acd3b00e905960b68164825b00ec096418d8076395c0314185866a07020c1c4f9191105c60b082da82db00ec031827902e62a740c0906d05163fb47ef85351df905968298f070a6a411a0aecda51b620a34692415b870a3e22096cddd00c5034615b91328177004470e86e10c5e1ac46e0408b87ea00ec031808b140e2c8c7eb408b9fae022c85040218176363c01085351b2102ee14782951d2100ae068803b000e0a04200803b00c600ac05d40f7a0ae3a7414690348177100405d8f9481df363478240d38076018c0c68d2881a302ec068803b00c60ffc2008dc881a302bc1ff81a7017700ec45d83910076018c00383ff074e53d40b983ab007630841d3919f000e53d41f983ff0dca514405d8401001e000c0688df91d1608d40698b3502ea05c475640d3800e00ec7548062817700ec372800701a6060405d88af23da10043d78266817700ec45d80ef01a602ec003803b28da0e4419686e500c635ac78883f3013a0a7cb2240d380761b943d787b30f5614ac2a186fb272e14fc35b86b101a6341c0c183ff1a5d034e01d86e50f661ebc3d586fb0a7e1adc06980ef8076018c1ff817281770e442a4803b0dca1ebc05d800728da0e4419684010076018c6b583f3015200ec031809d094a00140d0832129da513440394111675034e45796c681772a8401d86e50f56000c05d80d3185e4c2417640d388021ecc3d5803b00c60e44054800515ee14ac9608c370bf23d34a8d40bb80761b94a36800706c60cb401d80631ad60c842008f7a807f00fc12984f709fa32e201fccc90696140c65840278006481a010d0271d0d003e069802112d60eb449688e9001e2434002822b12410086069800f004e034c490803f12e2003c2bf893d121a316c466895d113e22848e0889901de1c2496e8021017503beb5485428177034c00789770616243201fc0d3127a003c01f928912ed00fe4868c5b16b62574010c03f128d00767af8f41052239ba00bcf411ef60ce47cc400f825a034c31981f70c4207f44af893d000603dc4868021001e248426980170bc600744a388e9007e1d1a00ec19f07a24c5ca35881512d647040528bcd12b9005e069890d1242067c47f893d0c6607dc00e862103fa005c4b887430bba2b3c47483cd262e20548e081af01de054c06c80ba81ef034c4af893d03ce003a010c0d3127a0774007d171000607dc010800f03fa05a407b87f6829b4b5c6f3412d81a6070448640f9859232f403140f78c6618843a491cb0e8d034e06983f307fe03dc01d80631ad607ec0fb8ea9025a05347e0902d06720a4c07c9076829b07ec0fb83b1215504b60fd81f703fa3f3481b828b20b503de0b080d38076441c031405781a6301402b89e317ca00ec0318a652a6607a48cd8c0f0dca14ec5fb405797ca034c602854b17e241a460081eb28de2fdc01d806301ee30340698c0514ca02c402b916b181e221c5fe40f787562f92069c0d317c9039e30c94d681a7039c4f1803b00c629941c880050ba215240698aee81cf002c0738a64819753d410a8047024901d61178eaf030a01847458cbd09720502005c00b0076018c6b58596801700ec13f80110076018c6b58057072201d4065965903f60e9c0ad8999225a002c00d8099014234840348c310152296c51383db132e0fe480940cb807622ea03ac03b074e26640318d6b03ca01d40578e272b1604ea057c03b1ab101d601d80631ad60eac1d38999010a1a8c0af820680af3014a998be48047125405786c70dca0344751401f87220eac1ce85491572) (q (ReplayFast.packedGroup 6 0x1354636422b84fa27fa114c00316d5088e39392168443000c0c1421d86c2354469f83371ab508660518166842f3e94777833b1f3908063cc82da82cf001c02b416380fa1f5a094cb7b1ca203f474940a9800a2a22040c64322ed016e01d82da807b3a7c72d833b1d65008e1cc91be803f010c01e802300b6007c519405b807a008c1c88549008617f41d580808087010c02b803d0252008a021c03d004600141c8854902c6010c01e802301520e442a4803b02ce0804679800b0b12287c706805b2382330c44f91af1f5632aa100c19f0ba200ec92792f1100e59e40058a1c82cf00f401183910a92067c02185d1015200ec2f3923502ce493cac49425100e15d49aa96892cf2150420e800b1415059e01e8023015248d41c8854919e20c1c2a14043807a008c1c8854902a646d401e8023072215240028162807b3254544804304aa2a2464a803d008700140b3403d84022a2464a8037008600f458792a119221d3c5e08c92807b010c01e820119222a2464a819f247a37b46494201951232544b28201161e085c9608037004e010a10bca8904022c3c64a821711e6206c86790e4842f3254649878504022c3c64a91e921c908065448005006e0804021421585122d5a05dc2890175032e14480ca80c70a24a94403b8076018a108c2f900c5045608a80628127024c031420f85125ada097c289025d08368cb8062835f06bc03141ad835a018a105c28921d100be0178062840f2ca403141ffad72018a0fec28926e907c614491ec83df0a2461d41eb85124f6a0f4c2892bb1079614488ba83c70a24a8841df851253d20edc289226501d603a806283af1b5403141d58da6018a0e9c2c300c506ae106806283030a2410e417b857a018a0b2c2b500c504c61608062825b0abc031411f856e018a07bc2bb00c50326064806281e70ac403140ef8552018a06dc2a300c5031e1058062817f0a2410b40b385120862058c289042902be144831281570a2418b409d85a2018a04dc2cb00c5025e36c806281170b1c031407b85120b72028c30d00c5010e01b8043004600f42c78c951512178493590f32a6e096a026c6dd00c5010e0118037192a010c649804d23e24ca41c58548809b008c12a4043804632040218037004632545448b0f03820e946488a8910720f3446f4043804600f464a8a8918da02b45c34027a482177c2c18003246a1cc48be8e5d0086009c3db804d0f2212cc9e080510a7d01b607980628087000c4ee873b2af500f601e802315120e940e0403d804627fc01e803703ce00dc2f18023223e324403d8b0f192a2a2402186b30e9e13446328045818e018a021cc9100f6178c88f8b0f192a2a24359874f00862ab429385d70be213440d08789250a319428c88ed00c6224436e848280871acc2f1911f271a134201ec023006e324c4ff8c91192a079c03d80b310c22c3c41c8087079a047c93c9694804700dc02c803b00c600f44db95331576008c0f1883910c2466c1e684f115420c0c036402380b22af4a998a33157626dc01d80630006008c55085e10f0a163c0f4911d25ee27b455c8a9315521d3c06d87c2806f32242e58ab10086322401d8063006e33941708787079e09ec7be836701360c0c59781df1435010e644803b00c600dc6728787034209ec04d8813165e0f946734037806e32e4644802b0076018c13d8ab10076018c0588043207e37cc7534037991200ec0318037000e002c50d830319122ac40108b2f06ce0f341ec809d19cd00de2f48c89011601141fa8036808b32242f4804519120fcc045cc8903e22ac2022c03b00c60c2402180411d2900de644803b00c6010ca88860b011500860ba8005191200ec03181db00420bb46da859680430014644803b00c6002c50d80ab0bf65bbca2583e5013a338c2e281a507220b8467285490bba1d441ce805706560c847ab941d1d36334c2ba929a801b001c20083ff0042002c1c883ff001a1004003803b00c6025c01b8d531aa23ccc0228dc71aaa3772022c4011aa2354c01d80631ad600ac098804505c63b7449587af0f5257ec6e440978076018c6a1832b1af6377201bc3ff080200ec0318d6b012e3d8419c83371ede3b843d78036812f00ec0318d6b07fe003420082970846100401d8063006e1eac3d980451bba347468d8f4c808b100401b87ab0076018c0158131055a0a146ab84ae806f00ec0ea8062804300ec03194f52a522664686400d87fe00ec006802b05c6100405780072a521d3400780631ad60e4401b83f302f60cac0d58045012e1ebc54e84bd0041025e574950b1a7a0cdc04b40378076002c01b402182ca0602006c3ff0076018c6b58007025a44cca7a8217042a5adca9889990a8e187400681810662008405f80f701de3a6419d828d1b1d04b6200812d0076018c1088dc6825b10040964097845e08845a24045808a4d349d280971e7d073635e80648377120417b401180224ba2079c01101e501460088050837300448d94069802201a2075c01101d504560088114836f00446e041b380224b320d7c01120f106b600886da805f004401741ab80223dca0d3c01124510676008925a82ff0044a71416d80223d4a0b0c011276d057e008829a82ab00443d2414380224f52067c011278901f6008925080f3004487640758022436a032c0110c690096008802480bb) (ReplayFast.packedGroup 6 0x511432981b6818f2a7c90281cb01a5030e9e48271018616c4113911c818745cc8dc40b1a7920954349869902da45cc9e486930d1a09540b681b701661a6476f858d054e43cc7de8003024a02c43e5932f1ce502ce88b86f9013e43d2058d3c904aa1a64349816d07f60c6c34681b70b1a0a9c8798fbd00060c7c07c83a5011358a45dd93c880c71b1c85040198112059c00187c100c602c406180190209018e044806302ce068c9608bf5135102c607289a081130e440448003045102261c880ff13861e2403181991355018e00187c105da26d2027c5bd0b5a19740ae402b8056098c031402b80560344044804f03b609a4135950f03e9013e0158089000e031c027865f016614ac9c180b1008a048c6d440b1811203440fa40898056013c32f80b301621e642959383092a14bc2b2855d22961d24a8982690112543c23f85151b62047c02b871d1a46344c08489fe823f09fc54240d18056013c295853106ae05a2031c02b03b600ec29593830b7615942d6855d0412034403140b18a563754003802b03e202c429793832296197c2de83ad0e8e081a058c02b0a564e0c6ea800703e204c42dd85ad005e131c2338f5502ca36c468a8d2502122872044c5650aba145cb1840639eaa0c6a015c27d0056010403180890161018e08f802b00c603bc6d293b52a06112c0c0406380564ed4015804100c60224af840638b7a16b43de803b0aba00aca05852b0ace1e04095402b9baa15742b2847d00c600ac01d802f03d50606017803b02ce14bc29882db06621e640c081e303d21abc10241eba9d216f42d687b505b507a668c8d230676347a0f1cd491bee0cec6dd41819bca351419d8db6825736bc700411f8aca157409594a3023e078c23e412b8aca1574095847d0ca607ac0c0415d8f765842095c5650aba502c23b812b00c64a5c098928f1b4a07dc7448da902620b5c69940638aca157410a827d02ba018c0f5865321a9057613e821503ee16ec29785650b5a157426481e903be010423e81ef02861b440ae427d800e37520aed15f02b908562dd85ad030213240178dd483eb36c40fa8d24830304c46ea40b3807606041cd80b2822f1dfc2b98373022d040601d83a70429032e065810084f34b7c806400b80160c42069ce2501f1030606980c083f741a4932412f825e00ea0fcc00b24c900960fc8024839b07ec0e640a58bce029212bcd29013509561d2800e83171d740c542538016434a09ec5dd06a103c633980f0820339e4045409d9c4e0272037c38b13bd01ae0358e4700de04047074105827a26aa035c10500d501860028a3c804b0254030802480df01bc5bd8e46849b2a2c0028c8a80df2dec037402b805601ea0e6c66b0399091e60e800514d908a64fe80051355016e3cc805a843f0e642ca83ad0e1200ec16d87310ef60fa498880bd048e087c11480072b260594722421f843e2e12123c39900760b6c1f49311017a06540c88007075a04841cc960902ce3dd479b83371dcd08a60b38a3d0452475c5b442458266049c04d423385aa09420c9c5950f0104a60ca8246821f061c0c991aa8203041c0808e08820b0414094406b9ca2043c03541d387d234240e9411383da044a076c0ed046308c478483391e1908c619b8ef083a7095c12a41d18a4a019c119402f805e000c01d802180422a220bdc0072c11053e7d98f07067a414a079d3150e02053c1ad81d0805f00bc07981d302f6000c01d8231032a08641268083011209147c7827d0a49093613283711a7508c601781d302f6001c01d824d04720afc12983710461094e0b38007029a584c3d782b9119e1df42c48744849b00bc07981d302f6059c126826d050209e478382d505b20b4c16b8f211e563c041298eb68503059c0bd81d3005e09b40798fb305aa0b6416982d72c8a3fac7d382531d8909e60b3817b03a600bc13680f3066e40dc16a82d905a60b5cb22908f20123b4c129c3772725093601d824d0f5e0b6a126c02f01e6074c0bd8167000e00ec12681970506094c1cc83ad04f208c491a921b1cea3ef41f6425382f6074c017803b01e6094c14042839f823c3c19e90768503059c00383af06de0dc473a919104a1094e1ca83e904a5093601781d3049909e60b38279147a05645b442458006563a089c1131dc63baa017c02f02a603cc0bd803b072a063c1408245045228f4564879f1ebe0b547b84245800e167c1224281831e06440e9817b2c4d04360868279845228f456491b516b100be0c9818f030e03cc0bd802f057237f47af8d631ee2207c1698f4e805f00ec01782da822b059c003828125a100be0c9818703a6001c0078167237e0a0c13c801f03aa025c017807d0ae619d408a428382ce001c1b08dbd0503360419c8e00835b17e41b78379243e336c0d6427f8cc231fa13ec04d00b509ee2fb966084f336fc6c183391c0509b697f8f0e84cf02f4b234235829a063c00b414d829a3f3411a909084b702f41f690af1fba0ce4842425784ae3f6c19d8fc484af0cf419b908284ab3c4c77b83391e3d094e00391bf2c12059ca6680bd04a342bc7ee833d1e4109360b382479d8e3d02119c2331fc23f1c19d8ef8846708cc84383371e4509067f18f25066e422211ecfe321760cf47924235867a3c5a119c339067a3c52116c22f045a563a117c0370a0627fa116c0370456)))) (q (q (ReplayFast.packedGroup 6 0x1654003800f00720d7c0dc8022807300341d5839900720fac3bd83ad0006011c0c88023004e039cac940478b2a0eac1cc8039000e003c0b381b904cd00e6006877b07320eac1d68595000e003c0b3800327124c4476f83e903720d7c0c880271c5e0c8412340278006011a011c00d00f6087a00bc1670006044a006c17100464c4400383ad002e452c8be800d0732000c8e68073004e00bc0b285ab01ca00e401f80e7017900fe0b390af210a0cec7904039875a16540038153031e061ca818ddb2592589405e8e45019e28f2011c399075a00340018022804f0a840b3800703be083c01c402380420fa200bc3ad001a01ec1cc81150b2a059c0038003005e16ac07880ed002e05d40a680f9065a1c1430e862b0eaa081c0138fd325f6511c905803f0479005e0b38007031e008c00b40ed875a00341cc887901d903e62ca80070c32188ca22802681e3059c11a802f0b560e6408a83ad001a1654003832d0c3a18943158755004e045c463869f08c60afc5b640ed87320fb405e8167000e096c011825081cf3264002824707a6323a072c5b3200d0196395873b00c9035609d8e0713fd031604c8286818703b406282170486030a062c231049208ec062404b8096095a069c1670006253a068c22b006d033e00381c10646059c05e879f190d032e0ac8aac80d7059c139806a818f059c0018a85150e4e04536409f813e2a2a062ceff200a0cec80c40c39fca3bec19d8fc8817700340b840b58e36290a059c52b21fd02c60d081a3145102ae8e481cd2786062a052ca6d28d628a204fc16700062a1404f8a8e80d72a2c0358c828133432c04c809a813f5a44543406f80de28a45479539150901be0b381a100de2c2c8689101179901be0b3940715d5016e02d8a8c80d7059c001824d00de2c4201ec4f700d500e601e8038813b059c0018aad033e501ca828c8a81330284890408b82ce000c536824d150e4a04542407582ce000c556824d1eae091a037d40719150166087805880db08a40378a05135601b403a8363074227340ee83eb037501d60378a05135607cc036406f84524a841148015140201d44f58a030f0e022c4fe928700dd022e03a89eb1356280c2ee808b24c2270c1c589df24ee1c5446e88e3224e22641ea93532775022e03a89eb1356280c4d9857b0f0e476c037407594061d44045807511a226ca045c9fd045247cc4e14075940626ac8b881dd1386474c9be406d8f820c8a035c5db015a2bf4260815310d649ba02fc04122c501662239596809f07b4023c06116d500f601e82952186423419d8f28807340dc783833b20a5006600c8a04804f003c0d38192802b00e400a802700760ea40554027802a00e46144015802a000c013804f0b624e1c059858d0eae005403693b5009e177c013804d0b624e1c07891b90b5a016401c80030bf2011c092911700be27fc03586071c0d017e272809f00bd011e027806d0b624e1c8dc85e10072000c0238119019a02548c48e7280db009c02785b100da4e1a027c0270006013c05880270006013c07c809d01324e1c3ca8286809f00541ac8ff70b1a1d5c0278609223a01d40c4827a811317e40b5922080eb00541ac8027009a2ee405d404f804e0054001807506b2013a03ac0b5004e01b600180b0809b000c621402780ea01342c680a50c1200e4062851f1f7a1e34001808904aa00543928757204201b48e38319004e196c23e8195223901d62c687572042005412a95371f7a1c940bf404d809a163405286090112000c2fc80750116031c2558b2d0185031e35b85f91f7a1e3406a40c381724e1a03ac075014b16c48a6938680eb00541ac800300ea029439380bb875a10aa03ac58d0c1200541ac80890eae408401c8255000601d47de92e703ae189437a81b680eb4ed43bd809327121c9403a93830a3e19d423e404d816a163400a82550a5e1d5c81080cf011201347de85bd237200e42d6911d2006016400192a113f234ca026c04d074a5842044c58d0eae408400a800301764e2439981fd018a07941d680ca80b31d5c2c6803b27da016481080ba80b300540018101031900e608d80590b1a48cc4f88fbd00720054001808903c21acc88e85b1270e2ee4073874901670d64058c0e501a50226965858d246627c47de8039002a000c8dc8acf0f2a0d6406940398b1a48cc01c8fbd239604e49a040398006310c3748513027244742d8938722e200545dc80e7074a1d2200ac2550b1a000c15393c9002a48cc7de80b1007216c49c391c701121844a3a81448113079c00a4039807200542c694ef223900e67fe800304aa4f2400a858d054e48cc7de80b1007203e409281cb0ca604bc044879b0e6e05b201cd3c90cd6000c12a80150b1a0a9c9198fbd016200e405981ca8073000c2c682a7002a48cc7de8038816309ac138868f0d2a027407c831f036d00569e482a704aa1d5c2c680030bf202c406180c7074609ac3478695072e06dc07281550a5e487c1958117002a006c22486f92a6e0342072c6bd0d6203e2068cfbd01f1031e06180b1279203fc06180b12792000c3ca80c70b1a16c488e87950b8a16f406180b127920a9c12a80030bf21f441fd810501a20392082c3fb0bf23ef4326820b240606b449d944481ff000c9c39155240a072c30d80d281cb034c1f48653200103462fc81c701a6) (ReplayFast.packedGroup 6 0x1040818e3e80bb0074544404f803a00ae001806d03d900660c7801d003200d401180f7000607b400b8167009e072467f826d0082040c0158e2a809f009c01a801d000607b4a9e800d000e013c2989321034a01743a287a917b6038202ec701001a001c2f294cb13061ea42568224809f007401a800303da001c191816722562844b224027803a000c0f6800d000e01740138323013d009e011802f006a001c006805d0e8a1ec407b801d2a7a1ea40c78b532256009c04c80cd032e196ca568c4f000607b40ba90670066013c0e285c7298e124ca4e94450c9e53c434d404f802e059c00187d7009e1a5c327842100ce090202ec035003a001c2c4805d00be022202ec01d000607b40c7858916a6313c01a802301ee006402e80952cee017e3d882da80bb001c191800d00be0174545405f8b1200bc0ba8013000e003c03c817d0b66083202ec0070646000c54380070646005c02e839506ee0afc030405d8afe1c240b38007263651fc13680410ede041c2b04035831e00d401180f7003a000c0f68167000e0534141805d032e01cc02f808120ce01f400c85450206537c762408182ce053401a8b53000e0caa03ec00d002e059c003839520ce0dc419182bf016a292202fc07302ce008c07b82830026053c00e800303da0cf416b805f1d6d01ce0b3802301ee0a0c009814f003a000c0f682d71db6017e0e48232806b007401a82da80bb005c0b38e2b1c260cf472540358046007400181ed000e081c0b58323031e00342a1809e804701ec00ec4010076004c0038c4528820ffc01a4017802e0074011803b07fe100401a4033800e00ca01ac0131ebe3d041458f708047001c0068023075e005c0ca801d0322004c0b38f5f01460dc41b7815a80470654009826f04ba099200ec0070dfd005e00b81951cdd006e00981730045005e0c8805d0026029c00e802f002e026c13780350076006c0b38007000607b47af80a30e020d6c0068f89075e0dc41c2405d832200d40ca80f3002e0862020c20302cd00d600b8167032204a200ec0170026029c0b9801b04de0ffc057401b803a005c0538013003605cc14881331e8100ce00683ae8037007400d8017014e004c017809b023a3b6417890c12a4e0ba480e4023805e026a00ec01b002e029c009904f005e05cc099801c8037005c05380130d8a095c02e811d026e006c0118fb31d9241243228d0b093a3bd43fe88c12a924144a938ff3047e412c328846d0cd63f4a011c0170026029c362825700ba04dc1228023093a3e3a011c091002e004c05386c504ae047406080230ffa230401982010bd500ce76282f105d23faca938fa68047005c00980a70d8a017412280fb016e00cc7a0401b802e004c05386c504ae04dc08e805d048a03ec755801b006a008cb4380b701223b22011c013014e1b1402e80c11ebe1ff446082010101006e00b8013014e1b1412b90471dae0bc417490b52a4e405200bc0170556010400382690436065430c9547049d005e00981951ebd004e00f800d008e03bc06d803b000e01cc03e8013002e05d483380a0802f004c00d8619011a187403e804702e201cc3c685f9001a03bc06d803b02ce001c00b80a911560ebc0ca81910ec6492c9e1835b01861ec401180b8802f004c00d861d00fa011c0b880730d7a1e342fc80ef005e036c01d8007072a527413b832d0322020c00b87b100460312009c01b0c3205c4039878d0df2004c1308236803701cc37c80130036545c1ca931e803705c43c68047007601cc0d886bd009e01f400680ef01b6001c00d805f07d202866ce949d075d017e003817100e61be49e1878d0bf202846189067072a02a200dc0ab000e011c0b880730df24f0c3c685f9014230c46b2801b00fa03bc06d816700be030a055c04702e201cc37c878d0bf20034077802f01b6001c3d880b3013102a600680470076059c5648a3d033e2dbca828b6880fb01cc35e8047007602a403e839501560fa4027407d815205c4023807d00e619ac046800d01de00ec00383af0ec6492c37c836f1aca005c33581570d4502ae30e804700e652dc09680db0076001c1ca8275065a035402380ef072a02a403e803b02ce063c0e940a9808e05c43c6807d040e00bc072800d01de01cca5b86bd025a00ec003800f02ce000c0ba9067075e06bc0e7818f0df2006c02f921f0286074203ec0730d7a05c4003800f0f62193c03e80aa811b01cc35e8171008e00bc003800f00ca5882039c1710f1a011c01d87d9000600dc05494ea80bf001cac684a30fad011e023807a809f001c007816b02c5011e1d380ba8073059c0018389183900ae71f83371c25009e0b38dbd1b020cdc6a6402382ce001c10e400d801a008c1cc817a8047001c00683ad004e04841af803907561654001802302ea066c027800d075a009c1af8595000e04841d583990eee1dec01c802302ea066c2fd81710e4a1ec432e80bf005e0d748a582a1001e000c00f8acf27121d840bf81c519fa011c0158522808f000c02f84c500ce0232013c073075a00e41d5831b043202f4023802f013600343bd839907560eb40c880cf1156009c01140cf875a230a05ec047001a1dec1cc83ab075a03dc03980bd019e054c0c8810c819f01cc10c40bd8756000c010407380720eac001802103d9011e1d5807a807305c400683ab075a)) (q (ReplayFast.packedGroup 6 0x2b42938077004604f443a82eb2921000e001802f00a6002c2878b8d0016007c001802f00a6005401c8549000e01040cf93e30aaa449c013850f003e164c9a7803500d1002e2a48005000e007c001802f006e00840208063033e03640b783db1d824fbc99d897f155a00e4005806f225e088c0384003803e012400a800f0072001c2a4804101b2067c1ed81bf0aaa205489380272216019c02b8069001a000c153923d00c21c242e98aac80af1e6401ac01500690126024857d006d012601b85490ba2003c971889d224e4b84020402d8bbe1b5c015c71500ad00960068002803b0f34925876300c9004e02e92e100910036002800c80231c4c556400d8056001402f83030021002e03a8060800f017c002c01f0002001401b8033004201040038039119a2274893800b24961d8c0bb400b800a00dc01980010042010400f80070072233444f910b113a449c0cf83cd262e15240048aad253a0e2c02b4007803e1e3400e9311001a2ab2002d373000300040078040800300cc00383a5007201a40098061033e1e1c0128aad03f600dc00080051ada00b409a849d001500963c387130af607e40478036801b00cc00f8015006e067c1e693ef1b25001e009802500ae01a4030801f0066067c0888aad0b1201ec01c80151f7a00140008007024e0214099807f001901ee38a81fb238a00da012c01f02d60f343eb87630369004e9e98013010a0002009c037005e15f401080330082542444e912702ee01ec0198037005e15f401080412a12227443980810026014c01296c8802700cc00f86ef0de20d8c01b819f092a01e400f83d5073200e401480690f1a00240af80132a0a015a03dc021008201f403d40818042010403d86eb00fb035c06f904500a501ee01b802f0afa008401980410f9a5422009c01304fd01e6009896480eb004c117407380260342037c013045901b6009952a80d7004c58a40698026324a033c013027d01960098d0880c7004c0f64061802631b202fc01313fd01760098a8280b7004c63a405980262f7a029c01318f101460098c7c809f004c63b404b802631fa023c01317c501160098b0c8083004c587403f80262b9201dc013191d00762f38731003900e60098c90806b004c46e96c510120e846d7400f801e0082019c013151100c63629058805f004c630402b80261702014c2791199009e0098b6c8043004c01040258026060a00cc3ef0027004c00c40038006024a011c0031cfd007600187b88037000c76a401980060bfa00bc0032125000600180008027000c3f4401180064192007c00320c1003600182111815002e0019096800f000c03140059f06000e001801b000e059c0058323000a0074065400b808e00ec5444003801a000c00d800720ce007a001c0030026006c0238019000e00bc01d800f0066002c028814907d606740084013803600640ec8eec8007011c01d801b0046005c00c800702d605c4001808a8023004c00394f3009605a2001c03b000e05d40ec91ef006601442fd802f0026003c001852b2c4206742c4930d1c7a06cc1298069002201642e1813b0282019436180e9008a445422040238036011c01d8167000e000c191800520ce3074006824d1eae31fc00ec01b000e419c023803b0032005c009800f03b205d42c4930d1c7a034c2d18011206e3b4c16b803300a2416a00dc00d003a011c01d801b14510076023803b00362a2c018800701620074542806b00de43440b5889d114206a48938899028d0076023803b00362a2c0b3805b014a0064018857f00122a3cb0788e126ca19fc2e6889d150218140ff94b10441006e00d80470076001c1ca813e8037011c01d82db0036011c01d8b0e8037011c01d8033013a002400f401980361004003801b000607b400c8323150e0b6c003801b000607b400c8323001a093404f8a8f0afe1d3c0c785430e121dbc5088c2c80330b6c00e80190036000c0f6807b02ca005c011805300d9008e00d800303da007403d800720ce05aca9e81c90fae1f64a6685670ce607240e18175001a001c007818f006605440d580eb263a1ec42f3803f00ea316200ec07b05b60064017801d0036000c0f6800720ce003400b816700460014126824701a63d5c63f96212c12009401c40238036000c0f6800720ce0034017801d00465884b04801b0006059c0f68019002e091c1908389004b3a7c71f81c901fa063c02040238006031c126401d8056006e0098f5f003239bc00d803b051a084a00dc171003239bc00b8e2300f6006c76080fd13fd006e3cc80131ebe0064737801b02ca3dc429680171c4605947b88109005e3e543cc802900263d7c001801d092a1274012401d8d5e024405b87fd11820b4c3668f4f0c7223247c9401b805e3e5400b8e2300263d7c00c8e6f00363d0400e8f97004612542f588bd104627ec11c94f92d61008e00b8e23003239bc00185691f1e042c24e89f6803b0bac7a7918d1f26092c3644019802e004c00e8023003201ec0b880f7005e1e647af8e231e82589c7ca884b0c8a20a446090e2804b524c7c7402380f604c200cc01d000607b40038167004603dc01a801920ce063c019802504be58241368a8900260014069878a804b013c00e800303da001c00c90670066063c0118027019200d407b801702ce09dcb04805d04da4c84002802501a6) (q (ReplayFast.packedGroup 4 0x3802008c0030732001c03480390036000c1b1806d0051001e00d8011000e000c00d80d9073200e4466889d224e00740de40018002002c01c4001801a000402788cd113a449c00a801300d10056000800d009e00549608050802b0034000804f0006002402d90d1113e067c8e0838b179a0162006c00d0085004600c806d002d00360018763002a05e42c7801f00f20044034800d0f1a0a9c026934f0faa025c0ea86f104f6058405940118036007c020800701c620548ee91c1002a06842ee87870022440c95987a3014e00c4030401f8002014a008c039005a004200dc0050042000c7ad8322800b0e2c00140018002001400d802100c5006e00d80010041006e002919d00bd003e1c580468003007c0018f5b003600bc003800f00d2002c01c8001015a221c020803d1559006e02a805f00821094000400f8002000c00f804d25fa001c36290410081002e1cc80028003007c0018f5b000e037403084cd004a000407a801a8007000c2668007000a152406e800b006e0084039814b0081002e2a48007003e000c00a8039001600bc0078f390081002e001800b004643cc0304023884a001a005c01f0b1e000c00380dd0bf200142f784cd008205d40ee8b8d254249ac41c90f3010e45c427880690b5a0f34030932f155a06843c3881f090a) (ReplayFast.packedGroup 3 0x33000601a4000801b000a00fc0068045001651a401c400380060e64000801b001a000c0038045001201ac2e8892f0071001e000801b04b2000400d8005007e056400688a900890006001838b001a001c0238001000605e40068007001e00ec3b180112b9200bc0048069001600e438a839505f61a140134011801a001c025819f001600e40029505008d003e00687c1000e000c0c2800e800f1744008802f0afa4b8c4508899000e01a4001838b07320e5401c80270d0a00ac3b64011800600443b1800702f200042c992fb2b920e2c1cc87451a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33854 : (runProg 6 (evenMask 217) (s33854,get4 s33854 0) p33854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h56 h64 h76 h78 h87 h92 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R Z7513 u30 30),(R u1 Z3 1)⟩,⟨Z904,(R Z4865 u32 32),Z904,Z904⟩,⟨(R u92 Z1663 92),(R (R Z5639 u56 56) u120 120),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z3707,Z7707,(R u76 Z182 76)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5149 u32 32) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1889,(R (R (R Z5775 u32 32) u56 56) u120 120),Z1889,Z1889⟩,⟨Z2636,Z6959,Z2636,Z2636⟩⟩,⟨⟨Z357,Z4032,Z357,Z357⟩,⟨(R u23 Z1202 23),Z5256,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2062,Z5976,Z2062,Z2062⟩,⟨(R u113 Z2928 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4652,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1397,(R (R Z5399 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3099 u128 128),(R (R Z7368 u16 16) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7567,(R u65 Z31 65)⟩,⟨(R u23 Z941 23),Z4901,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1771,(R Z5669 u32 32),Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z6775 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1122,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1964,(R (R Z5803 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2678,(R Z7004 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z387,(R Z4214 u32 32),Z387,Z387⟩,⟨(R u29 Z1255 29),Z5290,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2099 u120 120),(R Z6068 u30 30),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2971,(R (R Z7271 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4751 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5438,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2308 45),Z6404,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7405,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,Z7608,(R u65 Z64 65)⟩,⟨Z995,(R Z5081 u78 78),Z995,Z995⟩,⟨(R u107 Z1819 107),(R (R Z5694 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6854 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3817,(R (R Z7850 u64 64) u128 128),Z277⟩,⟨Z1138,(R Z5191 u78 78),Z1138,Z1138⟩,⟨Z1990,(R (R Z5833 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z404,Z4444,Z404,Z404⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5323 u56 56) u120 120),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2203,Z6174,Z2203,Z2203⟩,⟨Z2993,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z750,Z4772,Z750,Z750⟩,⟨Z1560,Z5502,Z1560,Z1560⟩,⟨(R u109 Z2325 109),(R Z6569 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R Z7433 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7657 u30 30),(R u65 Z126 65)⟩,⟨Z1025,(R Z5119 u78 78),Z1025,Z1025⟩,⟨Z1870,(R (R (R Z5757 u32 32) u56 56) u120 120),Z1870,Z1870⟩,⟨Z2574,(R Z6919 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨(R u23 Z1156 23),Z5221,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2034,Z5860,Z2034,Z2034⟩,⟨(R Z2782 u120 120),(R Z7176 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4572 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,Z5360,Z1358,Z1358⟩,⟨(R u107 Z2229 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R Z7332 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z812,Z4832,Z812,Z812⟩,⟨(R u23 Z1592 23),(R Z5611 u32 32),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2357 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,Z7477,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7521 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z908,(R (R Z4879 u56 56) u120 120),Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5645,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),Z6719,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u76 Z187 76),Z3713,(R (R Z7722 u64 64) u128 128),(R u76 Z187 76)⟩,⟨Z1095,(R (R (R (R Z5153 u32 32) u56 56) u78 78) u120 120),Z1095,Z1095⟩,⟨(R u109 Z1918 109),(R (R (R Z5779 u32 32) u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u56 56),Z6967,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z365,(R Z4142 u78 78),Z365,Z365⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5270 u32 32),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2076,Z6002,Z2076,Z2076⟩,⟨Z2946,Z7227,Z2946,Z2946⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4680 u56 56) u120 120),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 Z1441 92),Z5405,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6366 u30 30),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z7574,(R u1 Z36 1)⟩,⟨Z971,(R (R Z5063 u32 32) u78 78),Z971,Z971⟩,⟨Z1777,(R (R Z5676 u56 56) u120 120),Z1777,Z1777⟩,⟨(R u113 Z2514 113),Z6788,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z249,Z3764,(R (R Z7811 u64 64) u128 128),Z249⟩,⟨Z1126,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1126,Z1126⟩,⟨Z1970,(R (R Z5812 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u49 Z2682 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z391,Z4264,Z391,Z391⟩,⟨Z1284,(R (R Z5299 u56 56) u120 120),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6102,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2976,(R (R Z7289 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4756 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u92 Z1457 92),(R (R Z5450 u56 56) u120 120),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2312 45),(R Z6458 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3191,Z7411,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z7622 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1002,(R Z5085 u78 78),Z1002,Z1002⟩,⟨Z1833,Z5699,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3848,Z292,Z292⟩,⟨Z1143,(R Z5198 u32 32),Z1143,Z1143⟩,⟨Z1994,(R (R Z5843 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2756 u56 56),(R (R Z7106 u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4476 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1337 92),Z5344,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2210 43),Z6218,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2997,(R Z7312 u16 16),Z2997,Z2997⟩⟩,⟨⟨Z758,Z4786,Z758,Z758⟩,⟨(R (R Z1570 u78 78) u93 93),Z5507,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2329,(R Z6582 u30 30),Z2329,Z2329⟩,⟨(R Z3236 u64 64),Z7439,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3654,(R (R Z7666 u64 64) u128 128),Z139⟩,⟨(R u92 Z1029 92),(R Z5125 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1877,(R Z5762 u32 32),Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z6927 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨(R u23 Z1160 23),Z5240,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2044,Z5866,Z2044,Z2044⟩,⟨(R Z2786 u120 120),(R Z7184 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4576 u32 32) u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1382 u28 28),(R Z5376 u32 32),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z6304,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3052,(R Z7338 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z822 76),Z4837,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5615 u32 32),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2363 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R (R Z7485 u64 64) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z927,(R (R Z4885 u56 56) u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R (R Z7732 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1101,(R Z5157 u78 78),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R (R (R Z5783 u32 32) u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,Z6975,Z2664,Z2664⟩⟩,⟨⟨(R Z377 u16 16),(R Z4160 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1244,(R Z5274 u32 32),Z1244,Z1244⟩,⟨Z2082,Z6018,Z2082,Z2082⟩,⟨Z2957,(R Z7239 u30 30),Z2957,Z2957⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4704,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5409,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u107 Z2276 107),Z6378,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3139 109),(R Z7388 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z7580,(R u1 Z40 1)⟩,⟨(R Z984 u87 87),(R Z5068 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1781,(R (R Z5683 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z6800,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3794,(R (R Z7822 u64 64) u128 128),Z267⟩,⟨Z1130,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1130,Z1130⟩,⟨Z1980,(R (R Z5819 u56 56) u120 120),Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,Z4294,Z395,Z395⟩,⟨(R Z1305 u93 93),Z5304,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6124,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2984,(R Z7295 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4761 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u29 Z1477 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3203,Z7419,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R (R Z7631 u64 64) u128 128),Z87⟩,⟨(R u92 Z1017 92),(R Z5094 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1853,(R (R Z5703 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6895,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1147,(R (R Z5204 u56 56) u120 120),Z1147,Z1147⟩,⟨Z2017,Z5851,Z2017,Z2017⟩,⟨Z2768,(R Z7119 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨(R u92 Z1344 92),(R (R Z5348 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2218 43),(R Z6234 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),(R Z7320 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z773,(R (R Z4795 u56 56) u120 120),Z773,Z773⟩,⟨(R u29 Z1584 29),Z5593,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2333 45),(R Z6594 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3252,(R Z7456 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z164,Z3677,Z7683,Z164⟩,⟨(R u92 Z1033 92),(R Z5130 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1881,(R Z5766 u32 32),Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z3884,Z348,Z348⟩,⟨(R u23 Z1164 23),Z5244,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2049,(R (R Z5870 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2830,Z7189,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z532 43),(R Z4582 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1388 92),(R Z5380 u32 32),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2240 107),Z6318,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3076 u28 28),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4845 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5621 u56 56) u120 120),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6682,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R Z7492 u30 30),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z7559,(R u65 Z27 65)⟩,⟨Z932,Z4893,Z932,Z932⟩,⟨Z1755,(R Z5665 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6767 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z7787 u30 30),(R u65 Z226 65)⟩,⟨Z1108,(R Z5164 u78 78),Z1108,Z1108⟩,⟨Z1955,(R Z5787 u32 32),Z1955,Z1955⟩,⟨Z2674,(R (R Z6981 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z383,(R Z4172 u78 78),Z383,Z383⟩,⟨(R (R Z1251 u87 87) u120 120),Z5282,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2090,Z6034,Z2090,Z2090⟩,⟨Z2961,(R Z7261 u30 30),Z2961,Z2961⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4720 u56 56) u120 120),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R (R Z5413 u56 56) u120 120),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2300 45),Z6394,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7600 u30 30),(R u1 Z44 1)⟩,⟨Z989,(R Z5075 u78 78),Z989,Z989⟩,⟨(R u43 Z1802 43),(R (R Z5689 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2523 49),Z6824,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z271,Z3810,(R (R Z7839 u64 64) u128 128),Z271⟩,⟨Z1134,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1985,(R (R Z5828 u56 56) u120 120),Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z7054 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z399,Z4422,Z399,Z399⟩,⟨Z1316,(R (R Z5308 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2177,Z6158,Z2177,Z2177⟩,⟨Z2988,(R Z7301 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R Z746 u16 16),(R Z4765 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5495 u56 56) u120 120),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),Z7426,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z7641,(R u1 Z100 1)⟩,⟨Z1021,(R Z5101 u78 78),Z1021,Z1021⟩,⟨Z1864,Z5707,Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z6913,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3866,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1152 23),Z5209,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2025,Z5856,Z2025,Z2025⟩,⟨Z2778,(R (R Z7169 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨(R u92 Z1348 92),(R Z5353 u32 32),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2224 43),(R Z6248 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3033 107),(R Z7327 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z808 76),(R (R Z4809 u56 56) u120 120),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u29 Z1588 29),Z5597,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3261 u128 128),Z7464,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3684,(R Z7697 u30 30),(R u76 Z172 76)⟩,⟨Z1042,(R Z5135 u78 78),Z1042,Z1042⟩,⟨Z1885,(R (R (R Z5770 u32 32) u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6942,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z3980 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),Z5252,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨(R (R Z2838 u87 87) u120 120),Z7196,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4588 u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1392 92),(R (R Z5393 u56 56) u120 120),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2244 43),Z6332,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u92 Z3087 92),(R Z7351 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4861 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1656 92),Z5629,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6698 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3375,Z7506,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7514,(R u1 Z4 1)⟩,⟨Z905,(R Z4866 u32 32),Z905,Z905⟩,⟨Z1665,Z5640,Z1665,Z1665⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z184 76),Z3708,Z7710,(R u76 Z184 76)⟩,⟨(R Z1091 u87 87),(R (R Z5150 u32 32) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z5776 u32 32),Z1890,Z1890⟩,⟨Z2637,Z6960,Z2637,Z2637⟩⟩,⟨⟨Z359,(R (R Z4036 u56 56) u120 120),Z359,Z359⟩,⟨(R u23 Z1204 23),Z5257,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2064,Z5984,Z2064,Z2064⟩,⟨(R u113 Z2934 113),Z7215,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4656,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,Z5400,Z1403,Z1403⟩,⟨(R u107 Z2269 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7569 u30 30),(R u65 Z32 65)⟩,⟨(R u23 Z953 23),Z4903,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1772,(R Z5670 u32 32),Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1123,(R Z5169 u78 78),Z1123,Z1123⟩,⟨Z1965,(R (R Z5807 u56 56) u120 120),Z1965,Z1965⟩,⟨(R Z2679 u120 120),(R Z7005 u30 30),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z388,(R (R Z4240 u56 56) u120 120),Z388,Z388⟩,⟨(R u29 Z1266 29),Z5295,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2100 u120 120),Z6094,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2972,Z7281,Z2972,Z2972⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4752 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u92 Z1454 92),(R (R Z5439 u56 56) u120 120),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2309 45),Z6440,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3183 u30 30),Z7406,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7611 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z996,(R Z5082 u78 78),Z996,Z996⟩,⟨(R u107 Z1827 107),Z5695,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3823,(R (R Z7851 u64 64) u128 128),Z285⟩,⟨Z1139,(R Z5192 u78 78),Z1139,Z1139⟩,⟨Z1991,(R (R Z5834 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2731,(R Z7073 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z405,Z4448,Z405,Z405⟩,⟨(R (R Z1333 u28 28) u30 30),Z5340,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2204,(R Z6198 u30 30),Z2204,Z2204⟩,⟨Z2994,(R Z7307 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z752,(R Z4774 u32 32),Z752,Z752⟩,⟨Z1563,(R (R Z5503 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u109 Z2326 109),(R Z6570 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7435 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7658 u30 30),(R u65 Z127 65)⟩,⟨(R u92 Z1026 92),(R Z5122 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1873,(R Z5759 u32 32),Z1873,Z1873⟩,⟨Z2575,(R Z6920 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨(R u23 Z1157 23),Z5235,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2038,(R (R Z5863 u56 56) u120 120),Z2038,Z2038⟩,⟨(R Z2783 u120 120),(R Z7177 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4573 u32 32) u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1360,Z5361,Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R (R Z7334 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z813,(R (R Z4834 u56 56) u120 120),Z813,Z813⟩,⟨Z1605,(R Z5612 u32 32),Z1605,Z1605⟩,⟨(R u109 Z2358 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3323,(R (R Z7478 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z7531 u30 30),(R u65 Z20 65)⟩,⟨Z920,Z4880,Z920,Z920⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5646,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2483,(R (R Z6730 u64 64) u128 128),Z2483,Z2483⟩⟩,⟨⟨Z190,Z3715,(R (R Z7726 u64 64) u128 128),Z190⟩,⟨Z1096,(R (R Z5154 u32 32) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R Z5780 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,Z6969,Z2652,Z2652⟩⟩,⟨⟨Z366,(R Z4144 u78 78),Z366,Z366⟩,⟨Z1238,(R Z5271 u32 32),Z1238,Z1238⟩,⟨Z2077,Z6010,Z2077,Z2077⟩,⟨Z2947,Z7234,Z2947,Z2947⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4696 u56 56) u120 120),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5406,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u107 Z2273 107),Z6369,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7379 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7576,(R u1 Z37 1)⟩,⟨Z972,(R Z5064 u78 78),Z972,Z972⟩,⟨Z1778,Z5677,Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3765,(R (R Z7814 u64 64) u128 128),Z261⟩,⟨Z1127,(R Z5175 u78 78),Z1127,Z1127⟩,⟨Z1972,(R (R Z5813 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u49 Z2686 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z392,Z4266,Z392,Z392⟩,⟨(R Z1301 u93 93),Z5300,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6110,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2978,(R (R Z7291 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4758 u32 32) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5451,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2313 109),(R Z6460 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3193,Z7412,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7626 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1005,(R Z5086 u78 78),Z1005,Z1005⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3849,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,Z5200,Z1144,Z1144⟩,⟨Z1995,(R (R Z5847 u56 56) u120 120),Z1995,Z1995⟩,⟨(R Z2757 u56 56),(R Z7109 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4482,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1338,Z5345,Z1338,Z1338⟩,⟨(R u43 Z2212 43),Z6222,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2998,(R Z7316 u16 16),Z2998,Z2998⟩⟩,⟨⟨Z764,Z4787,Z764,Z764⟩,⟨(R Z1571 u78 78),(R Z5588 u32 32),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2330 45),(R Z6586 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7440,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z7669,Z141⟩,⟨(R u92 Z1030 92),(R Z5126 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1878,(R Z5763 u32 32),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R Z6928 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨(R u23 Z1161 23),Z5241,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2046,Z5867,Z2046,Z2046⟩,⟨Z2787,(R Z7186 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4578 u32 32),Z512,Z512⟩,⟨(R Z1383 u28 28),(R Z5377 u32 32),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2235 107),Z6306,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3073 u64 64),(R Z7339 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z823,(R Z4839 u32 32),Z823,Z823⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5616 u32 32),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2381 u78 78),(R (R Z6652 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3351,(R (R Z7487 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7545 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z928,Z4889,Z928,Z928⟩,⟨Z1731,Z5650,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1102,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1939,(R (R (R Z5784 u32 32) u56 56) u120 120),Z1939,Z1939⟩,⟨Z2668,Z6976,Z2668,Z2668⟩⟩,⟨⟨Z380,(R Z4164 u78 78),Z380,Z380⟩,⟨(R Z1248 u87 87),(R Z5275 u32 32),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨Z2958,Z7240,Z2958,Z2958⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4708,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u92 Z1446 92),Z5410,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6381,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 Z3143 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7583,(R u1 Z41 1)⟩,⟨(R Z985 u87 87),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,Z5684,Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z6801,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z268,Z3795,(R (R Z7829 u64 64) u128 128),Z268⟩,⟨Z1131,(R Z5184 u78 78),Z1131,Z1131⟩,⟨Z1981,Z5823,Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z396,Z4296,Z396,Z396⟩,⟨(R Z1306 u93 93),Z5305,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2155,(R Z6134 u30 30),Z2155,Z2155⟩,⟨Z2985,(R Z7296 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R Z696 u30 30),(R Z4762 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5482,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3204,(R (R Z7422 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R (R Z7632 u64 64) u128 128),Z88⟩,⟨Z1018,(R Z5095 u78 78),Z1018,Z1018⟩,⟨Z1856,(R (R Z5704 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1149 23),Z5205,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2018,(R (R Z5853 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2769,(R (R Z7127 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R u92 Z1345 92),Z5349,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2221 43),(R Z6236 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R Z7321 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z774,Z4796,Z774,Z774⟩,⟨(R u29 Z1585 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3255,(R Z7457 u30 30),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3680,(R (R Z7684 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1034,(R Z5131 u78 78),Z1034,Z1034⟩,⟨Z1882,(R Z5767 u32 32),Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6934,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3885,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1165 23),Z5246,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2050,(R (R Z5871 u56 56) u120 120),Z2050,Z2050⟩,⟨(R (R Z2835 u87 87) u120 120),Z7190,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4583 u32 32),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u92 Z1389 92),(R Z5381 u32 32),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2241 107),Z6322,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7344 u16 16) u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4846,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1652 92),Z5622,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6686 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R (R Z7500 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7560 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z933,(R (R Z4894 u56 56) u120 120),Z933,Z933⟩,⟨Z1756,(R Z5666 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6771 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R Z7789 u30 30),(R u65 Z227 65)⟩,⟨Z1111,(R Z5165 u78 78),Z1111,Z1111⟩,⟨Z1956,(R Z5788 u32 32),Z1956,Z1956⟩,⟨(R Z2675 u120 120),(R Z6983 u30 30),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z384,(R (R (R Z4176 u56 56) u78 78) u120 120),Z384,Z384⟩,⟨(R (R Z1252 u87 87) u120 120),Z5287,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2093,(R Z6038 u16 16),Z2093,Z2093⟩,⟨Z2962,(R Z7263 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z613 76),Z4722,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u92 Z1450 92),(R (R Z5414 u56 56) u120 120),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2301 45),(R (R Z6397 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),Z7399,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7601 u30 30),(R u1 Z45 1)⟩,⟨Z990,(R Z5076 u78 78),Z990,Z990⟩,⟨(R u43 Z1804 43),Z5690,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2524 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z272,Z3811,(R (R Z7842 u64 64) u128 128),Z272⟩,⟨Z1135,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1135,Z1135⟩,⟨Z1987,Z5829,Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z7055 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z400,Z4424,Z400,Z400⟩,⟨Z1317,(R (R Z5309 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,⟨Z2989,(R Z7302 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4766 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1492 29),Z5496,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),Z7429,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7642 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1022,(R Z5115 u78 78),Z1022,Z1022⟩,⟨Z1866,(R Z5753 u32 32),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨(R u23 Z1153 23),Z5210,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2028,(R (R Z5857 u56 56) u120 120),Z2028,Z2028⟩,⟨Z2779,(R (R Z7172 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z480 u12 12),(R Z4564 u32 32),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1350,Z5356,Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R Z6250 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3035 107),(R Z7328 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u76 Z809 76),Z4812,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u23 Z1589 23),(R Z5608 u32 32),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3262 u128 128),Z7466,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3688,(R Z7702 u30 30),(R u76 Z175 76)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5136 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1886,(R Z5772 u32 32),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨(R u23 Z1170 23),Z5253,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2056,Z5970,Z2056,Z2056⟩,⟨(R Z2839 u87 87),Z7197,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4608 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1393 92),Z5394,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2245 43),Z6334,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u92 Z3093 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4862 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1657 92),Z5630,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3378,Z7507,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7517,(R u1 Z8 1)⟩,⟨Z906,(R Z4867 u32 32),Z906,Z906⟩,⟨(R u92 Z1668 92),(R (R Z5643 u56 56) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6713,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z3710,(R (R Z7711 u64 64) u128 128),(R u76 Z185 76)⟩,⟨(R Z1093 u93 93),(R (R Z5151 u32 32) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1892 45),(R Z5777 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,(R Z6962 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z360,Z4046,Z360,Z360⟩,⟨(R u23 Z1207 23),(R Z5268 u32 32),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2067,(R Z5994 u30 30),Z2067,Z2067⟩,⟨(R u113 Z2937 113),Z7223,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4664,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1412,Z5403,Z1412,Z1412⟩,⟨(R u107 Z2270 107),Z6352,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),(R Z7371 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7570,(R u65 Z34 65)⟩,⟨(R u23 Z954 23),(R Z5057 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1774,(R Z5671 u32 32),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3762,(R (R (R Z7796 u30 30) u64 64) u128 128),Z244⟩,⟨Z1124,(R Z5170 u78 78),Z1124,Z1124⟩,⟨Z1967,Z5809,Z1967,Z1967⟩,⟨(R Z2680 u120 120),(R Z7007 u30 30),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z389,Z4244,Z389,Z389⟩,⟨Z1278,Z5296,Z1278,Z1278⟩,⟨(R Z2101 u120 120),(R (R Z6098 u64 64) u128 128),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2973,(R (R Z7282 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z657 109),(R Z4753 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5440,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2310 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7409,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7614,(R u65 Z66 65)⟩,⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨(R u107 Z1828 107),Z5696,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨Z1140,Z5195,Z1140,Z1140⟩,⟨Z1992,Z5835,Z1992,Z1992⟩,⟨Z2734,(R (R Z7081 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4454 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1334 92),(R Z5342 u32 32),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2205,Z6206,Z2205,Z2205⟩,⟨Z2995,(R Z7308 u16 16),Z2995,Z2995⟩⟩,⟨⟨Z753,Z4778,Z753,Z753⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5504 u56 56) u120 120),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2327 109),(R Z6572 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),Z7436,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1027,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1875,(R Z5760 u32 32),Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3878,Z331,Z331⟩,⟨(R u23 Z1158 23),(R Z5237 u32 32),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2041,(R (R Z5864 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2784 u120 120),(R (R Z7179 u16 16) u30 30),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4574 u32 32) u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1371,Z5362,Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6294,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),(R Z7335 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z820 76),Z4835,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1608,(R (R (R Z5613 u32 32) u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2360 109),Z6646,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,Z7481,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R Z7536 u30 30),(R u65 Z21 65)⟩,⟨Z921,Z4881,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5647 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u128 128),(R Z6732 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z194,Z3716,(R (R Z7729 u64 64) u128 128),Z194⟩,⟨Z1098,(R (R Z5155 u32 32) u78 78),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R Z5781 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,(R (R Z6970 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z369,(R (R Z4150 u32 32) u78 78),Z369,Z369⟩,⟨Z1239,(R Z5272 u32 32),Z1239,Z1239⟩,⟨Z2079,Z6012,Z2079,Z2079⟩,⟨Z2949,Z7236,Z2949,Z2949⟩⟩,⟨⟨(R u76 Z602 76),Z4700,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u92 Z1443 92),Z5407,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2274 107),Z6370,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3134 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R (R Z7577 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z982,(R Z5065 u78 78),Z982,Z982⟩,⟨Z1779,Z5681,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z6794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3771,(R (R Z7816 u64 64) u128 128),Z262⟩,⟨Z1128,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1976,Z5814,Z1976,Z1976⟩,⟨(R u49 Z2687 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z393,(R Z4274 u32 32),Z393,Z393⟩,⟨(R Z1302 u93 93),Z5301,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6114,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2979,(R (R Z7292 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z693 u16 16),(R Z4759 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5453,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3201,(R Z7414 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7628,(R u65 Z70 65)⟩,⟨Z1008,(R Z5087 u78 78),Z1008,Z1008⟩,⟨Z1849,Z5701,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6885 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1145,Z5202,Z1145,Z1145⟩,⟨Z1996,(R (R Z5848 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2759,Z7112,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,Z5346,Z1340,Z1340⟩,⟨(R u43 Z2213 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z7317 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z767,(R Z4789 u32 32),Z767,Z767⟩,⟨Z1572,Z5590,Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z6588 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3248,(R (R Z7443 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R (R Z7672 u64 64) u128 128),Z160⟩,⟨Z1031,(R (R Z5128 u32 32) u78 78),Z1031,Z1031⟩,⟨Z1879,(R (R (R Z5764 u32 32) u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z6930 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨(R u23 Z1162 23),Z5242,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2047,Z5868,Z2047,Z2047⟩,⟨(R u23 Z2807 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4580 u32 32),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1385 u28 28),(R (R (R Z5378 u32 32) u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6314 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7340 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z827 u78 78),Z4843,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1621 u93 93),Z5617,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6670 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3352,(R (R Z7488 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7551 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z930,Z4891,Z930,Z930⟩,⟨Z1742,(R Z5663 u32 32),Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z6764 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1105,(R Z5162 u78 78),Z1105,Z1105⟩,⟨Z1943,(R (R (R Z5785 u32 32) u56 56) u120 120),Z1943,Z1943⟩,⟨Z2669,Z6978,Z2669,Z2669⟩⟩,⟨⟨Z381,(R Z4166 u78 78),Z381,Z381⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5276 u32 32),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2086,(R (R Z6026 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2959,Z7242,Z2959,Z2959⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4712 u56 56) u120 120),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5411,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6382,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z7584,(R u1 Z42 1)⟩,⟨Z986,(R Z5070 u78 78),Z986,Z986⟩,⟨Z1784,Z5685,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6804,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z269,Z3799,(R (R Z7831 u64 64) u128 128),Z269⟩,⟨Z1132,(R Z5185 u78 78),Z1132,Z1132⟩,⟨Z1982,(R (R Z5824 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2713 113),(R Z7044 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z397,(R (R Z4298 u56 56) u120 120),Z397,Z397⟩,⟨Z1307,Z5306,Z1307,Z1307⟩,⟨Z2175,Z6138,Z2175,Z2175⟩,⟨Z2986,(R (R Z7298 u16 16) u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4763 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5484 u56 56) u120 120),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 Z2319 109),(R Z6498 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),Z7423,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,Z7635,(R u1 Z89 1)⟩,⟨Z1019,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1019,Z1019⟩,⟨Z1858,Z5705,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6904,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1150 23),Z5206,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2020,Z5854,Z2020,Z2020⟩,⟨Z2770,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z466,(R (R Z4500 u56 56) u120 120),Z466,Z466⟩,⟨(R u92 Z1346 92),Z5350,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2222 43),(R Z6238 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3028 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z775,Z4797,Z775,Z775⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5595,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),(R Z7459 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3682,(R (R Z7686 u64 64) u128 128),(R Z166 u12 12)⟩,⟨(R u92 Z1035 92),(R Z5133 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1883,(R Z5768 u32 32),Z1883,Z1883⟩,⟨(R u113 Z2613 113),Z6935,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3886,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1166 23),(R Z5248 u32 32),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2051,Z5872,Z2051,Z2051⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7193 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4584 u32 32),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1390 92),Z5391,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7345 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4847,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1653,Z5627,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,Z7501,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7563 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z934,(R (R Z4899 u56 56) u120 120),Z934,Z934⟩,⟨Z1768,(R Z5667 u32 32),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R Z6773 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3758,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1114,(R Z5166 u78 78),Z1114,Z1114⟩,⟨Z1959,(R (R Z5792 u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2676 u120 120),Z6988,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z385,(R Z4180 u78 78),Z385,Z385⟩,⟨(R Z1253 u120 120),(R (R Z5288 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2096 u120 120),(R Z6040 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2965,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5415,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2306 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7400,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R Z7602 u30 30),(R u65 Z62 65)⟩,⟨Z992,(R (R Z5078 u32 32) u78 78),Z992,Z992⟩,⟨(R u107 Z1815 107),Z5691,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z273,Z3813,(R (R Z7845 u64 64) u128 128),Z273⟩,⟨Z1136,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1136,Z1136⟩,⟨Z1988,Z5830,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7056 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,(R Z4430 u32 32),Z401,Z401⟩,⟨Z1327,Z5310,Z1327,Z1327⟩,⟨Z2201,(R (R Z6166 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2990,(R Z7303 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),(R Z4767 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1556,(R (R Z5499 u56 56) u120 120),Z1556,Z1556⟩,⟨(R u109 Z2323 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z7430,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7655 u30 30),(R u65 Z117 65)⟩,⟨(R u92 Z1023 92),(R (R Z5117 u32 32) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1867,(R Z5755 u32 32),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z6917 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3873,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),Z5217,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2029,(R (R Z5858 u56 56) u120 120),Z2029,Z2029⟩,⟨Z2780,(R Z7173 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z483 u12 12),(R Z4566 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1351,Z5357,Z1351,Z1351⟩,⟨(R u107 Z2226 107),(R Z6261 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R Z7330 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z810 76),Z4826,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u23 Z1590 23),(R Z5609 u32 32),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2339 45),Z6620,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,(R (R Z7467 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3691,(R Z7703 u30 30),(R u76 Z176 76)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5137 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1887,(R Z5773 u32 32),Z1887,Z1887⟩,⟨Z2626,Z6947,Z2626,Z2626⟩⟩,⟨⟨Z354,Z4004,Z354,Z354⟩,⟨(R u23 Z1172 23),(R (R Z5254 u56 56) u120 120),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2058,Z5972,Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4632,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1394 92),Z5395,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),Z6338,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u92 Z3094 92),(R (R Z7362 u16 16) u30 30),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4863 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R Z5634 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2435,(R (R Z6706 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3380,Z7510,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7520,(R u1 Z18 1)⟩,⟨Z907,(R (R Z4872 u56 56) u120 120),Z907,Z907⟩,⟨(R Z1675 u128 128),Z5644,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2476,(R Z6715 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z186,Z3712,Z7721,Z186⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5152 u32 32) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1898 45),(R Z5778 u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2650 u56 56),Z6964,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,(R Z4124 u78 78),Z363,Z363⟩,⟨Z1213,(R Z5269 u32 32),Z1213,Z1213⟩,⟨(R Z2072 u56 56),Z5998,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R (R Z7226 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4668,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 Z1440 92),(R (R Z5404 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2271 107),Z6356,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7374 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7571,Z35⟩,⟨Z960,(R Z5060 u78 78),Z960,Z960⟩,⟨Z1775,Z5675,Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z6781,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7807 u64 64) u128 128),Z247⟩,⟨Z1125,(R Z5171 u78 78),Z1125,Z1125⟩,⟨Z1969,(R (R Z5811 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2681,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z390,Z4262,Z390,Z390⟩,⟨Z1283,Z5298,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6100 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2975,(R (R Z7286 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z659 109),(R Z4755 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5449,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2311 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3189,(R (R Z7410 u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7617 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1001,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1830 107),(R (R Z5698 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3847,Z289,Z289⟩,⟨Z1142,Z5196,Z1142,Z1142⟩,⟨Z1993,(R (R Z5839 u56 56) u120 120),Z1993,Z1993⟩,⟨Z2754,(R Z7098 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),(R Z4474 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1335 92),Z5343,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2206,Z6214,Z2206,Z2206⟩,⟨Z2996,(R (R Z7311 u16 16) u30 30),Z2996,Z2996⟩⟩,⟨⟨Z756,Z4781,Z756,Z756⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5505 u56 56) u120 120),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2328 109),(R Z6574 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z7438,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,Z7663,(R u65 Z130 65)⟩,⟨Z1028,(R Z5124 u78 78),Z1028,Z1028⟩,⟨Z1876,(R Z5761 u32 32),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z6925 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,⟨(R u23 Z1159 23),Z5239,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2043,(R (R Z5865 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2785,(R Z7180 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4575 u32 32) u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1381 u28 28),(R Z5374 u32 32),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),Z6296,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3047,(R Z7337 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z821 76),Z4836,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1617,(R Z5614 u32 32),Z1617,Z1617⟩,⟨(R u109 Z2361 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R (R Z7482 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z7537 u30 30),(R u65 Z22 65)⟩,⟨Z926,Z4882,Z926,Z926⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u128 128),Z6736,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R (R Z7731 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1099,(R (R Z5156 u32 32) u78 78),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z5782 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R Z6973 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z372,(R (R Z4152 u32 32) u78 78),Z372,Z372⟩,⟨Z1241,(R (R (R Z5273 u32 32) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2080,Z6014,Z2080,Z2080⟩,⟨Z2950,(R (R Z7237 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4702,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u92 Z1444 92),(R (R Z5408 u56 56) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6374,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3137 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R Z7579 u30 30),(R u1 Z39 1)⟩,⟨(R Z983 u87 87),(R Z5067 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,Z5682,Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3773,(R (R Z7817 u64 64) u128 128),Z263⟩,⟨Z1129,(R Z5180 u78 78),Z1129,Z1129⟩,⟨Z1979,Z5815,Z1979,Z1979⟩,⟨(R u49 Z2688 49),Z7032,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z394,Z4288,Z394,Z394⟩,⟨Z1304,(R (R Z5303 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6120,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2983,(R Z7294 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4760 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1461 92),(R (R (R Z5469 u32 32) u56 56) u120 120),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 Z2315 109),Z6484,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3202,Z7415,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R (R Z7629 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1016,(R Z5093 u78 78),Z1016,Z1016⟩,⟨Z1850,(R (R Z5702 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6889,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨Z2006,Z5850,Z2006,Z2006⟩,⟨(R Z2760 u56 56),(R (R Z7117 u64 64) u128 128),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4488,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,Z5347,Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z772,Z4794,Z772,Z772⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5592,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2332 45),(R Z6590 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3250,(R Z7455 u30 30),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,(R (R Z7681 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R u92 Z1032 92),(R Z5129 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1880,(R Z5765 u32 32),Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3883,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1163 23),(R (R Z5243 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2048,(R (R Z5869 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2827,Z7188,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z531 43),(R Z4581 u32 32),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1387 92),(R Z5379 u32 32),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2239 107),(R Z6316 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7341 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4844,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5619,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7556 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z931,Z4892,Z931,Z931⟩,⟨Z1754,(R Z5664 u32 32),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z6766 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1107,(R Z5163 u78 78),Z1107,Z1107⟩,⟨Z1953,(R Z5786 u32 32),Z1953,Z1953⟩,⟨Z2670,Z6980,Z2670,Z2670⟩⟩,⟨⟨Z382,(R Z4168 u78 78),Z382,Z382⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5281 u56 56) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2088,(R (R Z6028 u64 64) u128 128),Z2088,Z2088⟩,⟨Z2960,(R (R Z7247 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4716 u56 56) u120 120),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u92 Z1448 92),(R (R Z5412 u56 56) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R (R Z7587 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z988 u87 87),(R Z5071 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),Z5686,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R (R Z6805 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z270,Z3800,(R (R Z7836 u64 64) u128 128),Z270⟩,⟨Z1133,(R Z5186 u78 78),Z1133,Z1133⟩,⟨Z1983,Z5825,Z1983,Z1983⟩,⟨(R u113 Z2714 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z4322,Z398,Z398⟩,⟨Z1315,(R (R Z5307 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨Z2987,(R Z7299 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z724,(R (R (R Z4764 u56 56) u78 78) u120 120),Z724,Z724⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5490 u56 56) u120 120),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 Z2320 109),Z6506,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),(R Z7425 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7639,(R u1 Z91 1)⟩,⟨(R u92 Z1020 92),(R Z5099 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1862,Z5706,Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6905,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u23 Z1151 23),Z5207,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2021,Z5855,Z2021,Z2021⟩,⟨Z2777,(R (R Z7157 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z469,Z4504,Z469,Z469⟩,⟨(R u92 Z1347 92),Z5351,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2223 43),(R Z6244 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3031 107),(R Z7325 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z776,Z4806,Z776,Z776⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5596,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3683,(R (R Z7687 u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1038,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1038,Z1038⟩,⟨Z1884,(R Z5769 u32 32),Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z6937 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z3979 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1167 23),Z5250,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨(R (R Z2837 u87 87) u120 120),Z7194,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4586 u32 32),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1391 92),Z5392,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2243 43),Z6330,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u92 Z3082 92),(R Z7349 u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4860 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,(R (R Z5628 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6694,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3373,(R Z7503 u30 30),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7566 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z936,(R (R Z4900 u56 56) u120 120),Z936,Z936⟩,⟨Z1770,(R (R (R Z5668 u32 32) u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6774 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R Z7792 u30 30),(R u65 Z232 65)⟩,⟨(R Z1119 u30 30),(R Z5167 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1962,(R (R Z5798 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2677 u120 120),(R (R Z6991 u64 64) u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z386,(R Z4188 u78 78),Z386,Z386⟩,⟨Z1254,Z5289,Z1254,Z1254⟩,⟨(R Z2098 u120 120),Z6058,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2970,Z7270,Z2970,Z2970⟩⟩,⟨⟨(R u45 Z622 45),Z4728,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1452 92),Z5437,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2307 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7402 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z993,(R Z5080 u78 78),Z993,Z993⟩,⟨(R u107 Z1818 107),Z5693,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3816,(R (R Z7848 u64 64) u128 128),Z276⟩,⟨Z1137,(R Z5190 u78 78),Z1137,Z1137⟩,⟨Z1989,(R (R Z5832 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z7065 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z402,(R Z4432 u32 32),Z402,Z402⟩,⟨(R (R Z1328 u28 28) u30 30),Z5311,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2202,(R Z6170 u16 16),Z2202,Z2202⟩,⟨Z2991,(R Z7305 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R Z749 u16 16),Z4768,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1558,Z5500,Z1558,Z1558⟩,⟨(R u109 Z2324 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3210 u128 128),Z7432,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R Z7656 u30 30),(R u65 Z125 65)⟩,⟨(R u92 Z1024 92),(R Z5118 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1869,(R Z5756 u32 32),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z6918 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3874,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1155 23),Z5219,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2032,(R (R Z5859 u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2781 u120 120),(R Z7175 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4570 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1353,Z5358,Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R Z6282 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z811,(R Z4828 u32 32),Z811,Z811⟩,⟨Z1591,(R Z5610 u32 32),Z1591,Z1591⟩,⟨(R u109 Z2356 109),Z6622,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R (R Z7473 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3694,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u76 Z178 76)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5148 u32 32) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1888,(R Z5774 u32 32),Z1888,Z1888⟩,⟨Z2628,(R Z6950 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z356,(R Z4010 u32 32),Z356,Z356⟩,⟨Z1201,Z5255,Z1201,Z1201⟩,⟨Z2060,Z5974,Z2060,Z2060⟩,⟨(R u113 Z2924 113),Z7210,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4636 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1395 92),Z5398,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2248 43),Z6342,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u92 Z3098 92),(R (R Z7366 u16 16) u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z894,(R (R (R Z4864 u32 32) u56 56) u120 120),Z894,Z894⟩,⟨(R u92 Z1662 92),Z5638,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R Z2457 u16 16),(R (R Z6708 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3395,(R (R Z7511 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33854 ok33854)
