import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 8560145037491505184828) (lf 57349)) (node (lf 26940786647049) (lf 8855446045267516456984) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 8855392024062220468288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 792711603501269006) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060971) (lf 1080987063388209180) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300615) (lf 1004417075643023374) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639370194860933196) (lf 801730904363253796) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1220629) (lf 1080953531370700830) (lf 1220629) (lf 1220629)) (node (lf 11363464596172407341076) (lf 8264979106917989695528) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 679959) (lf 936836692550746120) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 8707655926492527198244) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 15033172014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 6567707499954620760076) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 9002866885365735079978) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7674728344649111994430) (lf 1335443)) (node (lf 97318121808009) (lf 864783491727163420) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 116561655005256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 8560136005003482988558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585039) (lf 1008893184392413214) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412365) (lf 950362886474530852) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 96767761121328) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910023) (lf 1597486) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322663) (lf 11274911784) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 765686707202113544) (lf 2023575) (lf 2023575)) (node (lf 1117028513516142774) (lf 1062939679261130788) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 106113677910169) (lf 10200776728) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244511) (lf 1116992771199696950) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890896033) (lf 6936741460621285212172) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424537) (lf 1098975073886732336) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 136347495284764) (lf 12550758539) (lf 12550758539)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 855771900063236116) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301854223) (lf 89620801110044) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 127558314950712) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210993) (lf 127554087092280) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330573028832560988180) (lf 12483584058) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 900822184887795758) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 855758700152291336) (lf 14564368537) (lf 14564368537)) (node (lf 8255266875) (lf 801731996895559718) (lf 8255266875) (lf 8255266875))) (node (node (lf 1466531) (lf 83567984361496) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 8855301948771138011194) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 7674692288364302270476) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 9003083061446384140336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 15906250917) (lf 1008911876090232860) (lf 15906250917) (lf 15906250917)) (node (lf 59928551710789) (lf 116007603994632) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 801722101290909716) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435924489) (lf 131954482479132) (lf 5435924489) (lf 5435924489)) (node (lf 4094058533) (lf 123155906297886) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 639585917635510280) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 6272640672762163413028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1946378259) (lf 116561319460940) (lf 1946378259) (lf 1946378259)) (node (lf 34638576115755) (lf 13422362670) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 8781505937789120135176) (lf 1810643) (lf 1810643)) (node (lf 134156258083004) (lf 8560090984400371990570) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1035927981128999074) (lf 864774696439644184) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691323553) (lf 131953878499386) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693637) (lf 6567779558648170446862) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 9003056040948131495986) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3326269) (lf 7674728343549600366652) (lf 1106053)) (node (lf 57727112224777) (lf 819741997224149020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404162) (lf 123158187999296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 6936777490517815869454) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 16107044892) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 950357387842568212) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 936838893184614436) (lf 16175177957) (lf 16175177957))) (node (node (lf 5704491029) (lf 878301994170105896) (lf 5704491029) (lf 5704491029)) (node (lf 31339772796967) (lf 7822284270745919422504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 6567779555349635563528) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 6936777502612443775012) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 16107724912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575931) (lf 7084387493895012302902) (lf 4362575931) (lf 4362575931)) (node (lf 6241755165) (lf 792721504743063564) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 801737494453698608) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3342661) (lf 8781713133058793504830) (lf 872488965)) (node (lf 792726454291169416) (lf 1008898681950502940) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 136352864600136) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8781505941087655018510) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 107212584484888) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 7084369466302363254814) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 950362886608748582) (lf 5436465225) (lf 5436465225)) (node (lf 131957436268750) (lf 1071953479075741744) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10671562903) (lf 954870335600754742) (lf 10671562903) (lf 10671562903)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 8781415865796572561416) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 7674692301558441803812) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105563922088088) (lf 86871619387416) (lf 105563922088088) (lf 105563922088088)) (node (lf 34638576148527) (lf 8265096208204882935862) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714698912) (lf 801717703244398604) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375389) (lf 8560136023695180660784) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 11879669925) (lf 900819985864507420) (lf 11879669925) (lf 11879669925)) (node (lf 119311039013001) (lf 8855446078252865290324) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 1098966279941685268) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394254614662) (lf 13086605340) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319406406267060242) (lf 7822320294045380313118) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1080987069898670280) (lf 1062972120223285308) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 936852087324147772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520954929301) (lf 954870336271843392) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 1008908577555300398) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 1062924286098341896) (lf 16711885001) (lf 16711885001)) (node (lf 16846315707) (lf 1044926379994841126) (lf 16846315707) (lf 16846315707))) (node (node (lf 15369314469) (lf 10200924184) (lf 15369314469) (lf 15369314469)) (node (lf 1581121) (lf 109963645616186) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 7674728317161321299980) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1044932977064607794) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 12684927117) (lf 1080973869248479260) (lf 12684927117) (lf 12684927117)) (node (lf 59928820162573) (lf 950373879711924232) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 8560090972305744085012) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457404407816) (lf 548892) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 7852154917) (lf 864783491727212584) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771141) (lf 8781289765007005958152) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587536) (lf 6936723459416915230756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 1597516) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 136347495530542) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827019) (lf 8781587002582412951560) (lf 1827019) (lf 1827019)) (node (lf 7584096321) (lf 936842186350592042) (lf 7584096321) (lf 7584096321))) (node (node (lf 1384489) (lf 8855301930079440338968) (lf 1384489) (lf 1384489)) (node (lf 106115624206496) (lf 7822320312737077985344) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 8707601871202370748430) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 882808885621522488) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3326271) (lf 8560226102284798001212) (lf 1597573)) (node (lf 57728185999369) (lf 927828389891653660) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 927851479636213832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 855761998687174670) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 7379454321087469649950) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 122606553661476) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 846768000148668454) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 1080956277062172707) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 105564391079976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 8560027915313891016712) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 8560090981101837107236) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282391) (lf 819738698689249304) (lf 105014166282391) (lf 105014166282391)) (node (lf 1423172670715281436) (lf 864791189114060854) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 794719) (lf 855771899526365196) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8781451916583824146480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8781713142954398154832) (lf 2483134469)) (node (lf 1044931881915957384) (lf 102258474074140) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485877768) (lf 14227767372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 8707908115977032499214) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167620109) (lf 878307490654584856) (lf 5167620109) (lf 5167620109)) (node (lf 7583703081) (lf 7084387480700872769566) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418185) (lf 950362887279837232) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 855781796473192498) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 131952670539816) (lf 3825655849) (lf 3825655849)) (node (lf 8120967257) (lf 7674638242969750470664) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238745) (lf 9002857874867945439268) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123158188531864) (lf 7379454317788934766616) (lf 123158188531864) (lf 123158188531864)) (node (lf 11732417495893935570990) (lf 123157516910646) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 876647) (lf 882782497342423052) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 8560226095687728234544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 12684976293) (lf 864793387331960860) (lf 12684976293) (lf 12684976293)) (node (lf 8560226109437932765320) (lf 136353669906516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 6936714443421567451156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927828394254614662) (lf 107215269134364) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089973376620322978) (lf 1116979577060163614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 5460866824533992112136) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584161873) (lf 1098981673909780540) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307817394313) (lf 109964249628744) (lf 119307817394313) (lf 119307817394313)) (node (lf 94300641436780481776779288) (lf 927847081589604398) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 761931) (lf 7231970428395444469768) (lf 761931) (lf 761931)) (node (lf 16443613405) (lf 8560136018197622521894) (lf 16443613405) (lf 16443613405))) (node (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592305) (lf 12482871354) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 720657313769357326) (lf 1597603) (lf 1597603)) (node (lf 3227943) (lf 7231970451485188653106) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899151881) (lf 3178857) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877965000868) (lf 123151745384476) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947084) (lf 122606285062156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 936830091722686484) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 878301993499017246) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 1080956277062221864) (lf 7852236857) (lf 7852236857)) (node (lf 9003002018649834406084) (lf 7231790284410349322248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 6567806592340562624548) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550627467) (lf 1080980471888609364) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 1117005965339246638) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 6272532573176966791180) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 7010609518202224869418) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 109961363914776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 109964048269376) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6494019603950962294798) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 1071960072789655608) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8781695117560772362300) (lf 1597575)) (node (lf 128104447402149) (lf 10603446300) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 13422395464) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1071934784022183950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 9150341752166807830558) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 122608298491966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666798638) (lf 1044928582776586282) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 116558434312324) (lf 13087604776) (lf 116558434312324) (lf 116558434312324)) (node (lf 135802505322675) (lf 8855337967672552390696) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023647) (lf 7010510420318724866056) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 846766893926121508) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191075032088930599054) (lf 927825091356753944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581245) (lf 105565330604086) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 6936714439023520940044) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 936845484885475376) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 113254932529180) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128107132035271) (lf 1117024657037197388) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 792721505279934484) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301723147) (lf 954870333587488792) (lf 5301723147) (lf 5301723147)) (node (lf 16174686377) (lf 9150422816960100646942) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 950362887414054962) (lf 7583965261) (lf 7583965261)) (node (lf 7584211049) (lf 103364830920760) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 1008906378532012078) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 6936777487219280986120) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 6936741474914936373286) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 417827) (lf 8855193843688383250456) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 864793388137316410) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 1071933684510556172) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 8707908134668730171440) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 15906349227) (lf 900825483422728220) (lf 15906349227) (lf 15906349227)) (node (lf 5302231115) (lf 136355548954736) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 6936723450620822208532) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288457225) (lf 116559171977244) (lf 3288457225) (lf 3288457225)) (node (lf 4094107699) (lf 8265096195010743402526) (lf 4094107699) (lf 4094107699)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 1062977066146562152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972865490711134344) (lf 1080973874818842696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 67624193466427) (lf 1116998268757737518) (lf 67624193466427) (lf 67624193466427)) (node (lf 614427) (lf 8781496930589865377800) (lf 614427) (lf 614427)) (node (lf 137455329968316) (lf 792726996664057898) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 88859811120682653817520134) (lf 8264979098121896673304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543153) (lf 9150539925943575281722) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 855771899660582926) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 9002857882564526833714) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001325703) (lf 3178861) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877964951692) (lf 13825064988) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364644900102929465414) (lf 122606285078542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 8560136008302017871892) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 100066832859176) (lf 4093943829) (lf 4093943829)) (node (lf 729159) (lf 792721504474628104) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 6567833613938326896676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 1117009263874179118) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 8559928838321111941132) (lf 2056347) (lf 2056347)) (node (lf 3227907) (lf 8707709972986590625834) (lf 3227907) (lf 3227907))) (node (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 55530505183301) (lf 12885524544) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 8560054940210190172174) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 1062977062656868408) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 8707718990081450033212) (lf 90119)) (node (lf 57727649128485) (lf 123155503644696) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 6936768483318561112078) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309476966532) (lf 3162479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994343) (lf 1117015860944044060) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967755) (lf 1071972719321268238) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639371844329701452) (lf 90170691354660) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 1946361877) (lf 1080971123556745246) (lf 1946361877) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 102265856147496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 974919) (lf 1044923083607834632) (lf 974919) (lf 974919)) (node (lf 8121131093) (lf 8781442902787499622436) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960965571011592206) (lf 16107044899) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 1117024657037197358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321693) (lf 6936642381429482881036) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 8707908131370195288106) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3195205) (lf 8560172060188781084734) (lf 1597587)) (node (lf 128104984289445) (lf 900812289282998300) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 8707709957593427836942) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3178881) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1080950779504082974) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1004407181514620964) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796814) (lf 846773497706807344) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 878307492667850806) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 7822347321140702724136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 6936741458422261956616) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 1098968476816965668) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 6198817661073102192664) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356211759) (lf 12214435894) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622460577) (lf 7674611223571009454092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473689) (lf 7010609521500759752752) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 15772115115) (lf 376860) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906181) (lf 123159127523406) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 882793497827508244) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 107212987154460) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 8855301933377975222302) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 1044951124644003900) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 129753110380600) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120705081) (lf 102259682132014) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 882780298319167496) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 7010564480006927826982) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 927825091356901400) (lf 1351717) (lf 1351717)) (node (lf 105565935583390) (lf 105565599039546) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990887) (lf 8560136003903971360780) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 846774590507515954) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 12685025421) (lf 1080969471201902620) (lf 12685025421) (lf 12685025421)) (node (lf 42336231399437) (lf 122604673761288) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 6936777493816350752788) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219405) (lf 136352529055772) (lf 5436219405) (lf 5436219405)) (node (lf 4094058517) (lf 9150666011339979096094) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400632900) (lf 6936615357632695353352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 6494001601647080685604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946378251) (lf 123158389325900) (lf 1946378251) (lf 1946378251)) (node (lf 94902964506261946789871642) (lf 113254932774958) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810635) (lf 7674728314962298044424) (lf 1810635) (lf 1810635)) (node (lf 8121098337) (lf 8707664936990316838954) (lf 8121098337) (lf 8121098337))) (node (node (lf 1035920284480454790) (lf 7600923333064909127704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557105825) (lf 136351925076026) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693605) (lf 738668407972724750) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 9003074055346641010738) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3211583) (lf 8560172059089269456956) (lf 1138821)) (node (lf 31339370061833) (lf 837756396002066460) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 9150666030031676768320) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 8707664921597154050062) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812294652502150) (lf 3342703) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123601455) (lf 16643981340) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967695) (lf 116008409301012) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 1044925284241702948) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108257235091) (lf 878307491728326696) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 8265006128515753967656) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827033) (lf 738665109437841416) (lf 1827033) (lf 1827033)) (node (lf 16712114405) (lf 7010564478907416199204) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 16644595832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026781) (lf 8264979114614571089974) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305045) (lf 801728703997820940) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 6936777509209513541680) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 9003083069142965534782) (lf 1409359877)) (node (lf 1044931881915957412) (lf 1080956277062172700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874249) (lf 1080977167783411788) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 7674728318260832927758) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1946263563) (lf 878288798956634136) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446959) (lf 8264961087021922041886) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223439) (lf 1004417077522071594) (lf 6510223439) (lf 6510223439)) (node (lf 131957436235982) (lf 1098975076840013872) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220062870) (lf 8855446054063609479208) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 792708304966385672) (lf 8120901717) (lf 8120901717)) (node (lf 8121032761) (lf 8560136017098110894116) (lf 8121032761) (lf 8121032761))) (node (node (lf 123156108132504) (lf 756688303369289752) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576148511) (lf 9150539923744552026166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976446263456) (lf 9002812825677532119052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391773) (lf 8707709976285125509168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 12685025451) (lf 1008906378532012060) (lf 12685025451) (lf 12685025451)) (node (lf 128107132035209) (lf 9150593983432754987092) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 6493992585651732906004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113259295359110) (lf 100066497314844) (lf 113259295359110) (lf 113259295359110)) (node (lf 102816619585683) (lf 8855337962174994251806) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159329751240) (lf 1071972722408276028) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584194641) (lf 1044938478381236284) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520954929289) (lf 1080971125838446656) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953443865) (lf 1116994970222805038) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 1071931485487300616) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 7010609516003201613862) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369281669) (lf 7084369463003828371480) (lf 15369281669) (lf 15369281669)) (node (lf 4362592317) (lf 1008908577555447866) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 8707800028486463782924) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1062947375842525234) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899020807) (lf 3539297) (lf 4899020807) (lf 4899020807)) (node (lf 15906349221) (lf 1117002666804314140) (lf 15906349221) (lf 15906349221)) (node (lf 51132458639373) (lf 1004417075240370184) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226124) (lf 1597468) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7852154901) (lf 92364077383720) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771093) (lf 720657313366704136) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587504) (lf 7010510435711887654948) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579275) (lf 1008919579315667022) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 622638) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415)) (node (lf 211114286514240) (lf 1044928579018096682) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 26940786663461) (lf 9150449835259330035736) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115489988768) (lf 8265042170506912530496) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906709733) (lf 747675607227482126) (lf 15906709733) (lf 15906709733)) (node (lf 3227955) (lf 936852081955274808) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8707800054874742849596) (lf 1138823)) (node (lf 89464347826477860678565896) (lf 1008893184392282140) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 1008916274136842312) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 936826793187803150) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 7822176178857304195102) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 122607493185586) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 1071947981517602854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558434312338) (lf 1080956280485314600) (lf 116558434312338) (lf 116558434312338)) (node (lf 93696104730989123407757334) (lf 900812289551695912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 8707664933691781955620) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 105014166282383) (lf 837753097467166744) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953559227) (lf 7822284278442500816950) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 936836692819181580) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 9002812845468741419056) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 8781713156148537688168) (lf 4630618117)) (node (lf 1044931881915941000) (lf 105557411610652) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99135754527527676485861384) (lf 1080987063388209228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 738678309751390228) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797112474035109892) (lf 900827138058944536) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7583834161) (lf 7822257243650597011486) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 1044951123838697520) (lf 5436448841) (lf 5436448841)) (node (lf 7584211053) (lf 936846589766008882) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546503) (lf 900822190994817082) (lf 10671546503) (lf 10671546503)) (node (lf 3825655833) (lf 136350717116456) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 8560081958509419560968) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933528) (lf 8560226089090658467876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 303139) (lf 756688305382555672) (lf 303139) (lf 303139)) (node (lf 11732412989545260630046) (lf 131953610063926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 942183) (lf 936825693676175372) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 8707800048277673082928) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 11476967565) (lf 1008908577555300380) (lf 11476967565) (lf 11476967565)) (node (lf 8560262138234951729288) (lf 9150666047623862812768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063144) (lf 7010501419716539875348) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739465) (lf 109964249595932) (lf 1006739465) (lf 1006739465)) (node (lf 1089971177395601554) (lf 10603823134) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131956429430984) (lf 720652915320127496) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584161841) (lf 1044939577892864062) (lf 7584161841) (lf 7584161841))) (node (node (lf 720660063086346376) (lf 927851487487967304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 954868679756480558) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 7674692286165279014920) (lf 1007709) (lf 1007709)) (node (lf 16443613373) (lf 8707709970787567370278) (lf 16443613373) (lf 16443613373))) (node (node (lf 88858040197222780681601030) (lf 7084387477402337886232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222010417) (lf 7822347331036307374138) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 7010429358823966933006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7674692309255023198258) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899282953) (lf 3211625) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280492531852) (lf 131948912148508) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939109294114897932) (lf 846753701330124812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1098959680723943444) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 3825508373) (lf 1116985074618056744) (lf 3825508373) (lf 3825508373)) (node (lf 8117540287063797563540) (lf 7674512142180183867400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 765702100364902436) (lf 1990771) (lf 1990771))) (node (node (lf 837756402512576650) (lf 14227767331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 13825065006) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 639588116658765836) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 7231970447087142141994) (lf 3187075) (lf 3187075))) (node (node (lf 31339370061863) (lf 1116976278525280280) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 1008911876090331200) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 765690005736996878) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 1098981670956531768) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 9003056046445689634876) (lf 1204363)) (node (lf 97318121824393) (lf 92362064068636) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 7822347338732888768584) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 7010609502809062080526) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 92369580261406) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 1004399484933111844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143398363182) (lf 1062942981286101034) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 107214597963822) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 109962437656616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 7674593206973476683784) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 855774093315080228) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843104918) (lf 954846689523630104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 9002749775282748817420) (lf 1826975) (lf 1826975)) (node (lf 3522833) (lf 1044931877552980016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 116553870065692) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595147913) (lf 16107044940) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 801728704534691860) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3154239495) (lf 1008913529116033048) (lf 3154239495) (lf 3154239495)) (node (lf 16174817457) (lf 102265185058846) (lf 16174817457) (lf 16174817457)) (node (lf 6510223433) (lf 1004407182454145074) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 104464342564920) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 1116994973108994106) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1116992771199516718) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 7674647250169005228040) (lf 15101272277) (lf 15101272277)) (node (lf 136905708339416) (lf 792724797640802342) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1351843) (lf 9150341748868272947224) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 7600923351756606799930) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1098955282677432332) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 8781695110963702595632) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 105558217064476) (lf 15906201741) (lf 15906201741)) (node (lf 15772278987) (lf 630578720192692232) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 6567833605142233874452) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435940873) (lf 116561319460892) (lf 5435940873) (lf 5435940873)) (node (lf 3825623077) (lf 9150539910550412492830) (lf 3825623077) (lf 3825623077)) (node (lf 1990867) (lf 5460875831733246869512) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 1071984265401319528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972865490711117960) (lf 13423370312) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064487979) (lf 12885426222) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 7231979435594699227144) (lf 1007643) (lf 1007643)) (node (lf 137455329837244) (lf 6936768498711723900970) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 127005875314855) (lf 9150422813661565763608) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 116560715481146) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 936836692953399310) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 8707718984583891894322) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370119) (lf 3195245) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349415) (lf 1008922871206674460) (lf 26941189349415) (lf 26941189349415)) (node (lf 100948774286038799349235726) (lf 116008006647822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639371844329750628) (lf 8707709960891962720276) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 7084387486198430908456) (lf 7852236837) (lf 7852236837)) (node (lf 974937) (lf 87970057486344) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 792723698129174564) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 1080987068958376032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7010609527555859234970) (lf 14227767342) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956932425629850) (lf 8781289767206029213708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3252619) (lf 8781496949281563050026) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 8265096191712208519192) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336097181701) (lf 9150512907644345892928) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 8707628892800135020558) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 1099008059235991608) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 8781505966376422457404) (lf 155659)) (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 7674638246268285353998) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3211631) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 15033171996) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 116009215361044) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177963) (lf 846766900637040676) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950965997588) (lf 7379562412976084877352) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 581655) (lf 6125057697579801018376) (lf 581655) (lf 581655)) (node (lf 7852564565) (lf 9002803831672416895012) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613777399830) (lf 16107462768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 16107044910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 7674512144379207122956) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 9003056036550084984874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 8560226103384309628990) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 92364077334556) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 8781496933888400261134) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3244417) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 1116979577059917854) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 1044957720103157796) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268774) (lf 1044931881311469616) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3691241495) (lf 900827140072210486) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161190) (lf 8265096200508301541416) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 7010528434717234380808) (lf 1777753) (lf 1777753)) (node (lf 8121131113) (lf 7010609514903689986084) (lf 8121131113) (lf 8121131113))) (node (node (lf 123708011454623) (lf 6715326495137909162008) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211743) (lf 9150512902146787754038) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764496) (lf 792710503989641228) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490073) (lf 7231970450385677025328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 837769590141796380) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 131955220676686) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 1044923084413141012) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 107213658325020) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840787) (lf 9150449838557864919070) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353743) (lf 1044957721713770556) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194665) (lf 134151156957240) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573028832560988168) (lf 900827140743299136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 927843783054671918) (lf 3825541145) (lf 3825541145)) (node (lf 16711950553) (lf 936823494652919816) (lf 16711950553) (lf 16711950553)) (node (lf 2056427) (lf 846767993437749286) (lf 2056427) (lf 2056427))) (node (node (lf 10773348921001831055364) (lf 1080947480969199640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105565935550622) (lf 7600959380553625829434) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 8707709956493916209164) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 855781789896474674) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 15906349233) (lf 1116998268757737500) (lf 15906349233) (lf 15906349233)) (node (lf 59928820162629) (lf 950362884595482632) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7010564470111323176980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 286748) (lf 5436219401) (lf 5436219401)) (node (lf 7852236851) (lf 131951999451166) (lf 7852236851) (lf 7852236851)) (node (lf 102762089264516544363790356) (lf 7010402333927667777544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 6567788577942053109796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959660571) (lf 622627) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 123151745384494) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413)) (node (lf 8121098305) (lf 9002812842170206535722) (lf 8121098305) (lf 8121098305))) (node (node (lf 8486322021408760414342) (lf 7822284261949826400280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304816) (lf 900825483691229248) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 6936714440123032567822) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 9003083062545895768114) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 8707746011679214305340) (lf 1204357)) (node (lf 57728186064937) (lf 864777994168942620) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 9002812826777043746830) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502148) (lf 3482023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060943) (lf 756691601904173086) (lf 61026184060943) (lf 61026184060943)) (node (lf 113813078204559) (lf 950362885400789012) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974509) (lf 1098968479770247204) (lf 1974509) (lf 1974509))) (node (node (lf 117108257235077) (lf 900827139132686376) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 8855301938875533361192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777863) (lf 6936714436824497684488) (lf 1777863) (lf 1777863)) (node (lf 16712114389) (lf 7231925407792333471780) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 711652306021744664) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124061) (lf 9150422830154240180278) (lf 4094124061) (lf 4094124061)) (node (lf 1843421) (lf 87970325921804) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 7674647272159237783600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 8707908152260916215888) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 11274616860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 1117005965339246668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487591464) (lf 8707800029585975410702) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5167489035) (lf 878301993096364056) (lf 5167489035) (lf 5167489035)) (node (lf 7583703087) (lf 9150404802561591132190) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 116010288349232) (lf 7583965263) (lf 7583965263)) (node (lf 131407344877774) (lf 97867272749106) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282175639) (lf 12215148598) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 6936768480020026228744) (lf 5973385241) (lf 5973385241)) (node (lf 113643491687329514818043960) (lf 8707709969688055742500) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1008911880453079192) (lf 6715371531134182948888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 34638576082975) (lf 116560447045686) (lf 34638576082975) (lf 34638576082975)) (node (lf 843877) (lf 846753699786588172) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 8781496952580097933360) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 11879669901) (lf 1116992771199516700) (lf 11879669901) (lf 11879669901)) (node (lf 8560262142083443769540) (lf 123159530176596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 6567779561946705330196) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113260302033034) (lf 107214597963804) (lf 113260302033034) (lf 113260302033034)) (node (lf 133603213631667) (lf 9150485867354883948574) (lf 133603213631667) (lf 133603213631667)) (node (lf 131955422773448) (lf 1071979320820219984) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584194609) (lf 1062952876890751036) (lf 7584194609) (lf 7584194609))) (node (node (lf 88520954912905) (lf 12886237248) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023577) (lf 12482723886) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711884953) (lf 1098953083654176776) (lf 16711884953) (lf 16711884953)) (node (lf 16846332141) (lf 7231970444888118886438) (lf 16846332141) (lf 16846332141))) (node (node (lf 1026913085091496068) (lf 8264961083723387158552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356228145) (lf 1080966172667117626) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 8781587004781436207116) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 1098976173398360114) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1677795333) (lf 3162467) (lf 1677795333) (lf 1677795333)) (node (lf 15906152589) (lf 13422362652) (lf 15906152589) (lf 15906152589)) (node (lf 59928551661581) (lf 1071972718918615048) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 846758097833099284) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331226120) (lf 107212987285534) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4094107685) (lf 954855485616799784) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206549) (lf 666607515399782408) (lf 134705007206549) (lf 134705007206549)) (node (lf 1085498367919390896) (lf 7674593222366639472676) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550660251) (lf 13826023502) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648939) (lf 954876376337989678) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 720654015100207116) (lf 1826971) (lf 1826971)) (node (lf 211114286383168) (lf 1062942977796014122) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 31338833174565) (lf 105563317338136) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 6936723447322287325198) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 1044938474622779448) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8781587031169715273788) (lf 1204359)) (node (lf 97318121824421) (lf 1080950779503951900) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 1080973869248512072) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1044913185855307790) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743823) (lf 8264898036627138740254) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 14161281080) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503521126143666995246) (lf 93469226237994) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954846693886673028) (lf 1080956277062393896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 7822320299542938452008) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 747672308692598792) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 8781451909986754379812) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014032031887) (lf 864774695634042904) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559227) (lf 8265006136212335362102) (lf 12953559227) (lf 12953559227)) (node (lf 778271) (lf 6567779557548658819084) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 846773490995888176) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 109955994992668) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1117015860944044108) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 747685509006147604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9463480452) (lf 107212584878104) (lf 9463480452) (lf 9463480452)) (node (lf 11216124835161333678120) (lf 8264979101420431556638) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192781) (lf 1044957720908464176) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1062947379332612146) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 107214866579514) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 837769590141796398) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 8781442887394336833544) (lf 8120901705) (lf 8120901705)) (node (lf 136905708437736) (lf 9002947946860493013028) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 319523) (lf 7822176175558769311768) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 136351656640566) (lf 106115691405495) (lf 106115691405495)) (node (lf 843843) (lf 1044912086343680012) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 8781587024572645507120) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 15906201765) (lf 1116994970222805020) (lf 15906201765) (lf 15906201765)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 7674584206371291693076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288457229) (lf 10939367452) (lf 3288457229) (lf 3288457229)) (node (lf 1089973376418857106) (lf 7822347315643144585246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 630578718380752904) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 1098982773421408318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972865490711134356) (lf 954873085252239432) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638710399027) (lf 1008911876090232878) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 8560136001704948105224) (lf 761883) (lf 761883)) (node (lf 16443482301) (lf 8781496947082539794470) (lf 16443482301) (lf 16443482301))) (node (node (lf 88859811120685952419553314) (lf 837753098675372056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575929) (lf 113262180548666) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 792721504877281294) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 8560136024794692288562) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3228009) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877965000844) (lf 136347495530524) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1695823) (lf 846753702135431180) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7010609506107596963860) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 7852204069) (lf 11274666024) (lf 7852204069) (lf 7852204069)) (node (lf 9003002018649834406036) (lf 8559955857719852957704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 6936741473815424745508) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 14228414548) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001528610987) (lf 1008922871206674478) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 6936615359831718608908) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 7674692304856976687146) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663433) (lf 10201169944) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 1080969471202000960) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6936741461720796839950) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 1098982770468175928) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 8781713131959281877052) (lf 1335435)) (node (lf 128104984289447) (lf 819747494782369820) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 8855365006862502707272) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 7231970431693979353102) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585063) (lf 864777994169073694) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 950357388916310052) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 1071950180540858410) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910035) (lf 116561319460910) (lf 1677910035) (lf 1677910035)) (node (lf 135801968418983) (lf 1008898681950797864) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 8560036922513145774088) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 936838887815708708) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843072142) (lf 1008889885857382424) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244535) (lf 109963377180726) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 6936723446222775697420) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 1062946276330897456) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 123151745138716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013061) (lf 16643981388) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803301) (lf 87970862792724) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723143) (lf 1080971123154092056) (lf 5301723143) (lf 5301723143)) (node (lf 132504104607913) (lf 7600923336363444011038) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965257) (lf 116011093688376) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 107762877497400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330428896601853558792) (lf 1116999922454822970) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 12214255662) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 9002812823478508863496) (lf 14564368585) (lf 14564368585)) (node (lf 136905574121688) (lf 6936768496512700645414) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1368227) (lf 92369177608216) (lf 1368227) (lf 1368227)) (node (lf 864796144299327646) (lf 7822284280641524072506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 7010609501709550452748) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 8781713125362212110384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 12685025445) (lf 927847081589604380) (lf 12685025445) (lf 12685025445)) (node (lf 15772246155) (lf 950356287525617672) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 792714902036152340) (lf 1925227) (lf 1925227))) (node (node (lf 5436219407) (lf 123156241842204) (lf 5436219407) (lf 5436219407)) (node (lf 3825623061) (lf 116558836432926) (lf 3825623061) (lf 3825623061)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 1099005863165591656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 113262784528460) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 954873077803057198) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608356753915930) (lf 7674701293364533772296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 137454792966332) (lf 9002803834970951778346) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 127005875298439) (lf 102264782405656) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421873) (lf 8855446063959214129210) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258149) (lf 6272631653468280750094) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 9002866889763781591090) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994347) (lf 1080980466318344220) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465358) (lf 122605076414478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 9002857866071852417044) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12013756563) (lf 1008895937332641822) (lf 12013756563) (lf 12013756563)) (node (lf 7852236821) (lf 7379535391378320605224) (lf 7852236821) (lf 7852236821)) (node (lf 729111) (lf 846764700003172360) (lf 729111) (lf 729111)) (node (lf 16846315699) (lf 6936768495413189017636) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038606860) (lf 1117015865977405536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150620029098) (lf 1080987063388209198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 720657313635139596) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 8560145027595900534826) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 9150539907251877609496) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 113262583201856) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 9002776797980024717326) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 7231979464182001549372) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 9002866895261339729980) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 136349643374616) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 801718802756026382) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3260783) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060967) (lf 1117024657037197340) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 950349691261059092) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941739) (lf 855774099891798052) (lf 1941739) (lf 1941739))) (node (node (lf 5704458261) (lf 13087522846) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 864783492532666408) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 6493992579054663139336) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 801730897383931940) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777399822) (lf 16107044931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 16643981358) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 9002677717688710758412) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9003083058147849257002) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3293509) (lf 8781695118660283990078) (lf 1089541)) (node (lf 128104984289417) (lf 954855485616750620) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 7674701296663068655630) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3342721) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 10603577374) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434569) (lf 122606687027238) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 1062946279820984368) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893331) (lf 107214598144054) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161174) (lf 8855392010868080934952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 7674611221371986198536) (lf 6510288981) (lf 6510288981)) (node (lf 8121131065) (lf 7231970443788607258660) (lf 8121131065) (lf 8121131065))) (node (node (lf 123708011454617) (lf 7822131139562495524888) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356146207) (lf 113261912113206) (lf 35738356146207) (lf 35738356146207)) (node (lf 1013431976714764448) (lf 6936768482219049484300) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522841) (lf 7674692308155511570480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 864791188308672540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668971721) (lf 136353267253326) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 1062937482922655764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86871016292486) (lf 10939121692) (lf 86871016292486) (lf 86871016292486)) (node (lf 63225610002451) (lf 105563719991326) (lf 63225610002451) (lf 63225610002451)) (node (lf 132506252353737) (lf 1062965523153518652) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 882808891795603516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560971784) (lf 107215269232704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8120639529) (lf 954865381221548078) (lf 8120639529) (lf 8120639529)) (node (lf 15101272217) (lf 1044909887320424456) (lf 15101272217) (lf 15101272217)) (node (lf 2056379) (lf 855775192826708006) (lf 2056379) (lf 2056379))) (node (node (lf 11342749829) (lf 1116976278525034520) (lf 11342749829) (lf 11342749829)) (node (lf 105015844192414) (lf 7822320309438543102010) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892515) (lf 8781496932788888633356) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 936846584397103154) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 15906250893) (lf 12885426204) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 1004406080123928584) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 7674647256766074994708) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225023080049508360) (lf 1335324) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3422855189) (lf 136350046027806) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 747687701855387684) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3959676955) (lf 622659) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 131948912148526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 8707800026287440527368) (lf 1810587) (lf 1810587)) (node (lf 8120967233) (lf 846770192461004842) (lf 8120967233) (lf 8120967233))) (node (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304800) (lf 7600959383852160712768) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 7674584203072756809742) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 855787287454646328) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 8781532987974186729532) (lf 1335429)) (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 846754799298215950) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 34637770743847) (lf 6862945487022662680606) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 950363984912433172) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941733) (lf 765703206855852070) (lf 1941733) (lf 1941733))) (node (node (lf 83572884127876) (lf 1008913530189774888) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 9150449844055423057960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023641) (lf 7674584199774221926408) (lf 2023641) (lf 2023641)) (node (lf 136905641205973) (lf 7674647265562168016932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88521357582479) (lf 756688302966538264) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362575901) (lf 102266795671606) (lf 4362575901) (lf 4362575901)) (node (lf 1810645) (lf 846764700271607820) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 8707664940288851722288) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 1044928033423917192) (lf 100059182383132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 13825065036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205353373736) (lf 8781587005880947834894) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1946263557) (lf 878304192119652376) (lf 1946263557) (lf 1946263557)) (node (lf 4362477609) (lf 100066161770526) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 122607358115888) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 846774597218435122) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 13087719478) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 9150666016837537234984) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 7010555456314998652936) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554793) (lf 8781496945983028166692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123158188531870) (lf 7084306412609045069848) (lf 123158188531870) (lf 123158188531870)) (node (lf 34638307647519) (lf 9150593966940080570422) (lf 34638307647519) (lf 34638307647519)) (node (lf 876645) (lf 855760899175546892) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 9002866888664269963312) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906250923) (lf 12214255644) (lf 15906250923) (lf 15906250923)) (node (lf 7969930299079227113608) (lf 131955623329876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 738671706507608084) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113260302033030) (lf 107214866432028) (lf 113260302033030) (lf 113260302033030)) (node (lf 837769598262853778) (lf 109961766567966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131956429430990) (lf 5239505895649074839560) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 1071960076145508412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307817394325) (lf 13087801408) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279021593) (lf 105558217064494) (lf 66524279021593) (lf 66524279021593)) (node (lf 9150593986187708924056) (lf 7010609499510527197192) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16846332093) (lf 7674692302657953431590) (lf 16846332093) (lf 16846332093))) (node (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 1116994970222952506) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 8707908114877520871436) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 7010609522600271380530) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 2751668233) (lf 2751668233)) (node (lf 846773498378748044) (lf 113254932774940) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344237589254090412032012) (lf 87970326142988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 855765297222058004) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331209736) (lf 819744752982736926) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4094107669) (lf 1008898681950552104) (lf 4094107669) (lf 4094107669)) (node (lf 134704470204565) (lf 6936642379230459625480) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 8560036937906308562980) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 1080977167783411758) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 6124958620587021942796) (lf 1728715) (lf 1728715)) (node (lf 1729448235124916288) (lf 1098971775351849002) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 22542605918217) (lf 7822320290746845429784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 9150485886046581620800) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7010510423617259749390) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 1062952873400696888) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 8707908141265799938108) (lf 1335431)) (node (lf 92919941079177) (lf 1116979577059786780) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 1117002666804346952) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1062927584633225230) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 61027123585067) (lf 8855193846986918133790) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297806) (lf 14966587448) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110620845065368920025317422) (lf 846770199171924010) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116558232961156) (lf 1080971124227833896) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841239) (lf 8265042157312772997160) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 6936723444023752441864) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014031999119) (lf 900803493189877784) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548475) (lf 9150449851752004452406) (lf 1548475) (lf 1548475)) (node (lf 1843423) (lf 738667308461096972) (lf 1843423) (lf 1843423)) (node (lf 3440913) (lf 855780690384846896) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 5100650524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 15033172044) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 765699907515662356) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 954852741401444376) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 8855274911780210950174) (lf 12953460905) (lf 12953460905)) (node (lf 6510223437) (lf 122607492333618) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946225) (lf 1098976176351641650) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 864791188308672558) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 801715504221143048) (lf 5973286937) (lf 5973286937)) (node (lf 136905708437720) (lf 9003074047650059616292) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 352291) (lf 8264898033328603856920) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 7379562422871689527354) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 1062926485121597452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 9002947953457562779696) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 12684976269) (lf 12482723868) (lf 12684976269) (lf 12684976269)) (node (lf 8560262142083443753096) (lf 136354475212896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 9002749779680795328532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435940877) (lf 13086851100) (lf 5435940877) (lf 5435940877)) (node (lf 8929061901273685835922) (lf 113260301500446) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 6936606350433440595976) (lf 1745107) (lf 1745107)) (node (lf 7583965233) (lf 936856485370658884) (lf 7583965233) (lf 7583965233))) (node (node (lf 972861642219094152) (lf 1008916280780783688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 1080969471201902638) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 8707709954294892953608) (lf 1007691) (lf 1007691)) (node (lf 137455329968348) (lf 8560226090190170095654) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575921) (lf 8855392020763685584954) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 846764700405825550) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 8707709977384637136946) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877562298508) (lf 622620) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 61028331806735) (lf 1071972719187050508) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 7231970434992514236436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 107212987531294) (lf 10403094675) (lf 10403094675)) (node (lf 7852204053) (lf 8264961092519480180776) (lf 7852204053) (lf 7852204053)) (node (lf 9003002017000365523092) (lf 8707529810309797806088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 9002776810074652622884) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478020865789331144716) (lf 14227767363) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 102816351084699) (lf 1080980466318344238) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 7674485122781442850828) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 8560136020396645777450) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128487) (lf 7822347312344609701912) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 1116998268757835840) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7674611224670521081870) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 1098992666072973368) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 9003074060844199149628) (lf 1597579)) (node (lf 128104447402121) (lf 837761893560287260) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 9150539933640156676168) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 7674692289463813898254) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 954849988058660894) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 122606552809508) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 801737501433020464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080579607) (lf 1335342) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 1080956277062467624) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 6494019600652427411464) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 1044925280483213348) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 1080947480969052184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244527) (lf 1008906378532192310) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 8781397853597086302220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 1071953475719856176) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 131948911902748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 9150539936938691559502) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 846764700808478740) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154370575) (lf 13087473688) (lf 3154370575) (lf 3154370575)) (node (lf 131954281685160) (lf 7822284265248361283614) (lf 131954281685160) (lf 131954281685160)) (node (lf 7584096337) (lf 122608297689144) (lf 7584096337) (lf 7584096337)) (node (lf 7584211025) (lf 114359947362360) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573011789929414664) (lf 12482723875) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 864793387331960878) (lf 4362543145) (lf 4362543145)) (node (lf 16711885013) (lf 846751500763332616) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 8560081975002093977638) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 837753097467314200) (lf 1400995) (lf 1400995)) (node (lf 105565935583414) (lf 8265006138411358617658) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876163) (lf 7231970430594467725324) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9003074054247129382960) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 11879620749) (lf 954868679756480540) (lf 11879620749) (lf 11879620749)) (node (lf 1053955576127045770) (lf 1004399483054063624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976939) (lf 6936768486617095995412) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288440841) (lf 123158389325852) (lf 3288440841) (lf 3288440841)) (node (lf 7852204083) (lf 9150593953745941037086) (lf 7852204083) (lf 7852204083)) (node (lf 1744981) (lf 6272532570977943535624) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1071986464424575084) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080612379) (lf 116559171977292) (lf 2080612379) (lf 2080612379)) (node (lf 67624059232307) (lf 1117002666804314158) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827037) (lf 8560145008904202862600) (lf 1827037) (lf 1827037)) (node (lf 1126034063100707004) (lf 801734195918815274) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 819747502366670982) (lf 7379562404179991855128) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421857) (lf 123157785346106) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852630117) (lf 6493992582353198022670) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 9002947954557074407474) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001325701) (lf 3309933) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189349391) (lf 14227767324) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 1004407180038225934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639371844329750604) (lf 792723705108496420) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852040213) (lf 7822257249148155150376) (lf 7852040213) (lf 7852040213)) (node (lf 680007) (lf 882793497022201864) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038557708) (lf 15033720928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9224227824150620029082) (lf 1117015860944044078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 6051198665889813790732) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8707718980185845383210) (lf 3326211) (lf 3326211))) (node (node (lf 31339370061861) (lf 116558433779736) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6567833601843698991118) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 7674701321951836094524) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p34575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a46a982e505fa34ec679905d207221e486087730fae428285bc09108da34a411e50a5837601342fe81cca123177c340c46d0d0121fe3be8d6b1ace1984693879184a2199a3becd6702ea06ec2fd81cd004e0114026804919b2358c67987910efa19848484791a18a359a3becd670bc211b41f6867d10fa21fc3bd877d104a1e4420181090166024484840cf82ea34c40f480cf1a7642dc6a282d905ba0b7c8528d5319e635ac69381c704d209ac8508cd91ace1f5c3ec86610ee61ddc3f188790f9e42cc86382b50cfa0cbc2d685d703aa359410c8d1aa18f05d4862c6cd1a61430e43c867c8fa31dec3e850b7819e34ec0ba8d31214e349c83f82191a8a359416c82dd05be354c6798d6b009209a41358cd91ace02442eb86c90cc208f43eb877310f219f4859c46d20fa358a853cd45214b0b641288d52900f13ac277852308a21ffe1f88063092218442104667a166354a1e9c6610471033e6a290c3214a33cc0dd80cf20721be46b582f1072e354a067d0b71a4e07248528cf301f201240f481751a620c1c86090a10fae1dcc3f187ff100e2084862826b04da354c66c82f107a635ac15a80cf0e460d4409c810e87fb199c334857a819f1abc0ba8d31183a137c27790a71ac602c405783ed0da61b041fe8d651ad2108c06750c5a16e349c0ba90c121421f5c3b987e3218607a46988d67218e354c1b48d5d079a4312863cd6703d205d469883d3218b1b3415a50c19a4e430469850c3a16e349c8528cf301f205d469881bb21120b3c6b58d4505e2354c134826b19b2359c0488661047a1f5c3ec87730eee1f8c3e790bd218341fc13e83151ab942f66a280f903760b5437e85cf059e01240f481751a6242f485fc219062a35946ae86c9079a0ad285ec30718d231ac68d81d300a2015c0128ce7014202742bd858f022d42de8528cf301f206ec1288d53216e42d684490b4a16f09446a981c906e20de41bb8241048642dc37c90b4a1770ad485cc7cd11361f8a85bcd53216242d66b590b385e23512858c1bb207203e40248c6918d642bc1f9857b09da045a857c5d3004a07742e980250e3e04dc19550ad883e0092852d0a52123349c1289090a1570bbc6a250a98036090416a50a787ae0e42852d0a51a894286850823919b219841368d66a14b08d40ba8d3105de354c134826b19b2359c0488661047a1f5c3b987e310f2428c10c8d650bae1b2433d50a383d234c483f86cd07b20ad2850c091046d427e3e7909d913a1f6284dc7531acd42663f48806a12f0fbc02685fd081942561f7804d0bfa103a849c3ef009a17f420847e991361f5a3c6c89d0fd105d6130825d04be09246b38d5319b2349c0ba878d1ac635148488cf32126045c27782f11ad5424e07c82d91a7542466a282ef1aa5423e0c981a8a11b21fc340508b8d0202cc43f8d3590ba1e423c7c58f09e91e3612f8cd9006609846b3846d0bc20fb412e8d530492349c0ba80910cc206dc0dd878d039a16f42fd8d6b0d0221e443e87730ef61f5c412823d08060d4c1ad84e11a7634d4679478d84be33641308d6708da178412e82491a4e19840dd82150446346c6a28d650c061e343b988790d011e366b38cd90bc20fb40488661036e354c3eb886d047a16dc1a9835b0de634ec16a80f905de33ca0bac0910cc206dc0dd800d004e01340248d6319e60fb42f0846d02ea02cc3c6878f0ee61dec3eb8825047a100c1a9835b09c234ec6b590898df20b52843c3e11a01421643e9083911e1f126b0c0f90df20db416a4d3581f20b52697c78d104202cc08484029a5319f43eb889b10f134962368bf69a3f06dc02b829103ad33a63c98c2b91421ed2067c60720ad03360668013019d307637c8712982330ac6088c1509463072608c4b9095a3042615c4bd096612a46154ce580aa180c0eb4acd959a339469782971a693396140827d1ac12b3668f8d2905163492548c651044617ac13b4897814a15ea44ac50b0a120274050857a9063027c33582468f0b1e144188ce9052a34a2418c2a1052e337a3c2cd2519ca0a646b0465b8cb62a44566861f15951e0e44a88970f061e1441887a5086214140a15081911a20c283fcd1b1a6209ec693465b8cb62a6430e8a968cb718843118ae28cb3196c2dc86589dc3165c26b853b0a451d2e0fb81eb1a21110e0da81b3036e3b8221bc443086e148a353c6710d4d115e3a587490ba505ae82c819f02d60092228c4570a1a114283ec3ef09de17e4208507b8cde19b42bd50798a96055a83bc54b02b141d6430862f913e2132316c62f0b5a18b2839c58709ca05e4838c84f11261eb2837c58302f2167c836c7ab113e2182835c38f06860f6a834c45908dd211e3c28846a0cf1d1c3af50659a2634ac0fd8d328d5719c412346a98d5617043545063828a41863da88a10f39417e2a6815886fb05941c6836682b719d42bd415382b614440a9437b86fa15e41bd505d8cc219ea82dc6010cc61a5a82cc12f02d2067a82bc5ed0ca1415615984b9016203aa829c59502be410a828c6870d1e174a827c16d03354136197839d20970b0c18850498a3a143c823c08108a5411616183890605410e1d2903ea0831aec35a9016972f41041a08333172d41064f5832f139d40fe0928184a07b160425b846ea077025c04d857aa07303e416950378366071281ac0430169) (ReplayFast.packedGroup 6 0x1f0444d87d707a6426a2d7c0cf0b5e343a66cc369219131ae395862698d3070485146e38a92148a340c54d02ad16be2f4873d1ac50db61b690ce886f1bec39b43bd8dc617ac306821d0ca50b566a280cf1a1e0bcc17a8cf3110235aa0e5d0c90496349c1318cd9019e343c0d982651ace00c42f18d450396359410381c50f8a223c43e90b483970b54864824b1a4e098c66c80cf1a1e00c41328d670cc2178c0e58d45036631a463585af06d20f7483e8d1b03da07143e2888f10fa0ef421b86811ac541f60e083150c1a08740f045afa192092c6938d450382357484385af1a360a5483e42d5a192092c69381cb1a8a070428785210df6055c07c82d520720da418e90871a350ef60948317077910de2f783ef086e102420685410096055a440c1c1110141f66b48ce69a0307048548246859f199413b423d8cc60a64049823a8397340468d82cf00c2072c6a280cf1a1e08f48674d698c1a08742ea41cb9a8a07040678d0f03d2081c0e581e2847b432c693826319b202440678d0f006209946b386610bc635140e081b3038a1f0444d87d7047a0d4c869908905ea35aa167cd011a36432c69381c119ce41f414a82991aba35a418a861303ce00548638d5306d20b3a83ed0cb1a4e024c6a280cf1a1e433c6808d1b2196349c6a280cf1a1e06cc13282630b5e359c66c831507ba178c330803104761f6c44787c5038a0cfc1988b369a03432c6938d45019e343c0f690871a02339c049829100ae0bcc17a82ed19e635ac6a986f920f9421e0678d0f1aba0a3c86785af819e343c0d9826504c6359c2d78cd89a03421c8478d00a1bb03e486dc1c1059d436630386a4a1af024c148823aa1ab070416a50d3819e343c6a280f905e633ca868c58b09e9433e1768d52a19b06cc0f6829d03a9432e12590c99aa6431e0678d0f05da3512862c7e90f81430600480c6904f217441350bf86f21f022d7c661012216bc3f4823aa17b010c08750b58d8a41723bbc6b10eed42ae0e085c10b92079c00a82d6a147004c00d81e70b860b5a83ec0f90382033c68781b320720b54183835306da074c69387cf213a08da3ecc0cf1a1e009c01c80351ac633cc27780f9022d1dde32f867a8b5f02440678d0f006235740d987c10eee08ec11b85af0cc20d5c81b8d671aa6099485f4777a0fa346c3ec87770f9e1f040678d0f006235740678d0f0366428c81b85ad03aa0c2c6a250a3819e343c0f68d44a14314f4291507d8f82033c6878031037a41f46b2860d20fe34ec85090372146358c85a8d67215607a40678d0f0df242f437190bf9a6207fc6a250bd8bd6194c32a8731089e0fc482850b587da033c68787c1006240dc0f48879104219840ba846d21221abc1ff8d6b084617b432a50a3819e343c8518d6b1a8a0bcc67990b381f242c602584ef022d428e06790a31a1d42ae6b590a385ea3512850c0cf1a1e178c2f385e91ace35ac6b186f907de414283fc0cf1a1e0b6c6a2507d8f82033c68780310bba40dc1038d448e7b012c83e47358e6a143c39e4d2f8fce21d644788749a5305c40b7802490ff01840f347cd8fb61f4468f47718ee2001a3d3c28b05691dd63ba8006832f065c06347918d7a189a3c3c6730af51df6447887c8ec31e1c3d347598eb215943b0477b80ce148a3b9c6070ca9199e303865288230fbc20845e58cf60ad41bb887a82eb19840db809108da05d22eac06103c50dde44e87e4839718346b241759a5208ea067c1bb06ee033c1a987cd0396073400681751ad61df4844825504d634ec693835b1aa505d63e681bb039607340248cf3008a3364013800d214a358c1f68377019e0d4c0ba85e505d60bf469d8d53059e094413590c11a4e359c43f809108da08ec3f48d2e839717ec6b581cb19b209a433341cb8f9a17dc3c88d2702ea34c42f88d651ace1b242fd8d6b10fe072c2ea85b9214a358c1f68377037600cc048846d0cfa21e443e87730ef61f5c412823b080641fc26f84e103c633cc403c015022d1f366a288071a760ddc067835303761f346b3826b1aa60bbc1788cf31ad6220607c90888f9b201c69d88811a4e0ddc067835302ea06ec33087cd1aa609a466c8091214235ac17b8cf301f20b3c860823b0fae1f643b987770fc61f3c85e50a19102349c4038d3b0f9a354c1348cd9012219840f48377019e0d4c0ba8d3103761be416890c104761f5c3b987e3217e428a403cd4505be35ac16e8cf306ee22040678d2706b6354c1348cd9012209ac6b386611a8a0d846ae81c7039205d469881bb18d231ac85990a1043235942eb86c90cfa21e43b987d7047609fc1408ce71ad2018430981e7063e0c8440390ab0e261cec2a68118a1571bc4853c5c90d494286693866120fe08ec3eb87730fc6428a440c2511aa61f348538d3a8f031e0444047cd8f9a03e485547cd86ee033c1a981bb21690de644d87cc86ef06ec0db81b91a4e34ec8508d45039209446a982ef05e233cc6b580f921121be4120824306e20de41bb90b0a14306dc69382550f231df43c88d6a819f033c0dd90a10bee073413580491aa642ae8558cf2a143033c8528d6307da06ec6b3877d1ad6177c43f87911a4e42840e68027008a012466c8cf3012211b469787e904794286067877d1ad61e44693887f1ace177c8528d6302ea34c40dd85bd0be2359436490b719b2)) (q (ReplayFast.packedGroup 6 0x22423f8c8930fe11dfe44f877e906f227c41b47ef913e1fba42bc8a110ad200e45088029027204c453486d9026222a42ec81310ed20a640988288f1721743c5480f9112203a400c889100116de44d85b68ee3226c3b8485b9136220a2dbc86d0b6d216643785b68abb216c2ae485790ae15723bfc8590ab9001e3bf80068ef31de400351cf8c0607660da81d8a39b04940c2c5950309472e299859f8b22167a8e4c1290335410e2ca9042880b163c20251938a9a464a1e9c1bd07a508f60db823c8bab06f42ea4831837e20c260ec5fb183942260e090888d5706fc35541cd83760732204c3ef0811103e1f7840e8dff136c37f40ff89ba03fa0f2c1bd03c9079e0de81e68b53165c2d445a78b2e169a2d2c5970b49078e0de81e283c306f40f041df837a077a27bc4d709ed13ce26b84f288bf0fcc22f440b87de102a206c3ef081912562cc84948b57165c2d5442187e21082123c1bf048d125e2cc84968927166424944998b32126224dc59909350b5e0e082d685a7070416942d183820b4281cc1c12071471e096905e833b166c0ce41998b3606620cdc59b033544fe1dd913e9ad306f46b450598b3641628e2c08b0cb234ca8e1c7370e6a13c438b911a833f166c0cf51c18832148a8dfc3f7085d46f60c1855908f5045600a8114a37715243248732a37300ec04151b78b86194a189c1230625101626b8711080946d63048656a367166420b8522a3630bdc17f8f18a35f10ec29151ad877604d419351ab8676048c85a482587360dfa3bec67d0efa209241ec869107946a63808734a1931054834842f219220da8d3c5f10ca946960968156a207440c09e51a38346437a8d0c595023e06128cfc587020a44128cec7450e86174a417c893105d139626a8105220a41c427250e980ea0d2c8cb46858d121a123dec7bd21d20f6a8cdd1052333460c1ed47b3903e1eca8cbc587020a04f488091048f57227c3d5913aa30316348c046858d0a174a8a9c58d224d0cde19b91528fd7223c3f551958f5a1e8409e50878b0e14a484351938e361cea8c8c0b11b25463e0a3882aa31b03ac10580e6a31713542725189816205f28c3c45908e1461608185870e0642d28c1cd3b102d46062cb81a90b4d45fe20a8430a2fb051c3c951398b1244e23c7c53f0f1d45ee2c39086a2f3153439b51778e76182c291517587ee10b28b9c5eb0ba545c608f814089eb135c2c784f4a2df01bc0a2516d825a41da81fc595075e40fa8b5c589016203bc0bf91699a761e528b3d0810f4545462c4915090a721a4429479b903e1e6a8b2c13d107f1e843cb4147914220fa09ec14709fa04f28b1c58d2253165c0d19128a2c3156c2a9817aa2bf1e8440c478f89ae1e3a8aec4ab0b06164422c91570f261e64450888d107e219423d84f90b3d456e27e84fb0625456626a852b02121c0c2c384e6a2af02c425180eaa2ab188c29a8073082a12a42185153854a0e8c1ed5151816205fa8a7c5110a421cda278c7190c621cca202c40509e145360d890dea297040c85a478f8e1a1e3a890c52d224145267a984691b39419679f821120c9451e0818140a28b1a242e95143820a05ea8a0d101028144fe2cd813502da067a89ec61d086144ee0b2838d020605ea89cc0b102f144de0858024a26b1c242e943258212161c381908686470c8c2908324a267047c85a5131825a15040aa512f8aca159c1bf50df8b36437a896c48b01990d9e18883670ff2201644f8804a25713541fb84e28fef22843fb51298a8e169a27ac54109e9449e2cb84c70a861692892c2e11d0521164468844a24701c40a25121820a0502698c5971a61412e38a83352095447e161837ca23b1c6c39b511b8c7a445c2e950f3872a43ca88cc071027d445e34287450ead413e2cd904ea22b14bc25d859ea09f0edc82750d189ae43423dfc81f0f7d444e75c8ed105ea3a12888c5790eb51fee44987faa21f218c3d0c8930f41443638c87170ba543ce3a3875a8f6b43cc3da510b85323eb2884c4d709e9441e26b84f090cf21a4433510582ca0e2c0bd510382f6440669d879ea1ff057c08f8d1b0309023683081408117022c004808ca1fb16343ad50fb8212421a87cc105210f135484350f78a9a055287ac333062143ce450885ea1e3166c1dc8135033543be2a6907ca1db166c0d18d30a16b14b426a90b4a1d7219c874c8691039439e38d90e58a92192439d50e38c921bc2870c0d302f1437e1dd8135209d423e2cb908ea1a7105c22a50cf8b2a0e840b38184a19b02c40388cd2a19710cc426c84d2193227c416507f8a9a41fa863c10902f5213e449884ea16b139c0a090a3909a227c3cf509b909a227c3db508f8a8a34c2843c4e7109e224c3d6817aa0ff06840948154a0fb04b40aa4d6b818203b26b3c7070e16174a6b1c8690f7934ee44f87aa9a6316342d34d2782be414c68dc17b1a1f1ed445087a899e714fc39b41c58072071266cc6170c2a148a43fc6710d4917662ec87250c4d17362e685c100b6078a3d2c8690f491f660e5907f1a751f5e2f586528f8b1f14447887d0cf50b5635c86948397072c16a4377801202d21b6c3770f85072e6a280cf1a1e072c1b68d268b5f0c2c30290cc87a7183443f41cba19233646ae81cb1a6209f41a981cb1a62033c6878d4503fe06cc17982f519e635ac3ec85af038a) (q (ReplayFast.packedGroup 6 0x4c9e8ce875ca64b0254065522ba4564482991c629264321743e5442d87ee10542bf842ca63f0edc0b6837e8a3f144428f8452a63b42fc0eb531b93ba0eac4e853198b921c4a188c2e306214bf698c92fd05ce0b8c74253199c763abc17c8e80a3ab4a541ff51d182d2475237ec2d10dfa1be43ad45918a4e161c25b80b10b3e16444308559106e18bc23891d109cd4b1e05792c6a62f040c2c19141a28244ea98ac48b099d4c4e01d80b4a6231d8c502530f8e8e4c36346875c9ac7412c6b1923aa6171d1c1bf530982de0b4a971c12325c5478e09991e2a60f02c46be53058246047c50452838e2a293a216d069250620e441787250859452e2c3812322954c0e0af91a0a6031a343ac504b824a412a97fc45f0af5358e6b187fc88e716141fb8472a5fb38fc1708e32a0970eac82552fb89ce1fce3f98302a5f31a3413c52f7a57e19442e18712822b002408a51338afe44ca046c11f011a468297ac58509cd111e22384390a45182e30586090a454bce2bf84e6a19712c486552f1823e0232977c5fb0e254bb68ce92bf8bda4afa975c76315c94ba6091904aa5cf048c0a052e587ee462a971c11f15593f4626285a890a7090c2e947f390a61fca270ce6309c23f42970c2810bc94b7e15a8dd5a13a1f9266ecd6d19ba037c6ea52dd882e130c22a52db8a6216428b6c08122d94b66957844ca5af0e5496052b582064ad296acd3b02f94b4e0378cd4a5a31ed495252cf869e0466037813c822704640068112a59b12dc0588590a5971524324844ca59318340f351b18a8a4472870c11f02be14b408285872362139c425885518561ecc8708182a3a31c048e8509b830a426c27352c7816202ac1ff92c59052001a961c09f00494b061da83e4a57f17ac3ac52bd855a03b295dc64f09a54ae62b185a4839f01a40e78230a56f041c95ac333028145be1a7916ea5671fdc3ce52b180b646e2957c04108214ab61f9857aa5570af41f252a990ba001a953c07301d94a962bf859ea5470a8c07752a1875e02fc0c4529f875a061a323c63b0c8e174a94ec5f30cca174a91cc0c1247211f294dc64f0e754a6606080e6a52f03040c1529590521f2a946c52925194a4e88491070eae0434948c5f508194a3e38a83350e594a361fb8109111d4a2e25c84590182060c3db87bb106e211423886b308f94a2605b839b03394a1e0af8184884310842915285818247c2239c4e323ce11ca941c58520d2479c271528190921efc0c3527f8f5230ac0a3923da47a060a93ed1570d6e11c293dc5f90811376e0608ddaa4f31a24206525f8b1e1c3492f52778202055a93ac12d02b149ce20b8492a4e346743ab526f8aae11c2936c15f02f549ae03c812b0d0149a622c8856a4cf011c20552658a9a4974931c52102a9498602385f9081d497e2a691c2a4bb153492dc64b0e75496603081e6a4af1ed42cf5255859a1bfa6e4c0b11b91494e286851f02ad494632285d2a49f167c430862f22b149360409078a49704a40d75249896e167a923c52102b149160948158a48349042735243a3164906317923f90c2167a91ec50508f548ee1d58167239948e62ac8182a46f105c267523580b608aa919c543098e16aa918c58d244548be69d8178a45b1d1c3ae522ba21e43ea914c3f508dd432e1fb85852196462a913c047081948963258734a36346c427352238a86169a910c3f5020213ca90fc505028948760ed871f0c31486e41d87aea433193c322840ca22b445409e521780b2021290ac085242700540875211908a1eea85ac1072169483e87c8452a41b1564237520ba14604f2904c45b0d3e124a903c87710e548160b6819ea40700f404252018036043a426c433109a138a8ffc7710f8147f629f878f0e1a0404883813f07ea47ee282842ea3f3105c24a51f789e247d68ce875aa3e7048c1998144a3e3105423d51ef8082102a8f6c5450b4947ae08f815f030547a642f8c2b0305479e41d8850a3cb14ec69851e3825e00928f0c19902da0efa8efc5f9081947762c685a8a3b7116423d51d98ab211ea8ebc5dd206d475609780fea3a7184c0f351d18cf21d621afc35f10ad41ce2c4810522420fdc83951478a72451a8dec5ef081946c6851813ea237162c29d85a4a22b1c9c27350ff88b211e287dc583239543e628e873aa1af012c20650b78b1e441a854c70d0e6941ce851918aa0df147439c5045882e1132672c03d008213ca09bc13700bb01742914a918be617d4399851d0899229e318911a91432a4432c489f8b2646f244ec5e1216d226e2c390fa9127165487f48918b0e43e23c1c5370f0505ae2cd816a911f135483945918b2241ba16ac60105a92236197904491170bf48d848898b2244520e2c5e903891dde2eb8776910706d486b474b83ea1d2a43dc01d215121a60fe8ce4903f0edc55341878b2a061a0e9c1b503a50b260dc82c883af06d40eb41d5836a075211dc1b7047508de0db8236847306dc11c423f836e08fa1ffc3ed07fd10061f6840088070fb4201447b8b2611ea273c4d509cd138e26a84e2831716540c541838b2a060a0c4c595031111fe2c9847e88f3164c23c447d8b2611f23eac81f0fa91fd640f87f48f6321a43d84779911e1de242cc89d10b11dd644e87749047227441147c3913a1f0a43bc89d10f520ee446883a8f3322343cc486f9126) (ReplayFast.packedGroup 6 0x16401d808698f731f463d852291e313542c2877e91b3236446d8024919b2334465802491df23bc4788024a5cb161497249b18c3e18744d853df873a2aba3fcc2c30ff146262c49188a56b048c95a516f8a7245ba865c52921952a462f58a90a7474f7c5ad536d807a4db2958c207274549062bf924099370bdc64d52a1824a4a82936c58324d90d962fc83648faf086c95841c58c0e1f5a0d9c1b3038935860e08d60a487149c2bf9242a14304a4850440f8a76103a9b1c54726c54af62c691ec880b14f420250a18342413a7fdc4d721413cde03892bc92370eac1d6891a9e433cdc7fd82f105f63c827fdcfef203e0bd47964f379ff63cdc176901ea84f14ec2c59106a05f40b47d886b7205d50969a88e7305b6395aa11c6a5093550462bc875c8a9f153c2914d138d2624823a5cd1328221d2c77782011a3950861f783f10a96114aa0fc51f20ed507615e83ea86e70dcc2bd509b9dbe09c2823c54b07de0fc432690469ee7161c84d495d9f4a387413f8f7292a71274965895d094212bc4a9495d92ba12944a8541b929e1d9c4c554119a2634cc77f81ef1e7d4b2e1f783f12595500ea0187690ba64ffca0854198a9a13641f8871b282f04b42915413825243daa08c5d3129e0fbc4c588eb271e160c4bc810928223e1c4308d3b2826250ca0ac38d02ca05eaa09c3950b2225a2a08c4b512d1503e87d906d22755036083810311b54b469688184a13704240af909aa80b0e3ca02540b87de4e3aa04d3370af5501e2a4929aa80b04242c38d26a80726042e95401856e07329ffc763130141164b4895b07ee25e22adc4c32089103e2c584f286cb13bc207436386ca156c1b152518c724942448c52d11214ff6303866d0ba54fee02393f98bea10429fbcbf309662faa9fac8611f0d4fce2b5875ca7e307040df838290d306d443453ef80b6020a9f6d3210c4d4fae023841086bf0f241af53e98c1a07828d0c167234110b629a842ca7cf1e2c3e453e58ad61d6a9f1c44b0ee54f16225808698f3030463c53b98b364f149f193b9158d4f8e9e28b9882eb17840ba53e18cc208ea9efd3b30b362b1c1d68bc2a7bb184c0f053db970e4f665c2876317014f5603081dea7674ecc9ea4b6f8b32166c55180c116dd2d460608b50a7af197c33e53d5969a166c1d08aa6a0b711dc82d53d3807a021a9e8c05b03c54f3e02d81dea79b016c9e5c60d03c54f2630381e2a78715ac2af930c99331af415a435fa78632621aec35d06bd4f1e2978be8a78b166c9e28b8f07422aba9e2c59b073a0e9455d53c38b2e4f062cd81aea77f077419453bd8b360f0a9ddc05527494ee61d58bc2a76f184c0f153b5861607529d9c59b074e0e7c55d41d980aa07629d8c5990b3603329d7c44b09a14eb62cc86a8a757198c11d53a98d7a180431453a780ae0a7c9d2c60503ad4a960608b72a05719c430986ac9f83027c3554faf82be160c0bc4f878a4e4a927c0c85d0fa53d7630985d4998316642cd809f00c20342187c30f198232bc1018c9e994b153439d4c9b85de0bcc798430f861e32d41038c9a861f07fc1068ca484fb09f47d78f5d052e3f0213ec27d20560a047c0427d84fa0a2c7c3430d861e141c18653a38406082469540898a92153404453a1805a40da9cfc06700c212529ced0850cf94e6e0189036a733110484b45ad8b5a16c433e4e61a732398417c8f06a7330b8c1708e4e92bf25844af8024a72f1be41694e559caa39c478e82e71f8d4e5601d93449cab395473382f31e1d395616d82dd1ca94e4e07d831705a54e462698492a71f14fc2c7870d220d4e36350841d09254a662519298a717139c838913888e714a4239538981ee02740124edf848e026413c4edb808217bc222840c9d533b7c75486c91db54e1e9c38f1f1dde07e46885387a70e07b41028d1ca70f351c0f78f48a70b163c20853838bea17e43ac538194d2187c511442d895e10b29bfca2b0c3a288a9abc4251829344e689820303ee083c6824d13a6ae08240f88d12a6af4d5c68350c1a18202d29bec00d01694dee0588b66a6f328ac5958b27163e12dc0849240a6ef163c3895375816a09da9b9cfdb06ae3d8a9b8c1f103ee3bf23ebc6d90fad4dbe0c6809d018d4db60a6808292d709841f244a792f6255c253896aa483149c920536b8e5636b27becf7d06c20d547bb4f7da0020d6c7be53698f3621aa968c52725a14d9e1c6889aa6cb02c40775363834e34c23fac7030fe94d8695f8652a6bf04142c852d5a5aa1eda9aec1051cb94d6e7c48f9706c23d629accd3b02ed48fe69d923e8feb456408488550fea0c129abc1fd1dc5412e75d82db1d0d1fe60b3904b07561fe29aac123262f14cc98b53538036045a9a8d35126a63c5c17b8e4ca6a70bd41798e6aa6a33f3473082ff1e0d36ae17a8daa9fc34d447f087271f914d4639587251f9949662958324900b010c08b47f98ff220141b1417f8c2649620bbc1770aaa05fa9a7c58f0d121c443ab534d88fa4d2e2a8859ea693193496e5347808e4d1604a80b4a687026405a53418de2122c375533f80920134279522f8f6e02c42c4922ea67b14e40a0533b8a76162c999d1072666442299cd0510eb94cde0b681aaa66b442488380f92667012c08753318aca159c1c0532f816212cc073532d8cd2117a995c53d08a94ca6021804709e5)))) (q (q (ReplayFast.packedGroup 6 0xd0c5cb55518206224a91ec147185648f223ec4590946030c23e954fa2fa455aa29d45313e9553607b810ea9a312dc92b92a0a26712aca9791330313217c0c4527d88b2128c06085890162057c0c194d10f6e1eec41b879924f908de0498236aa970dc43554afd80de2bf2aa4d50f17d612f460255479cda39cc17d8e4eaa8b163c38690f2a6cf05949b354698646170c38e9468aa87059c1d08186aa830e6c0c3553f825a1c6ca195501865e0f6aa32c649232550e65ea83a117f950d63b48c4ea7bf1da45f041898312061c27e9500a473051c6159238a54f0abc95351338f7644cc42284f908fd4ecea1c93de9523152454852f38a4e4bca9d1c16f2869138e29384e2a4ab1c7492a52e58a524b92855d3b3274519d633a946498d30c541b88c692156091a8fec58f23f94e2e2c3938aa527163c949484d8a522132839c52d20e5432624f90c8913b06dc44e553d8c6e1cca9a5c52f097603049a555398a7e54e2a9dc64f08a554e6386911ca1f3143487c4b71818202fc5b855378c2621faa9ac3a51759534606094d108f954ce10e82bea69710549a555318c7a1ce2a97c4ab23b154b61998f32aa57041c92055298c921cd244fc4ab018214bc444841510be4d2c0a3889eaa4f1c6439d55258022174aa91d25104652c560388b14aa4318dc39d551f86d20caaa8ec0711635518e16694629c0b35dc06f8e04aa37137426d82d2aa3301bc19d8144aa2f006400f83f1018e1252a8ac63d0e6947660a38c2b018206240c3850523b1272e1a48335139552ae05f94aa8c6718fc3195513875a2e22319c6330ba54ab626c92acaa230534118550f897612fc5f6550d825a5322a85c5bf0b9e1c4aa84c4db0e2550d61659434aa0f01ec83c44e38afe138aa82c64d089948e606092390a0a11fa79bc0bf1e6d3d5e0b38f56a6971eec615884510be4d2c23d5503895616042cf885f1856051c94f52498b024922a80c5550b3d4a7e22c923d818248f2899c7bb1856211442f934c9eaf02fc94f4f33820e44ca6b2cd651e6607bc7ab54ff883a148aa7ec3af02be4732a7dd06d24d9491e2879246a9f304142735185823e0d248c254f7801e0084087446388c623c2a7ad10909ee14f484b54f386920d1c4d754f18092045aa77c3f712c553b61bc81d686cb012c1b254eb90da1f4aa74c4f323be4422a73c877110953961d28a4ea9c704941d28188a9c31c2492a54df83ea4eeaa6ec10714fd536e0e081bf06f553669c18410a9af0124a2454d5882a127c21754d380860442a68c8490f7e060aa67c3ad16b548a622c922897d312bc5f45063823e418c0c154cd80b200928c1d18302f9532e05883f7111d1dfe3bf8186a9930f0c19354c780c2031aa62d3290169101e2038ce526524cfc027521b88b2486c23754c3820244c2a60c34d011949fe060845924fe05f2a5fc2af143552f6295870302be04241c7917aa94f1164a5354bb8e3e4702a5cc2af165552de6728156a96b17d4204524d825a4932a59c0bf0182270aa58c4c5223545d62589174a937150ca4d528182ce0e8406092812509527e84b949f081952be33a845ea95b128c83454ab855203aaa54d00908da3702a53c4a308f54a162598459250952967ca824d1ecd434629d90d0a947150c20b84c1089d528625980eea93f17d4138549d8f2603b2a49c53b265251aa96cd19d2925484626084170a864b64908477f99d203aa27fc59508b203042518fdb030613fc3bf87b6a93713042d25499874e2e02a4bc3a7074a2ce2a4ac7110d121d7aa49c75d0eb61c24828549197be0e84604548f808a5122a46cff305f23c8a730ce611e323f0c1738e6ca917184c118548999b20792390c5c50b9e1c849c046518b7e1714328548784520f4c11954238b8a0fc42e583f32845521604a9480a9072ec41d78b80a9030164063547f86560c8c38e90d4936b01cc4da547d856e0faaa3dc441087e424c119440b8816102484b80410bde08ca57ec07115f951e69c18408907f20fc076547780920732a3ac44b0cb151ce04a80c6a8e303e486a546f8e3e1c74828546d83be07840328cd8a8d714ec86891df081d51a60f18065064d519e2208ce50819519605282468837106c7fd5057837606fc13746478466191c82b546383820b2c8575461888e134aa2fc45b0af551767ca82e31f11415e11982290c1a415a8dec43f23794cc61279330a8b702fc15680eaa8b317dc0e6545785760faa03ec41b00fa114aa2ac0590105514e4ff83f713e1514638a8bb282630c8c195813121a94fae2fc93eaa89f047c94b431986320c5c291450b8a1615eaa26c3f712b9512e1208380a89317ec0e6544797be0eb45c0544584e21d1476f5235a46a08caa21c2bb07c948d691a8084a46f0eb44e4445188a648dc2285441843650fe02d8086892f125c24d841709a550f60388b18a63316ec98c543b817e061aa1cc3a507422e3a9efd3df157549be004800b018d48462a184c121a53f6e22c80c10306484423d4f7f8aa649ba7b1cf631efe3f6c1ad90029ec750e47bc83551ec550e61b083571fad4e061f884d90a454dfe9c0862326fd50de7cc8e0108ee3e7aa1ac12701fd498e2879262a86707040de8328a863145426d942fa1aa0ca2a16cfa51f4e11947d5542ba0063ff42328ffea7bf0e849ef542988aa113c2f7841098fb) (ReplayFast.packedGroup 6 0x232b1ec1a923c943ae1ed90eb1f0d0d9e27d8366ac770aa4061954f882a553a41fc07122460aa4061883eac730aa4061954eac6f16042cf52b3a566448a8c0c545230158d61fe8756ac6712947c3535788ce4d5ab18c5ef244d58be363872908560844316562d8c0607ec02b82911f0100ae09d802b00ed58ae300862910e20de41498868836f06dc04980530ee153062a09106a4c7498c652530f8f1201da76ec6031f0120ae0209290904b2094762872b1db9209639387251d81154637c882488ff29dc95c8ad302be4c3c4fa87670eca30dc61d858d0a8e16948a994c1093a131460c8c2f0a6a030420a868d2b622f441d0954323b21eec40a882b0f5221148aa847b08fe2c842a88691057205f4375861b22fe037c83554c1871657ac5e8530fa5722b4c0af8539020653041d38b6aa57358b45b5858d25720e7c5e887472c554ae65b5962f13ea29dc1a682a90ece30dc98788190f42040c95c813ca61f58bc4fa834d14ee1d9c61b858d07b61d941c3838b18764c3c5e8562fa2c658b63b38c36ac570e5c986876518754ae60388765257158a68af83daa57330648a98c3aa4e7150c26092b924e5483e2a4920ea537152438d929aa52b17a420092950365589e6b48734ac4b0184065562387324c32b10c1b1035e04a490248938b0e04141d0838b1125587e03884a901cd58768f18522ac3704148c556198b0e53e294cc103232b46540bb504f81624a7c3c992988a23069482785112c1d100e3b888210805585e01d80852c2b004c05a41798b0e04140bc5613872e1d6ab08d16902ed16460588177070e1642b07c1a51a61580ea1390d10096162c29d96030b49583624e911aac17162405894acac130e3c0bb56078b1e15eab02c5470b1a1694386938f0f1e0434b01d1bd0e6949c682892709daf30ac9434d9388460fdc2598d9324ce3b5ab00c7190e2e4142affc10925e557f61bd838102de4e5aa55d43b19d252aa93fc15f0162128c93f55fba53e1ea2afccf57096e495aa1dc3a7287557de083808cabeb15248d955f3824e43daaf8c54908a957be24586a8abdb2c0c1d68a9aab3707040de83229ddb181433182932b35220e1bc87e91a3e16c44414d659eee3d441488e208387070c77681fd1ac9070e0e182091ac93e060eb8f810c4d553e22c954f08f557ae34695b0abd312bc7c355e7aa3615ea83bc08120ed01d61a5810500ea482a04bc097016957961d283a117193f8e16d8fe2abc719843e655e189b643529e9c05b27a5577e1548b8299f302840654b3f9b12034c67c405d8256017259bcb3f153a0eac59b46e38b1a1692329c6550ca61c6c3715041abbe410480886b12025577e80a90190d8e4072aeec52d023e057c0849551011a0bc47b955db8a7e163c30455d983f233f2aa3c20503f23ba2a46cf4f03da3ca2445d54711165232aebc2fb1e0d57561728fccaba7574c16f82f51e11574e78c82e91f85512e07c9039076a4352694c0251a52512aae8c4b3109b0fdc42650c78b0e431aad0c1a32b41573e2a6929aab9b0e3c2c18d26ab97064c06655c9805a076485f9036ab8f178c9cd55c5850e1a5aae1c71b064d57061da839503560f9a9c4d389033956fe0d2908eab7b045c0ab55bb8d3e132aadcc399288556de38d812d22f2329492e832b064e18c40f18015211156d625a859eab67019c0f146098eb61cd439b8609233956c63a383970eb94506081834122811ef619787bd239956be67294e8ab5b162c672946aab5717ac39a55a9856a1f9c3e893a68bb31b142ec47cd8f9a220aad3c60d0ba92c5658a8e3f1da20bdc75c4b15962a38f41788e48962b0bbc17e8ec4936b26d40378b14936b26d44f755a588ca109c1ff55a3887e1022ad0c5470b555626ac495832b0a1d8c6045597825a152ca5d51e1888a565a7ecd1e107893cc636086d70d9a40c2735c0130016021a175c2eb1fb2568417d82e11cd50baead195a51e620bac78455a585c60bf478b55a39c9a39441728e56ab433f6473182e91cf93f6617f82f905ce3f62acfc0130016020aacec7d30fc2566e0eb8003047556669a39395089d4b9e19c92e6ab2f17bc32b51238a6e448aacac581096e472aac9c0592649482e90592e4a53f051c615815f253d486e2c490d1284e04041fa921b02ed5646ac7845109a5563e2a4854509a5563615782b116ad562e00a801b01955626607958798b21da462b5585981a560e3b2876718a9560607b8172a7ff4ffc4bd557f837606f4114557d813e091a91fc5310b0648fc936557b966655e65968763166155de9b480eaaaeb08cc115955780b6079a745d5571d1555cea2c8274a71315340aac15902aa016401e9388aae300fcab7c5f1039955b626e84d7022d55ae884934f8df20b420c5c167024a0eac0c551358b1e4d3c89a8756aad3175c301842b0d8e18a2ab3c0df19f91ece8ac810910aa1ecc0bb55658016032aab1c4fd0a0a10c2203c53d080d3fce0f993b49f9b3fcc78b8fd905da3f327f9d5631e620b6c7f9556385b20b84791552583765494a004f41866207441618f40882301042fc870d0821545638c87170ba6359ca8a55618026078aaafc03f2801557602b828503ad556e77d8f1f03ee3b9a745ce7f1d06083474555599c9e0bac7915557aaae080c0ff8ec0aaaf3a941038ea0aaab336421055538792)) (q (ReplayFast.packedGroup 6 0xb2638d8005049e099414b8b870cc60ef418e830705aa221c40783b106ae0d847c18fc284cb1c6c1de80050e3a18540de8f6b0d7209941648c5913121c942e985f31edd0b2638d83bd0d22185428e86e51ed20b242ea8df309320eca132c71b077a3dac00286150a3a099437292091ed20b242ea8df307670a8423b8b7285933da47b5851d0a1e086c15e8d2108aa10ac5f842658d7218546068265056e1752132c6b91be609661508b84800b1c6c0028259079e0f2c1d982c90cd609947b343b3877a0f3c1278f6a8593185438d871d000a09641e783cb037a1ae4164872507661d4c1278f6687670f3c1278f6e859331644c5914484b30f441e783cb1f2a09647ac40058e360a5c0028239970e1d945c24005879e0f4440682971f961a4428e88111f361b84002943709322dca002c80d07a20f3c7e58ea110223e6c37086af063a3e24331829707920c1c03082390d2a1a642d98475000a08fc3ed87dd0fd6203c16483b301e203cc0c08e5d0192002c0d7911b022d0016047800501920b240c0878d10160eca408c663052e0b5411cc885213a08e2406c2971f960f3c18e871b060e143c1de869d07662e1c3b28767170a526437286e28d3b198c14b880d101620443f5909d10da08fc16a8005012602447e482c91c2a36d42d98061264a11d434e4fcb87a20f3c1e5831d0e360e7c8b08fe106c23f2a8b0c31d06424d6c12c8f949fc3093c7b383bd1ed62e1c39287531edd3f2e1de8fc3170e3e0e3a98fe09bc70c741908f6d06f6378c3598c0d17c20f3c7b383611f853db618e871b22c21acc35c9231181e0e5c5e18f6d068e2c4410e8b5b052e3e0a7b6cf6d06c23f2a918c3cf0eca3db47e58361072e2f8a8b0cc0d072e43265f0839f1709378e1bd8fef1ec60f3c5e14b458c2a378c9e88b449bc7175470c8b638dbe0afa5a2c31d064218542ea8ce11c220afc37386e51c2a2d14125825d1be6378c14b820915e92d167038e111c1e0d541e58bc3168744bcad84b4187ca0fac59ac19329011a76331869c82870edc1dc8143034a0684b4a45abad1e2df20a1c5ab166a050c9ec4b35966a2e1c9c7870d19e61cd4b1a8edb248d2cd60a18b8516f616ac5c084bf0afe149c1db8b4d07722cf41cd859f10be21844018d3b148626fe1c6911f021245822d5d23116c226fc2d58b6b26c627244478a42937f47945bd45ab876e2d320a1c3b707724c5c0d2923323ca2d8c59a8b4116862d1cab289bf024601c42d5854516960cf40a145ab968647945a3858524662d041fb85290b5628c426280b121922d12ab2cb4323ca2d1c2c2923316820fdc29481292b42151c51884c502b202c45a280692191050eab2852902864b92ab2c1051461334e06a8cd286ef02541bb9324947728d451b83f71475463e08b80092ac92d8e98b936316c511ee20a83f708b253548c7847a96c74c5c0d291e52466423cb07858d1fa214942d4849d16c62722b4bc83b08dd2d8e5218b7b02ca2d84082807129962da44168b62911f059429b83f7111d4c5e5c0945703420edc1dc9316ad2b2e0498bc9c9167a4c5c52154578732515a8fbd40b23ed5a4e2618410ad23192c37551f78a7e47dab47c76317094c5e0918333262e2d32b46c333020638f2b45c023022d12965b08b73094a2e02b44cd0d03ea3ba2964c229259208cab43c64b0de104de09b8ce501055a1605b9054a41701c4905568383da3e6ab40c15f295553e638d94f8a4b71c6c92d50f582460b0c87a54f98a8a496a827c4a3209d412e8258eb0a4fb20d423851e7823e49f28bfc1032272440488c5115a316479cb05482d820a161c29a882d22fe1cac392813d214653e2416c82d106618bc3b09114ac071c34b01520b8682482ab3fc341020e45c2afdc15f2bf644e2aaac545224e131c32490e50b161cd428e9554a23314dc88c488f820a02c4447567d816205dc3d687af0f421e6409e83d926c959ee7b58f9b04f609fc7a4817f1c2959e67a48e1505223daa41fc123107d59de0de81bb0455450e2c39142a5ab1624058815f25aa410aaaac44d2be217e4957477b8ef65552b3ac339229559660af80bf2cb159ce0af8890ace3012c8de4d0f82be49b468781848823153487286490a3a1cd4226841108a91fce38187f2a0db167c8369188acdf112c269415b82b60e129a5c12d06520ed4440529d8df240e22b2c5650ced0626060934b2a5e062283cc7190c621cea377c7190e2e1bba824c5212092020439e90788ddf1bc494e86eeacdb34ac68a81eb1a1559ae3fb904cacd306c471e56358b1e135c9c7870d0f1e1cd467983ef0bde012ca7b85190e321c5caa685d3233a58d29aac33326a9449675691251d71599e86a8326a42b00f490a5665812a40d2b31c395076a0f9ab30c58f0a7e1c348e147f3a2b20e3408487f2a9a30d0471e52578b02534281fc58302be495c81f565f8672048cb2ed19f2cb744048905659855a02c43bf5629ac52448ab2bcf4904063ceab2ad5471a2d594e79e8e0305223d6ab28c3f721913d0e0e88f42ac9f048c891520b820e482ab26c5490c924b72b25c533256954660919518a3ef4e3c386858f270647da7a1c2c307523d0a0b9c01f004605cc956564980e657462c295d0ac8f01bc88156458b06040c0b2838d2205050e8518142ac8701bc0b39062ac83162493f563f82be) (q (ReplayFast.packedGroup 6 0xd841e583cf08fe02c46d64361981a2fe435986b90162373a1aac13b000a0c741908de31eda0f2c1bd8c0d17861acc1aa9372864b04ec38d8615064a0d842ea4385aaee167a1b0c2b9056e5622192c3210e360c740028115027609f41b083850a420c94ac486e70932115460444998ece2f0c5ad83ad0aee2b1c0cf824b0b650c9609d82bb06420c740028115027609f41b08385093a148424c838707c606741928633a88e2b82192c7630b0614c45f08ae502ca48fc192940f0202313c8988a0489330c8418e8005022a09f41b083850a3a148424c876317c216cc0cf8ae5075a2e122d9c567282112663488c5517be1acc7b186751702126c3498c42870b44fc1c28ae116860e54a4c8c08870b1d9c298913f093a2d0c1c38395158e057c91f83250202040c60189ed2c4244c21b0c71b093216cc09d871b181e0d8415d8c5886c31c6c190831d000a04ec1c28be30a3a1acc3198f6307c63ad41b08e9a8c671a4433a8b8709361a4c62343858e8e0e1224cc71b027618542ea8499056e303a24cc2b92b0d09f609d871b04fa12622bbc2a1052e15da24cca8b150a1d9c3b18a6705762a2213ec71b04fa12642d3ca8b0eca299a24cca891486045413e8a67079e04ec15082b9168909f609d80050a1e1634698960f07c628643ae874704f904ee002813b0d5e1b0435986b91f723e7418e8f8f0c2a147428c85150a420b7c7df85ed0ca6086416d8f0084cb2ff43498b5a8277001408a8265064256e409d43bd8d3216c434d43b395ce30f4b208c4684fb295c1d68a428277001408a826504fa0ecc09d828b16b504ee002811504ca09f41d98a67158e12641de871b181e2b1c5338c090a62057c24e81af17f2160c2cf886b0f3614842879365259a01a409d815913d9126624e84c517f22ff494f80c10f26455a1dec1af1d410ece38d83cb079e0f447ca839707662aec1cf8aa687670f2c1d083b314ae13145e89641287109f638d827d181e0f2c1e783d11f2a0e5c1de427d84fa0f2c1e783d11f2a0e5c1e883cf063a0c8424c935b1eb20a5c5a64499879e0f441e58f95000a045413284991c020a8452182571b4a02c495c449980c2126404f84c5019509f618e832104fa1d1c0b6845d872e0dfa13ec94f000a1a4408a82650dd61c741908615037a2d6c14582a1052e169c6f8827d00c217b42e9919d0cee121422e80ca8b4f0c7419085210b4e38040cf8dff0ace15e43ae825105b6377a2d3c67514ce2f0c0b2849d0642185428c85150a42143c0de85d50c9a190410f8bf10a6a18cc2b3818d248a169c4f68c090c7f160ca074633929e4674533819b0af616845fc81b1181249dc96644998ece11565ef839f17010ef66078be3073e2e1a1d9c3a129221d9c5f14357a5da1d72164c34921690996190871b0a1e0b24ac48d310b423034ad890c8822b0014348871b0642143c08a86ed04c90b5635f86c10d663eca08ac0050d221c6c30a850f022a35a42ea86e90c65045616a80050d22143c08a86e907665a3c1ab43b38d22001408a86e90a3a126416a831d0e360c8428782a1052e15dc12483b3049618fc12386730e360c8430a851d0a42143c371875d2b12159c15b819f27a257b422a8c11077918fe3488005022a1ba438d86150a1e004c0f18633856e1b8cac443b38e8e0eca2bbcdf90e5637ca1d9c6e32b120e161ca912f0eb90456348851d05aa001418e871d0e360c8430a85210a1e06f410e86e5022a0a8414b81e327a2002400c83b30c7e18cc227919d270a1d7412e824b0f0a19dc6f98ddd0aee08140cf83852bd90ece32b85ed257e092c6f987271bf9045628783b30dc6087428e84990e3604548da869d0c2a147428781e327a20024a14469d8e3608748da871d0c2a143c0de858f094a1a7499f956e8d3b0c7430a851d0a1e1a742778b8116e62dac2508e54894b163c88b910707de174a08ac21d0a1e18fc2f885ef0bda4afc85b8b5b063a1854290850f07c6078c9e884a502b2045472a46e5843a1c6c30a851d0a321454290850f0ca619642f7869da7a2113a1d9c50f0ece0d5e3718b8085ab0014348871b0c2a14741ab8c590dda1ba46b4821d0932311c1d982d48b672e1c1d8c3a7073e0ec21d9c4a318790b5659983b305aa09245c393d105420ef67098de7040a339a16ac2d51bed0ece14b8b8687632b9c89f8be286af001438d86bf0d821acc35c8fb3205a35a471682d585422e1a132c6e305925622002c005037a09944a7946e84fb1a44145829704fa1c9c7ac426586420994164c39907c90996132871b077a001418e83210c2a0b541ab83b105922f8c5c382a1049e0dec1f183b3057a316435c8e98876717549e88b331bf2084466f42c9849e0994393872b06421c6c18e8005077a0b541ab83b11f0a0ecc6fc82a105922d321d9c5f3063a1c741908615037a0ecc2e9875306f6250a1d9c3210a3214543a9875107ce0ff40c6809d298d0ec66078bc30e561c9c127837b0ea63e121abc3210e360c7400283bd04ca0b5412783b106ae303a1d8c3210e360c7400283bd04ca0b540de83b1131651ba1d8c24f0e360ef418e83210e563d847be83e31d310d5e39587271ec23e143a98f7c85ab08d414b8b5b170e1cac1648b4d06ae0d847c18fd485930e541bd4265849e099414b871b077a001418e830705923f241b0869d0761) (ReplayFast.packedGroup 6 0x23aa0f2c167289d062634c935105be0ba4aac413f827e06240d08361282506260c585cb0b9e17442e285bf0aba129c2ae818903ca062c26a85cb0b9e17442e285bf024a500c4bd87dd028115760c4818b027e25b42ae81e5120e030409284d505762604255889f22664b4434885770c92221634686ea894f500c48143259f9a0af4aeb95d2857b3f3417895d283cb0eac483413f827e253a0c4c54d031604fc4b6801f003206244919419064a23cc06481af18f106262a6818b06a625b42e5801f0b8a00640f288850312506438d832524ba032412386ad110e134415e84ab094d221e040864f28410af66668c811956344c14c8b6e8313172c2e785d10b8a16fc49588a912da12ac1cd80110b96008c00f85c50032192c82382bd124a062447781a1283a55d4356826b0dd522161a9892f0b9e008c44241e586a6173c0118887115a22142e280191212079445548ad803e00640d0812901960672455c18b125625b40088023003e006406488ef123603042558e111bde54bc0fc81f32939221e443892f0a9a00442e28019025a1c6c873911d010e078c9a58156910f062c1a985cb0b9e17442e285bf110e22a6a018bb2910f173c01185c5003204b438d81e3285d2216096871b2ccd20361798eac90170fbc40647dd910a4b422aec55d11be161c405457787de4e3c4aa455d8b0615fc3f544d582ce0594461418b827e25b42bb87dd03162434479418b8b2e506449183530b260fbc0c081670182062c3df938f0b1a23440b989490e7e13542c3855d08b2251a3eed3630aef151409f85770fba1e14443960f11f5221e4b68577027e1f7444388a908b200443c280230222165c1a98593003e13542c2908f034a230c05a8165020a128c05891391b0a1ea42d088570e7e05ca454c5452c1e22aa443c577027e1f742a2960f11ed1f76479894706a61e144a488b111a204142a283251246008c2e782d70022044400f80b501620b0c6c0457792da15dc2c681670302165c1a981730e7e22fc3d587eb0b1213fa3d5c1670b0a13fe08f84fe8aef0fbc9c7816712da0044011801f003222d44af811f252e235c3db85870f5504fe1f7813f110e241c0b387dd11e22464456938f0aee22e408d90cf07121edc69d90c71151246647887dd0b2e221c483896d07de0044011801f003250649c788cd12520e2c2c3927f124d23c64b68887120e1f744b4816706a611642c990430f6e165c2c681730e7e23c440748b38b1a05ca3eec7dd1301221e3ee813f12da2464443890d1301221e45d88bd110e1e1445488b5116622e41c5816523120fdc3d7883b2c15246609f88bf0b96173c2e885c50b7e500c486c1a3211d20369c788fa8fbb1f74483880d06a60e840b38769110a203c00885cf004616fc9688f87024a2184497862f1312506438d925d22f243540e689190e020cfc9798cb705ce327a442c4ab12d9203609f88be8fbb166c09f8769101e262447588bf12a650647c3892f10be21841ce88031a7626fa09fc885101a166c09f811b09fa048c47587dd12560c94392854912de255c2c394ef09c91f76442880d11d6173c2e885bf0b961714a01880f233e34ec4308f8712a6262209fc13f0fd604fc442880d101614cc2c1914082830fbc9c78970827f173c2e885bf0b9617144b68885101a500c2968141064a1524475838b02ca22448cf81050b0e597438087ad1a7613941a587a110c21cd409f87dd0c9625ecb1989588fbb243c48684271f0d050629684df0b9e17442df85cb0b8a221440694030022008c00f80190fba2cc446f88cd0672254c7c388630f4250340a04b3187160594448965d0e020ce41a592251211203609c8785166220344bc47dd91c21f745d9480d8b3a23ac3ee880c96631674091880c95fb44048914887898e4b2a442c907101e224c4754811894258da407c3ef271e25e2405c3ef101520364c0892f026a15da405d38f12dd1fae1f780110046007c00c938f11b11f7619c965c8f1b0b0c1ce8fc48f0b0fbc0088023021e103a2bbc71b0aed1a6e3a3869a8e4b14fc38d93808dcb1504279469b8b3605b49564699a6a2509416e82e71e4515de2cb854527010d86a0580112d150d561129570864b1c6c2cd813527010c760af922f250d09f62b8856b0a4508e62af85610c1504ee2ea832a822b197c2f1867b210a4e82002c71b0c2a045409d827d064a0d8400286e7098e131415c82bb03c64f440048013016a08e45a28699079e02c45fc423985422dac058869a800b0c9409d80050e36185411c82b727a21b9418e82a1170a2e1c57a89c90d660d3c0378d48863b0c9411c813b0c2a0adc9e886e506c2001438d831d0aee0d5414b86b31bf51b960d392468aef2e142bb839926c10c7609d82390c2a0adc9e88361064a001418e871b0642092412583e7034e0d543598e0b1bd20b6c70b435598b22814598834f00de338211cc361064a04ec002871b0c2a06f41aa824b047230344a78b5b0d661ae4150858d0eba1d6471885ed233908e61e583cf04720a84707469d95fa277234dcb5b16c22dcc1e780c119aa363455380710346272234ccd791ae6333c3958211166515de35986b91c61126657280c118890d8609d80050e3618546b485d506c20ae415b8c59181e1acc35c83cf1ff10d8609d86150baa35a413e800505720adc1aa824b049a))))) (q (q (q (ReplayFast.packedGroup 6 0x51ec20548d38a2e50c244ec6611139233ea8b80c4919314cc8b848bf8e3a538245dc34329e522d62c6930c9167162ca4948b18b1e5252457c21f27a122b638c860d194922a63a492548f4f0f443d3488f904e4232442c5e923aa06ca416c05b276d203e25984bd0cf920361df8143078d202e02393fb26564a423f5c5e3206d0dbe13f809327c103f61b780fd21111eae78f81fd1dcd1e4e3c987ab20ca08341058d1c8f571e4c68a8f3b041e3d223c9c7930f5607d40fb8d468f571e4c69581fd1f351e4e0f981fb03f234ca390c7930e42556c0f981fb1dfd1e4e3c9965703fe081c79f47939dce3b8c1068eee8e4307ac0f896828d47178c9d045bf9d5216fc35b86bd1db116fe75386b11d4916a6abc8b2e8abb157414382851af515766cf828d1add1356173880c87571f9415a4367856a42e40ea418b83163a4c1408e8e83170a1c13d8e9c82e716f48db41118a9a068492240c9871a0b0c1d58167024a0cccaa8963f0aa60d9a062c8eb0192057c062896d02e604444c041738a62540c4b441118aba0344088413f8b1a16a43718547035104464c481110eca0312088c94f018a04443b18988822315741ca8747019226042c6936311d61d6c3c288bf0e0243844bc40c9827e250c06280c90316135445d89070022008c0b9811111be25bc082817312de258c46f87230022173c00f85bf0e2602d4381869b8162361a26ac4d5120d15e60088019010a007c05a88b1128e234486689448317241c2cd80c50e4604a42ae85790a8e062a2bcc9810193032448341738b1e1a6a064c0c50e46506c09f8943214223ac45f869b072a25a42c7935f12f103162bc8907018a253c0b980c9131623ac9b1858d21e6203c45f870121c105ce06280c90b2e15e409f896d1262233c0af9363115e1e1449b85870b1a05cc39f84ff126903164c580c9018a15e42cb94190ca30f248c040c5818a24ba2e8c15f030d03462c695ea818b262c06288c907de4e3ca02891c818b23ac4b680c5074a0f2400c801f0af203444c583ef0022008c9c78117078a374c084880e819303244c045798192260409f894309ab163434d4319841a081c68340c9931615e418c8019003e03242ce896d07de0fc42e884cb0a921924229806909aa12ac32888f71016160429388c30b3e02c4435879b01cd19461f7938f095619443f5904f12c119467c3885f10d648e43cd869101da0a8c44245d187de12ac96585d1018238ac1f7938f208917461f78011003e23dc40588f507ee02d46e488c28af3173c011801f003215740b68579076e1d1c1ca837f019644fc1694579929e25b42ce85cb0b8a15e426786a30022007c05a84ab12d2262447580b11a2637322bcc98b07de4e3c4b684ab07e2203c4b488eb1f0e218443588370f36582c82285490c92114c0349365055224822aec13f128513ce2a4845289ab03042ae44a98c9646a2216c52124b90d861cd928686bb0414973418ba3461c8209fc8a9031604fc18cc59d0b96173c2e885c50b7e0b5ea018988827f062c1b0813f12da0b5c9b1898911d61e1400880230222163445f8979020a0c64911865112b618747224319820a14e40d2890721c2079439392f085af4ffc0c5c2d70316260216bc2d712da23ac45f858312d21284a0742d792d2062c4b6801f003210b482382d70302059c06483190a62540a18cc1670022007c05a845911be243c05884a3018248f43c9918d1ae50b5e216854b03160b5c3d588fe85af12a4216854b0022007c05a896d08b2164c2e784d900460fc429885811022217c4308d3b11d60d4c0b280b1231231c4637835d10ae362c1ac82d706323642254c96d0946004400f80b508b2062c1b083530b96068426a88c311fe160c05885311022218469d8837231211c41c38679057611ae1238274885b062c1b0896d003e006426584f303421354064846b118623d447f80b1085a12a447d446b8022007c05a845907de128c060923d1aee38ac42f846b0162234c44488de89e7062c265896d003e006441684f309be062c2658579118623d40588d928af30d8400f80190252032c0cc85670af2588a279c18b099613cc4b6801f003220b60c080c90946376a279c96d0316132c2548011003e02d44b788db09424642254c18b12da0fbc2a0858f09e604043d584a309511eae1b0813f0b3604a439083b9115912a626a88c311fe02c496d418b86c24d8c45f818b0022007c05a87ab06c225b4254882d034a230c47a888f0f0a23ea416c011003202141f78023003e4794088882d11a623641fb807119fd20b641690cd12a920b608293068953235c47b8951034a01c425491e5105a25823d5c59706a625b40c0818b0f0a22cc39f88bf12d21eac46d895500e2413a455c0110d33007c05a455d818623b21b0c8a90aba253c455869883170fbc00883f10032150c0c584c706c122ae3b39153130122a609f898a913f0fbc00880230b1e043c27946998d322622443c33922451a6609f898b0eca253a2aec94f027e25b42ae895b0d3223aa3eec3f709c91a664c589690b1205941c583ef231249fc3d7883b2c16241c822840f0a76040434c90ed117d1a661a6857780e2440a2aec13f094f253c25387671301129ea0d897c86c3020c227434f8a720d3cb21418b87de0fc42a184c72a0904fe4b6818b027e22fc4c084ab0c7e) (ReplayFast.packedGroup 6 0x4b40ab850f064d3db68e18bb29ed7199436c90d898df024463795c69ed34bac5734f638a9a3d86380911c9c9f040c7274f5980164d4a7a4c14d1e7f00f408746318c62359a729c1071e45393e1a28e4e9b17394c6c58e649ca70b6c16e8e529e470fdc25792429e3f333437d4f0ba236162c29d84d70b2e3394042949b0882103c6e4954d25fd3c1675c8cfd04223b2a780c43f06c93bbe66c93d09da31a4c23e4929811619644944b159d523b441da83dd056e16f617285bd1dde2c5400693969dff1d1c133824d0eb216cc1c193971df3006c9be45bd85ca512c94e85bd28ee3afa76bc12502120c72768cea907ba0adc757c2e51d5e3afc4408ee29d5f3b5c172c2e51da23abc77c82ed05e23a04a6b8eb69da30b6c16f82d905ba3b4474294d71c7d0b9675c8ead224a0b8c1728e3d29ae3b1277ccead1d5e0bbc71d4eef962a51247714ee78b86429a4b8c28f046e427c4b84ee39db23ae474282f31c7d3b6676c8e8305f238f276cc2ed05de38ca75fd1131d7e0bec1788e829d7f3b141768e8c9d6712fc25b8b1e9d133a2475f82db1d653b5e76b8b1521120034a244ed7809251c42de81cc9d6b3f9c7928eb505ea0bcc80388811ce93ad67f38f2505b63f3a754c39907cd3a9eaf68af49d4b2bd458183a915f13a76a1e89b892532c6c03889289d3704aca834e999d3208141058efe9d333e6c1008f1e9d270684094938923911bee168934f0df645e2747d58b231d395e72b86808b2312dc7c3810910c234ec2c84e7382ae395e9258152907b565408f91e88f6302c43d8883d241a4622447c5e1111e0ffa72ad18307b538c61c7838914a92aa6af28aad073a2ae23c6c32f0f1924669d9891915520ea41d78ab09553544c5544e2d9c5a38c47c982db1e0938c617a82df1df138b67d08efb05d23e22715cf8d1f320b7c7db4e178a2a41ec8864e15a4a21cd2709d42721ae4342708c38f0212382e8638dffa0e24b926fec537105e1e8490f842e9bf701642458df29bf31ac49eb43ff8bc200cc1ff4df3813e032a6f8c5dd041240da6f4c663052608ea37fc7070dfd2ce65aa8aa116ea2ce4a028a3c96ff37a45aa8b7d0eca2dfa6f7c53f0a45065e2f882230ca9017e02f81969bd337a45ab8767170537a63b1876916b1379e1b994710649378e16183a9066a3f126efc7a909fa3b5a6eec00924250d3e05f834e9bb7040c1a296468f6b1ed46bc4d1b82ca346c7ab4cdf99be345a6e9c1db0655373e084810313c9372600592009b6f04b43bd832c9b6b040c6d9c071232932de1998cb69b63041c52f4d9f8692041c3818e729a3b347488e45ef8bde17b48834d93820253ea6c5c2f31e15361e1a4933c9b0b00340434d81875a254a6bcc583111135de0c98e0e9adf015c30182851f0134762f6873a95b7312c0d18ada99bf337c7a84d13809255ba683c73b194a15140d64cff85220a647aa4ce79a5a07f47d44cdf84123ba2667c4dd2bc133362a6911c996f0b0c7e14cab832606ba28bc5150a2e0c9a64fc3a31709326e2f795a299330f645104c818d6e197c236867c89b306fc26d84d90cd645ca5b7c1f716dd31e61418ff298e3004c3554c6fa18a4f82635c31523a5310e10b93d0982b083464c4c1385024eaa608c4d709ba53c25b7c6032ab92d1614394de966f01049fc4b35a7d65642598c42917dd2cbe0c9926e937f086c9e6498b808655b24c0c193218125f622091ee92e3015c14d81d292df00ec26c84dd012a5332285c7cb10ba31aa284c5090a1525b6a75869692d3425ca6b910692c31804016820908564c8c81b495f85ea3f8a4a4c94917f1256e2dc85bb0d49254625d84bf18290dae00c801f018d02760c983e107861d1c4ad819307c2254404e81a92b9606bc26282bf078a0c841e185150b4212142cc857b26de0dac03c822f04c21d724adc19307c20f140c983e1013a06a4ae58951035e131415f85470b4212248968599025a4874a1993810a460f0c26d90512b612566293925692af14a489547b58f6a3d5a4aac4b9097e304a4a9c4b92cb125460c983e1128512362cc8513091a15ea4a4c47f187902761f08193013a1b9c4a1488b9b6625246db437391160dcc64d8e5105ea39f2192c3252ba63f324a1c13f035d027604e8397128525262328db0928b005400d80c6864b575419242cf8d4a21fc16749378bda1c4a1b9c88b19360bb41788e56813b0f8415f82272b96064c0d481af0a8e02740ab851700be4dbc06380a1126d02761f0819324de572c1b9809d014255b449b437387c2064c0d48149128606bc2a383732b9522869f3807686e7031c031801524de166408b956d1dc2162c30589310b4a166424284c106e602d4450494387c2064c1e14937835e16642c6857b0e8e0f0a49ac1b30fd640321bac66305260dd2498c71b07890dd69dd909f04750dce1ba8372905b086c416492f925e3eec3628fbc925f1acc35c8fb8925318746814925812a122cb1249238bae18043bb92070c5124760a696152405246e36f931492334ecc59b490f8b0e5772442c0391109243604f8b34921300e494a49078a5a586a47bc53b2b5923d62f095a491a7137446948f38a5a5862467c58d1fa122fe1f988ce8e931d2445f48f1a8460312052c0a5295d191ea91864691df14dc8fe48edab3642ba46dc3ed258d23662a092928817)) (q (ReplayFast.packedGroup 6 0x2f5a8dacae1280a2ec2449cae111262f7a8d1c52319b256ca46dc07111b546565ef8a03184a43a4596510b82be14b41c7910a86bb14b41ae507382460ce48395191872e4c028c7c415093e051c8ed518d8162584482a44338c4210ca8bfc2911d2d45a629494caa2af0accaef512590ee19ea7edcfdb171a0e8c5a5510bacfe4404863507f8b0e44848518906a09f41641694fdb873e0e7459d4fd19c06442c7ad48fb894623ea7c0c03b1cd602d279bc5db1add3b462d993f08843005409384209bbf377c75c4e9384e2523c13a4ddf87b23a8a0bac27b02e9269626f8113079206b46ef89a502120cbc71e4ddf820a534267cc6cb1f4d2f5e0af90c71bbe226a446c16517ad1fb6161888d25f61fb427e84fb2cd5312e7a886c51ea506662b38198989305941c58bd7873a431c69d88172a012dd6152881707b527f64ba89fd01a22d760888b5c93fb13fc4ba811117ae27f45ec8b7521e2312a5bac38b02ca2de48a98c1f055201c45ba4bd789fe25d44ff8b7b17ae1d9c6264bd7a2a60aa461080711862162405884b326ca1e5469d89ef17b52dd661884b326ca45a48c44b5da1e231325a3d4ab016230c24fbc953186127be0b2838b02f925e61ed88171a7625e24bac975189d269e0d4922292f34624618497598a21d9427f48f9855a3b4227fc111180513e60f58f288223044453f43ad803602d2088c3ad09fe04448508adc875b0eb447c84ff02224284618858902be12dc4ba8979231a30ac42f88890b3e13f427c8fdb18425a4c620497992ea30c447c8c51175a14c48c74975875a04441da95b8875b13fc08890a115ba30c41d68bad189e22dc5bd43ad91f213fc088812d076a0eb48924807807a201c04343ad8a9a1c6cae192d723260cac165860d043a44720acd34304e104ae09581588223044427f83ad0342515a47cc4ff26c63132414d4191d250eb65ed8add09fe044461883ad078e56e21d6c12d10522dec25b80b10b120eb4afc8f370a4a13f40349277063920a69b18f8116ea20a47ab411189fe30c447c81a112ea2f5c0b293631892449483f8111020201a405884b722721ebc1cc879925460faa4bacbdb09fe23e4618816526c612e40588c4d12f225d48928e9320fe04440a1810100d20ab48ab913891f3313c5ed8c31232a2b72414c7b71a760e348c444ff94fe20a447c80d109fd24a6004961491f313fc414851111f227fa47dc0b10b12116494f927c91f320a46188c4f15ba12e4058858d0b12057c08f88b925162db4a4d917f16b922e605f8cf928b522de1d7895289ff27fc618882909fe22dc058858d034a488c61088290b1a06947e891dd093a30c4620845916f6030cb0f917d23e122de5ed882909fe0694847858d2446477424e8c31184227fc03880b102ca31446278b7b0c3a0ab407787950f2e34ec41787a12312558c8b7838728fa24a227fc82918623e045a3915309fe22dc45c89a713de413c8d189f689ff2f6c27f8b471052464447c88fb15aa468e2628399116a1a3415d8fcd257e1bc28c8c829168e454c6108c31016212cc0388b7b1e6f3d5c05f87bb0f32039a27fcc31168e20a47c084ff15b92f4e1c68dda968f20a42c691912346275c5598bd717a6526c5e38f37168d468e56e8c4f186246566c08b7aa32327fc8c88c30a09f03048279641250a26d41c3884925561efcaa044ff8b1a162427f873f2c45464656e91e7189d3e060af8165156520a653f882913fd04661a2811890533e0461888290162313425b959510c621ac3d0879b2c962eb489f80b725ae0a8c0754829986231342998add10522eb48c7d25716f520a6ae08f80892f125c2674007800e17844148400a31b2b745d694fd16f53e0653f8bdb13fe31347c08c30a307158c2ba875aa2e7040c88c516587720f928b0c17722af45a407751458016091a899c803223d44ae06f8ea0a24b313c3b18c508277497489f83bb027544760f193d1001256f2889c49b0189441e880926ca1e3300c3b38c50a1b350d460143e9826a0ee438d832b2b8643c40b4819d07d24224b1350cf8f721e841a49122a19b03048ec949c9e6f12f405f8f3719f333a48f5496983e234523bdc31f06421dea289d33f12d25124a7a448d80e20d048b280ee80c7018c289857b091a33e2864c03f2ae5431601f94589b9f0114ab742eb838206ec1754db19b9e36c44ca50c19ace1d6285ccf670522383a85bce6f1e360b9c7e250af84f609fc6f549bb91760d0419f89baa11b423459950a797021d9c5c3509f818a1664956508d8ece2cb2344c689271e443402591bb252142167bd828d1be941be3a38382a0cb0fc41f984930189411e286906ea08b57c459b844ca087443439d502d872a48b2803c7a125690d8608f88f310960f94615836092af16144ab4ff9878e0f927f9c6ed0c0e1bc27f1c58f0e861c243ad4fe182be047cb2d81789f9f18d48ce4fcb8d561baa72dcfcb1cb639727e5d45d1cb7396c1778fca9cb7397c16c8e5a9f9b15d49c6919c9f970b747c54fc9850a3ce27dfc11329ee3efa17bc2f71d193f0e26b96068193040c0644021801e008408b4fbfa33a44d27dbc54d20f2359ca8a91789f43005400481169f3b042408189d69f373d64ac04f8fa21a1cda7c6cae11f0b16445694f838b222f427c0c4b70c7d13de2c784f69efb042408189fe8a1f) (q (ReplayFast.packedGroup 6 0x5948db8ad31c222b3a449c8db1126555437d8af9280a057c8ea4af987920f0455d878d155d26965818bc92c922f4246dc0d109cb224c38d8ccd21ca1c047c6815f11b6149c1c784e51999236e6128109071e421a449c38f236a3e140af8893280a431c57c8b3d1a760cfc8f38b749127057c29384e52449204637086e704f110b621681af21ed104638c87170d0901d60bd818300ea2044208815f0792460444988db13b920468858411879246044d484111022224a208cabb1352597c557407582f6060c208871b21ca01d40af910b238501d6208871b21ca2cb403a4411974610442ce89a4965b137c1e4864b244a044c0848701165a1c6c6838e3d07aa0e5c71f4b2d965a2e8e885940513a12cb64d49675155d01d64d48a9b15a601d4567441195c22abcaaa9072830705ec208818286bb02c41ae47058c964122208cba322c6104438d8ccd21ca49743808f61165a149c08493670e092cb62c3845517be2cb4084833f127d2e8e09d841095ef0cbc19f8af68ddf489492e864b05460aa4b3b89210d1a3edc37786eb209256ea09dc54d20f204a409d4411a2c62f5c5d18eff1ec23d8c57c838f067e10427b1c32f1ec22f5c1c78411a1d6127425d84b7082230627b0c2af05522bd277fd16317ae37fc8b18bd70746322a5d1cbd7244a3bfc7b08f630b220cbc5d14f638e020e3c1ed88170c5e57fa7b0c2a919153bfe5eb8c8b074637fe2c88ba2991716445b54bd797022ec415483a302120e3c8f7413b8e3604ea446c0b120790c9e1578bd4830705ec0c18327257a13148a989f50b0e137c4f8945313f204242949114864f05ec0c180d102f6454c19394f9111a0d04905919717910c9e082915317ae02c419387ad2c110c9e082832697af2f44b2f8ba297ab12cc0399364911b22345e8435d9bfe05da193c7a1109e0d749728b9c830705ec1938182974f0a9449fc38b2335060e0c189dd1406059446dc38b0a4e13940b2952923851396380889a8307060c2728811871e14b408288db0e0223cc44888550c5e05943b0886117a21c1440883410c9215245ea813d00d24b7246dc71b0a5a041491291bb0e0a0594966888d964243a460c470597a23c8c5e444e58a5a161c1c7870502ca597c272889117460fdc380952917391c160828b8f0e0a2f422adc6490a92156a0c1cbdf02ca0e2cb2f889117621c0438d8182864f05ec1938a03093316444fa4327879245341c783270b221262382c12306ba0ce483f922b0f3e119c9ac44999746042426f811306721262193c3c9229a0c9a24cc3971cd90c9e0848bb12cea0d74380879f0c5e30dc97295291849060e8dd9225232905ee24c817b064e1c140c192bc8e0b0c9c3288498864f05ec24c8b8505521c120bdc499111a194495e83c902f60aac46d83c3071e04245d3871b025a33348c9832706561c0438394712a6647641e78e5c91b74af40bd858d0a8a161c46d8ccd0e0204241c7893f17ae56c433c9186927f3334380812d0e36137c1cd83a7079e0c9c19582c1059622b497d911d0a52573c56748db8e8e163495e8109071e56c41cb86790eb61c048bd417b8b0e2a9c0af940502120e3c59e817b199a1ea43808c2b113613f4294929716c213045b9488d89323d841558705a2c615142c3810919160e3c4468eff0e361c144ee839f220a34ec40b83db067e1cdc39d89bd0e02193c9b3852913e11c162c38109071e137c08983411ec60f6c40b88191a7618bc3d0919f02ee431c4798907224204f449f81610e0a048446d4f63826a1c6c1e4839b1cba1ceca99832a9dff0e3c5c789d123a60e7c1a09198911b0e3c4464c8ba2c6042426f81130b1a15142cb87471ec6322c1c783971cbe3bfc5d18c8f8162360a645c16d0e3604d41dd913f00c6148c64783cf19153d8e08483a3071e540440b88191a761e840bb835d016227d27b0d1630a8a2724084852d071e3d8c5a6965f26ce3d8459e4f63a2c627246248b3d227e02dc8c68b6a98931d1c2c696750e02584a24cc49918913cee656946d1e75312662a85911875126624c8c4923ba1da457091b5071e0e9c7b18bd6989312648fe91dd0ed20e3c1558bdf08aa0594624871b218e34ec40b83db067e45e48c98b2d0e02193c9b38529184931265ef8c49176147f68ee876902120e3c8fe913f016e463461b51fd97620e8c1c782ab23df540440b8d3b02ee02c461b51e9897e03b28f3c3a707462aba5e5c9531795457e00981e6893312648af876922162b828eec7691701457e8af84990ed20e3c5ef8b8108aa467c1a082ab2331457e24c8769170247741c782ab07460d748af9500a3bb0f248a68bb0a3b7534c02183ac89331da4501418395ca057c1c79405218e2ecc3d48ccd18561c0444d84fd0a52060c61384c1093147665eb8587157644149b38d3b0a52205c56783db25360cfc54d4ba7a76612742c391db155e474c3d487ad185647644279287174e13f4260918b17460fdc5ce51db8b0e349c6248abaa2f7161c8c3815f1a4e45ec5d185292c822e742608ba6a30f12742c38ad3016211cc0bb8acf0f5e130441d918715ad465e8cb806f2a3922360848307111a0d7419c81230f3e597469d817701622f428eacba31c222e728e9cb8f02ca431a446c38f13a222344ee48939126280a8e1c9f51c2227c2839c9a915a641cc56751b78742) (ReplayFast.packedGroup 6 0xf2408091050f521eb43d78d3b10061fc441d886111122ed419782c30aa60e74180837d055e25244848557111910063de813b17c61bbc20094c30dde24b4094840102760f242c191050f5e34ec3cc8861111230a48b68b3312920cfc15780b1096e24fc94480ea880304ec200839f214d100609d816508021944482c2a9214d194609d83c90dde1ef471885830ca230a4926894912ee2cca328c13b0f7a38c42c1888910c234ec8c48c3c880304ec32883c90dde1504080810b1e922524853813b0b06441469d8861111230a4154890508022ccc9a48c46925b04ec3de8be30f7a04ec4968aa90dde38c42c783c9035e15042c183c1176a2b9c1618d271d620404ab5492d82761ef45f1813b0f7a38c409d83c9035e160c37790a715ce530c68d49058b060cfc5d348fd8b321c7ca7f48c9a6524cfc13947bd8f7a232224fc459093d232603a813b18a11bbe09d8a0702760e3c1a081030dde160c4648be3220a34ec40b90a7073e0aa41ed48c9827601d44fe87bd8b1e57ac32846ef8276315a344c3a3074e2ab2328c13b07925622217c3f107e6444a19bcff11ece0a6470743278e1a1e3c2c791170e8e1a243ab41838e020c0a09dc0750276060c19b83270e1a10ba297c3a50f790c9e32885450b2e14bc92d953f2832464caaa90790c7a1bbc19383870f2b467445a432782be30c48c496410f5e1e6495e84c516460c9c60d46ef8a5e55542a2925b186202c42c48a9315920abc5ea87951a7627bc0688ab28a5f30c41c78add25aa2eb2272c70d1999056e22b815b0ba50cde0c183372c0a58d419bc183027601d456e833702be4af424e8b4716ed0cde56e833713ee2dea19bc3a716f5060e09d897f030614fc2c7870d0f1e4e3c88b84f107de012c19b871b199a1c3c8dd92791f7d0cde3c78101066e1394ae6892d095d139648284afa71e0fbcb3043378f1e4e3c38683c9244a2bdc8528337292e10b41e090dd1fea3c6c1748fc4891b3b5474382e91d6110b62c795ea866f4e3c1f788fd2cc1060e4bf813b00ea0e3c0c183370e36439456e8c4d1862160c1e48c210a5e12bc2cf8d9309c90cde56e8c4d071e27fc7be91071191060e1e48183091a2b741c78bad20a657346158101102a10b4594833716f512362c18add2a6a12344ff418387922b645d4838f02be0e9482987bd185620544b386ef03062c924b3cba9035a044c4b3497f80ea26d44bf48c9868223224dad53916e917be29f858f0e1a1c6c39c85ef2a7e4e3c1f7878f0e920e5c83390d70c6e41424bfc07502762dd43c7810112fe1da45d995cd15c925fe3c783c916720f0486e8bb10f1a2f7a4b3d68d13f51c9606285990e491c3e29f870f2a61127e24f91f092cb51c4a86483786f64c241c0448d871e554209dc0750276580c95e849d22c6163441b897f12ca449ca7c8c31136a1624058848d13de1ebc3cc936505520abc576496593ae044c38d854513fe25947be834125361cec72e8c21044e01c46764837a2c625fc4b3897f22c620da4ebc2b305522dda4bfd16301a2044c2c68c4f05660e3c7be83972b62397c6188267191d12364eb8bc715fe3e74157848c92cf30c405885890b1a449c5d689ff17b6308419c812315fa27ba4b2c38f13fe2f6c594816512e6376a41bcc4f175a27fc5ed82b3073a20da09bc4d7026d10c6ac59058885f162c89385451c2617bc39a440383464792057c10300e259f429b807112ce25946178341082a04f4881879d0f3e1e8c2ac816302c2051c69d908123e205dc2178431017a02bc2ed840292f3309c0588db292ef02c419f8e5492e7162461849419c1e0a7c7f844a1856652e209dc07502761284386938f07de58d44b989410ed2333459e49418b061e3c080870d0b1e1da44a09105073a1ea43d78803107625dc88f873f0d1a1d5a4bbd38f07ea447c2ab888d187525069c783ef1282497c9ef4973894258d41c7938f07de1e3c080870d12fe2f7c6668bb10aa60acc92f8c548aa70cbc1ce9501127e20542a9913289430f246188c4d17b6162405884b713de1ea469d90d909421fdc43089ff1112167c61084fd09f619248c9904d175920de0b2838b067225e209dc075167204ea200c0c322b904ee1c78c31189a0f245ba8401175a437c09d81b0880312dc058858912e625dc1978b7b05520e8c1ed8e55102e206c40e855902c6058469d88370f32219c3d8847102ee03ac44485e1006e100405d92c496eb50d46264b3d8e1a163c29f892d1ed912861e490d9068218fcb2284af094201a4610964d18812ce6386858f134b1d1cb0947dd892a031203ac0750792252405889a507921f7403a813f093a2b9cb408b868eff2e0c57180bf02be1dfc596c0b118712be64a98c3c8fbb26948b18075165a2be44d28a070a5a454c3ee4b2d95f203444d24af9934a01d41e4858d22c62be45f18c59140e2e1c1c581050a5a25248c687dd0186526c6234af9934a01d48b183c918b2281c4a4810518922ed489f80b7071e46323eec0750b0e0f245f18a0712921f74614447b8a52127c23d4ab98d1a22d415c94448b27164c93449a580ea26942c88c3c934b01d462b45678ace444246dc2430482174c012871f277d224e0af8165157113960d790ee83070cdc59c417b878a3aea03ac075030605ec46d838f11261394aaa94f9199a464c380861b134a)))) (q (q (ReplayFast.packedGroup 6 0xfdc53647878cea1e1a4fdc5d71db925ce0388537105e1e844b949f9807648d24fbcf2d05b63f5a4f9c0f9100906765f683f717e905560aa819c93df0ab41538b2a93b7375460a49a795de0ab459540ef89ae03ba4c3c0bf2549260eab38d8e92ff01c40378b0492f301bc58844578e1a044a003c457000d25ce8fd9118916304141ae471d8e3a0b348d6483f855a3e52414c3990d1a0aeca3e88179d261d623dec0b11b811d261dc959b0b3620a234ac0c3093d169638f8dd288ab3b3c1498e96886306bc89844039a5a3e9c2138fa4876304b43a384d70a821d2445888fd0ba50e3e7bb9001051e3d421c5cd2d0557034c701418383ae53ac34a4075a52209e2002c7bd030600145c08bdf08aa01d20cccfe71aee3ae203ac2a912fe205c69d8165071601d48c4847e8307001403a9583000a01d4af5858f08fe31341c780b10f6601d20adc58712e504fe262813e82770aa4578406d872e56c4a6d9050800b001409d838f00da057c41f897513fa151c2c685a51862127426280b12c8252ac5b64121833244a2036c121071e01d40368547000a04ec618897522a6458c3718ac9093a131456a963b153d048603a838f000a04ec4fe806d8f6602c423f400580ea1d9403a847f000a057c1c791890f5230aca1d8b85000a057c1c791890f5230aca1d964129622dca002c0750eca0014036915308062b92036c121296201b45724121800a14ec2c584030b4a127456b807508fe0aac567411da452103a036c4030009001e4298380800b0ec42c583c9134e01d43b283b1000a10c40ad810300ea14e41a1838f084614ec2c584df130e260c23f8be10b1202c40b2913b2282440c3d487af0a0a0474090806d028e20ec2d2949b093a311422c94a7295a11c405c800682b710c42c583b1000a1e1429d859702da040c03a853906860e3c20284d7130a11fc05881770f5a1fc43d092b5267a2ecc08d94bb07761d240ad82c103064cd2218c00514090ec603a8765076200141c7810300ea0d344bc847e8763001403a8765140902be64f8bb2800b01d41a183c92c7a276c29d858b0b4a52c489385971166034409a849d09ae27cc4f780b1071e02bc6d783d11b4a0ae436f84311b7251fc00291a2815f162426f839b07620aa40578b6093e727bc4f889f9082a58e44e449ef88fe01d24edc07506860f24068853b1a62162cb1e912700ea22cc23f80b10b12276c15c8da507a236bc0c98d7301b2335447bd21511ed276e03a808b19aa1a744f787a90fee275c5ce89f10e2a0e7487a49d780e201cc4de48b38a76162c99480b51b9222ca4e7c4a32bf5248e3588922923b00ec48e49c7808e02d22c0c5812bf126ee30295c4936b07bcae4497fa0d601d24bbc7471da1259e1e489ba87d3437c1f4493f8bae37e2496c71b1a390ece35d83b2920f07f4ab448f589464a7a45cc02d1be10ffe23683fe8dff1c5c37f488d8b0e241a444c02f11e920fea5e8074903b044452f481b808e46f23dec76700e904ee391813a8c8f55fc32347b18e1a576a3c6c09f16811dfe0fe962a8d1314b4afb4577850a56a21d9c29920b5070e03481c286fb337459f80d919a50abe2c5853b04f209c404c94c4855758ec55340efa076531203ac07502760abc077897513fa151c69882ab071603445ec42ab81de01d409d82af055630c45d589fd0b3a4b5456d40ef855e03bca58837d22a61ef48f282ab02760f242bb83b303462e5c40d43b382760abc1d980ee8aef2e345d08b9b103a05942c481a3139e2e5c2bb40ef8f7a0abc8f2813b0efe068c71880ef05661e3461c40ef81de0abc8f2877f034604ec3de88931c620aac554911b093a162c29d87b10a5e2b42077c7bd055e446c24e91e5055604ec5c68bb3071605941598ba1016246243d7879920aa03bc41f81a30d1120fe2c589cf00e22e6c59d949b01862e9240dc81b02ca04ec15587bd1fb60abc88d849d0b1614ec41f83b123120aa43d68b5f138e1e84b27483f985a305c4f9883f16d1206e09d82ab0f7a3f6c157911b093a162c29d89db179e2d2c19c82a907611ef615791e50f7a068c40d43b3a9620df41d9481d97422ab4b208ba490370aac09d8bb515ce30f41c792d48f7b0abc068877f855e162c1e482ab02762e5c88d849d0a762ed461e877f22ae0e3c1d8c0b10b120ec41ed47b18b1202c41d895008d130aac09d8ba116762ecc556868912a51e36155813b17664b54571477f87462e1a377c0711aa5140628085928aef040c2bb4401a2fa587a1d8c817103a34ec3d8922102ed0c0608593a285570abc2ce813b00ea1634155897513fa2de48a985470b4a34c460f849d098a2b6c6188c3f16e20aa4aa742ab87920abc180963d02760e3c61e813b055e2e1c1808a070a7604ec1a081030802316415586ef076202dc8c646ef8b1204ec49f83db17c6206c89f87992d091006157858d0276454c2d28c29093a0aa42004651816222e21bec2af02760df22a9c34102791006038916a8603100409d8b8706020e9c5734301827610045c3830122ae154c09d8af915cd154e09d82af2c1a1dfa200d163055d0c06157858d027652c4894830106fb0e1c718874711690c0609d83b2855f04ec62b813b00ea0f2487887bd02762f8c20086ef0a821ef409d858f055e44249a78bb507920efc3c642af871610042c1813b00ea) (q (ReplayFast.packedGroup 6 0x1c9e5b688d12b4e0f4c3934b6196da2e9c5b04c1fa12610fc88d4ba7834e0db40358ba70dd91df666b8d571ab235441ff865f08da17843be4ba7974e10fc46895a70e4e037c6ce8dad03ea0f645884ba78be2425c32b860d15ab1c9c06f8d9d1b5a07d464c472799ae355c68b8d3f1aa207cc1ec846d160d069e0358b6d06da0864393864b0c9e425c5d383e507d6069c60f84752b9623420d3c1a714e62b54624ccd71aae11b46a84c1f89a60f4c067ccd701c6033a5d3cb6d174e0f4c07280df08ea13346e04ba799ae355c69f8d5107b211b45fa472786da08640358b6d0e4e2e9c4688b6107ca572c23a8a3f07a635641438d168e4f0db410c85f100d606ec376864d0c6a425c39383e507d616cc60f84c50b1a03149934c1f96da132c2cc847511a212140c9836b233a3f0c1e98d591a2e35441438a3a87a7037c6e38dc507a63672468cb8319ae0354671472780d60db43269097183e0f6431a85f10c3606ec52d8a5911a22994393919d0eba163c40e83f72ba2037c6df4c1f9b5a037c69f4b8381b2037c6ba467f81be3562035cc1f0dd601ac1b68b6d04a64e5433f45ab8b562e0a623cd67221a1cec2868618983f01ac1b68253044a2db49ca8f8117b2112c3768a3e80bb021c045854d00b92e6e6108a2a946b151439d467f97b228fa035c36d008a2db41298c1f016a02545ec8a3f0dd630fc50d864d146a19fc61482b501b201ac3f38e251bda1f445cd4c45841e07d47a84c3f987e345c620c1f31a7d30fe0fa8c2f84163d12616c0e51d91248e21489229853348c6ac8d1704f60ad43f387e30fa2309e3f48eec8cff2db41ec8d3f1fe23fbc7a28f670cbe0a1c302959d15de1e0433d867f0bc2128c7f491bd1fd5307e1b68045183e02d40098c2103d24f2a612c0d919f930866108d5504163fb2610c20f041a34fa60fc36d008a094c05a809517b2286c5ec8b6d06da08643758a3e9837348c6ab836f19c52f6e69f80d91c1d2f66842828104fe38925ebcd5501b238825eac1271ddd0db613c8ba306d92eb67d482071f290db65d68efd06da34b41028f94979307cc78c4bad974a2eb25e3cbc71a1a083c7954bc7840608046aa4bad86da2eb4686820b1e312eb61b6820103fe34fa5d5c2a7147d2deeb44820103d6345a1b6c27906da2dec5d18d2c9753064ca634ba787d6377c5314ba584f22e8e01d81588f4f1e9c7a5490d921a3b325cec4b716f92e6e14393a4971b1e345b04b7b86da09c413c809916f64c4c6ac4b7b96da0db41388279013202d4013803b008e34346ab89350cbe1f162f187c4851b0a1c1468dec8f23180439583d90f2234bc15a4b7990362c5c6a88ce303660a343e187e5056a0f6469f43ab87b20eaa5afc3f1222510362f1939d0d450f46211840c86db0db41e88efd1f563eb4497811487a32db41b686eb00d208cc515436d84f20db41e88efd16be3eaa5bbc4651f492d7e7d68fa70d6a04525a8c0e501b2387a1e8c27906da0f44072901487a32db413c836d07a204545a5c0e520250f460728f2886db0f441b6496d8c0a25b49dd43d38cbe2bba1e8c055103609c41418efd1f5a00b449a87c106f24e9c9d28e03053a3e8c4c08ea285070f4436683d105060f4c06c8e2487a72d143e787c30d462d2a1e8d01d1e5a2d1401690bf12690a0e1418f271e5e178432f8b45224a1f3a141c271005a24d43e087c306f21f945a28283200a2604767428387a20a0c15a436d87a62dc41388b51103602641b68f95016a19ce02182f31cbd0db65b680d91c1e0db463482db1c110f4e339827101322d7c77e8f2d1e5e3ba435b806107a63c6406383d922ca2d5c1458f2513023a125afc673103609c401689350f861f945bb8f3d1ea63d5435b8b5e96ef09c404c806107a6031c8b28b751f563eb4359811496eb2d845b6c6cd0d8240725b0ca3f0552298a339c6af0ce62d845b68b719e7a03646f6436d9c3a380c7128e1b03660db43d34b6d8c1a078c004815896c309c4ad38f3d1dd23d4c7aa86a30f861f945afc7a71e963a444c0c099130119ce03482290c82193431a881b0ce62cf659e8b519dfa2d2e06c8de4967b2cf40d987cb0f0217a4357806904e22d1c5a5865d0cf603647d54b4b813206fc76f95b101a2158c26580b509360024008804324a64b242e9913f059a4b5c0d492fc968f389408a8e22967b3e9406c8e1c8ce71904325863504e20264660806107a64c940638485098a2cf42e48673167f16cc3ac8fc30e252cf60df8edf07761c741f285d32836237a59dc6df2bdd2ca61478b258616074a454cd67115122be30388ae964701640434adb88962b6a58bc05b043e2bda582c6130ce2122c3564aff887e425a56dc6db15b52bf6370966e95f31b9cb374af780764f12442c4651109254625b895095e309ec301862910ba5672577cb4529d626ea576c1f115bb220c3e081b295b7181c11291a695b3263c0388a2295ab29a4038899e959f0c2c8e744818902148a564c52d2cfd1a9e24586a68943128460282b116152a4e0378a9287472b241d18a31073a28ba564ca5114660ea45234abd94ce2ace521839f14ad0e8e1cf83a31489048609481209553563c8d949af93be01cc4d74a9f953e02fc5a84a9f957a030c54e4a9380e22c5a51cc0bf018228e252fc1070a5a4bd2349ca8914861a4c53c49ff94ee) (ReplayFast.packedGroup 6 0x44321ffc6030c4d00de4148fab00d600dc1ff8a4315121b143658fa91f4e181c68e95ef10fe1de21ffc06b105200dc1388fab15120ffc43f47798432594a20dc1ef1a590ffe30382ab8d8a3ea205dc38b1b4d00de05d8037105201ac51681b904ea19c415586ad2056181c79e8fa903f63e52155c037017606e413a88291b4e3eac3bc8fa708d229da0dcd48f0eb102ee1388279013220a477e803700d628b405a8009007634b410481ef1f524f2479e4037817638fc35788291f5601ac52180371b4e09d433881b90de21de435685ff1f52175c0f484cb084618a4439882307fe3e949cc843d1a5a106c155477980d619c43ac85fb1c7e20a470e86a10986395484b858f1f4a27fc08841b980d620a436d82251f4e0384696403790523874035804504a600dc05a8f5b002602547019653052a28e4061861303ce3e8c1dc8a10806f011434c87590bf61abc7d586a10d3e46742e99135006e1be47c540f3808a086405a80952ca502ee0358e3f1baa09c201bc1b921263e942f083ed008a094c05a8f5b011e02547ac905d1c06397c43e80bb006e03cc3bc49058d5e3eac13c8efd27d6178c7d281b30f961e0442e86830cf611942d88fa70db63ea43148423099523867ae8dfb1e7a07f469648c581b6380a414ce1d00d61d644828d07105216343ae866d118a1c2c2a28c8111c2410a640c829118a4af42c6875d00d619b48a984c5190123164828d07151220a448286f122a62314035858d0eba1314154936301161d1c3368dd30d5a184c1f283eb1842572c50d8d9311a1231641489050de216343ae84c522a61d0c3a3806b0cda1d646e986ad0c26231413a8d93148523162fd86ab1a4e071c009871328d60214a8891e4905324146838a891b5e205c4148daf00d623144828db98de2334e6fc86a119a536be414806b120a23ac52186f11b5e1a843788cd399a6132a6d7ce1d218237e434f827104ea132c022929b1b713136a2491451d2520a65218829054e28b2414ce3f120a1d6403588290bf636bc9554829948638fc718890500d6313413a88290c261a84627959304613b464d0807114d920a613a8271008a1a6448286f10eb23874035919d016a1d7404a93c30ac2163c9c293191052207438986ad0dea130c2438ed117b63ac4b0b4bdb97ae1cac5ed4ed1948229d4a268a6a989b38fc3ac806b1baa31342e1860f0c224ddc7684ed5876e06aa768c6710eb21d7481685710ad6091c69381c700261c4c1f283eb1d6206ac04281911ff53ac60a8814b0a45313603582530ce224143788e1d0d5a130c245909711a2327c6218e550b1e28ec6268e0f1c4638846ba872b08da29d272ac75d205a467400f82469c7f299c718ca850ece2a2a70ec1bb037e09c2708c6071b9e55bc13a80111bf137c67668ec708ca3b22693cfc104a62342482c06b120a4eb495f86070eb216cc77386a510fe19bc336827104ea3f0c3ae80450b1a512410c8d270e2524164828df09bf306fc33890c0918b231415389209be328b41538a42920b24140358df100d61b6c1388275044a01149a28ba89be31b6c6ea822504a6033a6eac2791ba6026405a800900764aac1da92c8920b01ac36d82a90c964afc3ac89050b1a446c3ae87430e2524164828a669207240c05a4dd384e219c484d4d279a4e364c51f48bd8c0e21fa154c8bd055252fa6dcc0b522be364a6d9d165232606aa6d7c2710ce2426c1da8b9a9b27011412980b5012a313a067cc25019d240e01d8228917b28cc1538a208283050445e952d12052d065a082308407080c0f581f71e55080e77482031ea135de8538b5a9ae7183c39d413b82760a9cac6413b82762c32697cf4f08ca3d32693c6cd0dae341c95d90129a4b1b3436b90129a3b17c43334d078d9a1b4c80b4cdd8ce24f74ab092c1048d334e2a49078883719c46f9912d0d5a04cc03e859b0c1e106c8494cc19ffa400c2368dbc993f36fc06a8e1c9933166cb0e4c8f8c1e1ab2640c6ad0996151483c4c698e563492628c6131885313e13f8df504f637b2626c0d5050a367213fc27f1f9130fe671827f1a45309607280df1b812ea65a88d5301ba338a5cdc22b0c2655d25c6cc251bad27e64fc823286db00fc9f7406b86da01ac7d58fad0d662a225b0c46d08d23e9457f8fa686db01ac1b686ed0dd62bfc7d28fab16c22e343758dcf06d92e361b686eb00d63eac7d681e90c9a089410c90971a5a3cf47d2828d16c3369c2368a76851b011412980b51eb6023c1ba41838c0a060a0d3c14303262f62035cb6d034e1bac0358bab145501ae03581a716c21bac13a8b6d171a2db40d386eb06da2d8410b828d147d2d860d386eb16da2e6c0d3806b04ea2d8411883e507d623445d3c09f17512dd60ed83c696c3069c3758b7495ab027ca6341a786da0d540d349bb97ea30045f68f23180904860d181208e4f39ec6c1846d1ced0a361468f55050a38920d3c1a706da4294393477d813e017a1e9c3d319ae355c6ac8d511a2e197c2f089bb29ce3202393c727034e01ac1f283eb11a2569c5b688d12b9611d41e98c3f19ae355c6ac8d511a2e11b41438aea8e4f069c1b6806b16c21c9c0628ad50c92108c2f881bb174e2db43be80df1b5a0f641058b0c95ab0db40d3806b212e2344ad38ad48e4f2d840d3836d00d611d42f881bb0e4e0fbc5d3c7b12125))) (q (ReplayFast.packedGroup 6 0x446404e8f6d03fa0e3a88ccecb03fa33f2874ca8108aa416600b82770eb22a0482c908d807e512282cc06b0dba1b7c6b2851303fa3c22540c7591aee290c386800516a62d542c88b4e802f093400b4667961a00145154619980a00145404017a11a4e5488e911f0eb2423488e825f0c32199c386811122420a548938a6f0eb21c2c478905921d2446400b8af6a24f28fc5be859116cd4486835911ca0b34f8c8434667a0d60a542d5905912b6199c537508d8c32097c88e912101521d643808f192af61c34088912702ee4234af7905482ef28ac59581090b0e149c0bb907109cd449e88e87590c32097c78c957b0e164484398908d2bde1aa43b984912b3144965158b2b0b222c7a890cf19223f2c541f0829515e9447630c82bea23300ec05a87590e16026c73586372182467433b5115945a00145884619849a097c15d8619222a1b743ac870d14de2c2288ac6190dba29bc7b14619857618623bfcb55000a28f230cd11522321b9c35787590e1a4fac3bf803b14fa02d430c809b0e8a19da88cd1150dd219243ac870d1f023c64584ca2d000a2c245858591160d44567a48d76a2270194329511189a6111c2b78496a0b34164882510b915a442639d8549011523865378f1915f23b6c47090a6a20b440c88251079d9a1acc7675105a02e1acc80c5059a0a651d482c51038d721b1480e50eb807650fa874d0a70d963cb47a990d783da3fba85ccb9d16cd429ea468feaa11b0adc839d07315e9421e30386a90d4a256c33791f90ee5421626986372b2141ce8358a68a07b40f46a9506b87c22c52833cf4f1eea0a4c80a505b994a485c1174955897a255278ccf192caa3d1278cd05b03de551c78c505b9a1a07b469f5059a0b21acc7968f5303de355a82ccf551e5e07bc6ac5055a0aa404c3629010a0ab1b2c3689016a0a7414c80a86b32025414e35f86cb203937ce0308df29edb348c1478d4e94df29bc7b68fed03da3caa81ecf2903de3d3a589cb1300e226ca800cd5319ae035c6714ffda03a3d4c14e90029ef71cacb164dd58bc2375270dc87910fa1fa48418c811c363bd47bb82090365386e70d88b91e5e08f46f24e1ba03208f47104c8199023562491c06126491dfe62889230efe403480781151aa11dfe62881b30bd21f2c3c087771baa405c214877e9bab28ec82e8f7a91c3238480688e11ba90a5614a8e1a9ff742e47a24ff5905a1b7448f4fe9a02e11a46e14fdb81ae370a7a5c5d70bba3cb2784cce30522348a14ac2951bda0a3c6fa429585360a5479c4e519cc63c2416e8e509cc70b6c1798e629c37386c7a582911ee13f3e8728fb701153f2677a8ee9052237927b6cf6d14dd3e7695f8fce9f1b3ddc14b90008eef355c6ac87771aa9248e7968f2f1e5634344918f26923f247c7958d0d04223c6248fcf8d040a081c6aa46198eb21c2c217806b123e18624f5c8bb12ce0d144f54f8d9fda082469f4f85a0323ddc14c8e209efb15ac2b887d7279e4f4402d8087025a1124a5d46198c3243027b6c1fb03e23c627b1d08d162124164828d9c9ec3371c6ce82931b413d26035845594d2027422a4a3991c2404c51c8dc49bab119c6e24db99b72375277fcd8f19be3a1272aceed1caa07c4797829d1e493bb680c829d2001395672a829d1e5e337c6e34e559e4a337c6de4def8c0233fa6eac905123a36bc66fc6030bba189c990939a98a3314466f4db9923a07c46d7d019053e38826c9c49b0995314662881f103fa34323bfd01d202e3cb47bc8d571ea617743bf4d279d4e3ad267fc5dd04124fb445c4c819a4608f46714c7d9a46356414c8ce298a33cac6aa81ef1ea12dde26b8dee88ab11547484a6996ee29a47aa828f1ef52dde7b8900505263d2a53ecc7d0986564a537cf511dd2081c7a24a69853a0a5c79c4a3b8cbe19ec3bb85e31e5513ce27984ca8c33443430c8419083a132a51cc46720192476797829f1bc924166e3829f1ae92386a54846908ca36fa414cd690c1a4f4471180db1aad144e7a78d1701b637b2035c06b1eaa3ce414c8dec80d701ac67f82931c4901ae7bd829f1be900de414806b006e16343ae8759120a17ec70e85131f561d0c4708fa9123a526c354491d8d8a29cc53490971f4a0fdc214846d14fa34b46d391e50a762474ad748e1a7fa007c46b88e116c2369a482c06b006e16343ae87471ba5238600880b48a2700dc2c6875d0e8e1d644148fab1c3a01ac8a989051f521bc426280c51ba617ec84b919d1f4a17fc3098f3d0a26238451b45139f56369c13a846d1f82144a51bc04504a602d47ad80950cc21f34701490580d620a401b858d0eba1d0c7d58e1d0db64afc9fe8fa707de2ddc46b451394de28dc0618e02871714ec28940f3840a07b469693d11e7900de1c588291f5600dc7d486c5151100de1c5806b006e181c43f82711c220e2c035860710fe09c413a8829006e193c3ac870d24c23e940798a3a91c33e540fd82111e7a3144696438b806e20a403588eb0eb2208c7d486f1120a28e45168817291e51244708da7007e0e2a51cc06b105200dc47589051f56208c7d487590e1a1abc3918a111b7209d2508c1e90bae094c7ad905d10fa21d431686270846180c9308f3d1f4a085c2148d2c920b208c7d487590e1a09c46fc86130d423cf49b889049047181c3258df9102d1de6a0384c3018a) (q (ReplayFast.packedGroup 6 0x9c146846509e60aac5958915122200dc3ac870d0ce61c045938719021232944dc8113112239646778e791cf605dc920816302c201544838029255113ce2d482ab9a0e0aac7d54465851a009c00b84f308c920367518e0319563e8a279c6f1102e13cc227801119a513ce3ac870d0de209e404c80b527d600446fc86a10c2213ca232c0270cee005c7b184651a2e3cf406c8e911bda4d04ae583e488cb203400b8677004e11947b18b2f00aa03641f583e516da27ec4138e2296db209c46849fb8d5e094c4138bd717b6313c4fd4b2f88ca3d8c6ab8d550bae1abc1f583e51a7e1cac6b78ce3104f4d04ae5480d802e19dc1468f63004e1194357880d01b2209a485d0bb10d1209e37886af07ca374c1db912d1c423794707860310471cac67f480d9aae09c413c8099006e00141f583e5165e02d2232cfa91f2a1cac599428d804e19dc00b86eb220a119433b85a8804f19dc00b80271ea63cf4366828d101a16a2146c017004e345c79e828d0db603947a7428d804e3d5400b8f531e7a1b3468b8677006e0014146865f01b2037c6f68d9d268e3d3412985e125c23ce2146cf53022a3ba2013c677002e0a34013880d88ca181c339ce1d0eb21c1c38588170ce21c9c6fc446586ce00dc141c7590e021c34595858326f105de3ac870d0e0205dc5934027802e19dc14680271c2209c433882830db638741f583e51ba60edc0d588bf1f6d0a0e01b80051216208a013c027051a19dc00b8283002e1bb432486af0eb2523c85284cb08ea0f4a141c673006e1d6438694d70222042472f4027802e19dc40686ed04f2206c1389343004e0a0c2328d56901b34b477e8271104e09e2339d0e90eb10a3633b8017051a16a41b3860726c10d9e5b68c2f1f550a36146867306ce1b6c40680ce86cf0d9c14686af0cee005c376880d1ec60f941f58b830326572c9378475237a0f4a406cdcf0ce50d9e14686730d5e19dc00b8037000a34fc1b386db019e1abc01b8005008a094c13dcd2304f60ad43f187e9268a306a1b3cd59050e1814620827506ce0c1c18583091a9e34e41b8880c9883094c614428d802e34b43398677051a1b6c7d38c410db63e9c6968045268a2312146cfad051a369c7d58b611641060e32f829d0305209e0168fab01321abc05a8047126a04547d287c91f5a209c36d88891f4d19ce00b86770ce640f46ab827904e2026407280b520261b6c141503d802e19dc3398f63207a0f92597c0271a1a178c81b87c30fca0ad41428b2f19c540f600b86771ec609c413c9343004e011c23282830db619c476f83b724de2d42141c279008e0a0a232c6af1a1a35442f190370f961e04341867b08ca197c6a986db1ab119ce13882791f2a3bf433993429ae71cbc3988d7295d72bac77e4d73a35e0172673cce703ee07d46aa4c2f8d663eb25e4cf3d185e345a33bcbc90cee35cc68b80171e7a3d1410683551ea135ce00b8677185e3cf233bcbc9002e19dc60c4d1da9ae1d62660cd2d1f4e31060708da6983330640fa8c40983334b40fc8f949793005c5e48f3d1dd207fc7a24bc9802e2bac5e48efc95d707b40f58f9488372dec20d8efc8e4f500c48b4677807e113ea248758859f07e47f7429587c23c1200bc2cf18321d642fd955f089e452460c84cf059e1d6485282490bf606ec2d980170e4e55ec58a87072b2242141f081cd0e5e5494008874508b6001c33b813112363a9414a8cc115d51c9e81e844f2292306426782cf0eb2429412494d70bf6005c68e87070e1a421408895250e8a116c33b891b1ae60a545218b6b02121c9a6b9c3e11d22576475c4d1d9ae634741f0908714d2246c14a5087948602c45b54d1da20e347488c503d859e1d6460c85fb2abe1d6460c9149002e40f4abd870d224a044281ecd731d6b30ec0588a889ae736746d681f919ad0b3e81e844f2292134c00b8eb5089611248828a6f059e35ccabd4eb5a07a3064227914909a61d6400b906b1e3255ec383870b2b1e3ad4882873b0e320b3a75ac277037e18dc3979403048604c47528eb4a07b306422791490eb2134c3809087089629bc81e50878e023c6481ed57b163e28ac38680b102ee0442470cf530d963d3a3deccfd0ee7363c0708ec8889f452460c80170eb2455c47085fb04921ef435490a5147230ec82a8d1d210e1dcc39884912abe113a3ded05314d22d9c51f90b90f79238600b875922922384167860f0c0e4154537915f163e1c3439d8a390a9249ea470c01722ae4524829915f18321d64386811120a6452400b91250eb21c2c386870720ca414c13b81bf0e0216cc53790a711c240f4619852712a24d9c31b80071799457eabd8a6f1e321964222915d947230ea8abd06b183145367428e9103da3ae28a4c2bb1831446688c8c4aa28b290c0028b5aa2833b243658ecca0b3415451c905914e5306660c82bea0b300145fa503da0a640f45394c19a0b2092460c911ca07b28e481e9383255d306660c86dd14dd306600b9141229200148a286e90c9223848538c1909762fca8a4c8e114ed450600b9141228b1b9c53751419c7e00143748bf914723b6c81ed03d229244d40f78f2d08d2366289acd5708d2335a82cd059223b1d647b190e98e1a2c2282cc01704ee1d6484680171502416487486dd0dbe4472899c6a12181447688e91219b3a345c0708f4ea23b) (ReplayFast.packedGroup 6 0x2dfc6fc85ff0522405c6e28e231e5a3d2c02b931d27350a463628e211b863cac02b931d2b8d00d6000880106a2005c0f48619006a092414890171b8a3cb466f87670d462a22148c00110020a441248673006a0d4400b81e90c521a0c1c7809d0362020403f87732b12134482d4773ab0a3952341c01706a20004124822e8c53092433981e91b863cac76585e32b8e02743e58eed0f022cec8088fe90d050a4601a880100020d4400b8673049201f40f48291071e06c43148a89090e00149b586a381622fd2314cca509a31c6443f448795120014605438f9dfe1cac75c42919b721cac4a0407d998633147108dc31b5e3f6c76580d3202206c40d78d55010204a40a884d1090e148c307887e806b0934000c351006a0e3c00b82b7100200d400b800104ee08843398455122a01f404e891b02c20a3c6d080e11ee905867ff80e11b7901f648d8772806b005c15b8017000209dc110835100fa119413b82210d8a00d471080d31b8501f600b800104ee08842328801002e000413b822106a207a401a86731aca3fec30185d70e56189c439887700fa41746fa407d81a60a446d04001802e0adc000880106a201f41c787891ef103ae147809d200501f600b8351100200040b08095016e02a415186c50ce61864314849d268e03ac3cc88651f0e115424584d1019601f42a4853d12e918a6362867304be07a49ca8629165e02745c18ef51eea1a8c99089068fa7189c43988770d0518a648a867282c305841c7d055123644120b0c6730f8e0e3a000c80106a2005c0008e23056e097c0f48f79202e180c68f87d310ba0a447a5867320aa134c211862b0e462dfa000c017056e097c00040359aaa1b140b0400190020d4400b81e9000200d436286030bae19cc7e486a3005a1f243e5878b0f0221744078629102e2e7201acf771c422d5c795400181520a8c0f488910d8a180c2eb88e10ce63f247fd872b0c4e21c443983790f8640dc0008035239e0cbc1998a63180a27a4040950f22c1238669195e319c522466aa8d651e5600ec7f682f305ea0b6c5bf8e7920363f5407c870d022d200615c80168fd7034c6ab47c7813a3b2a33bc6771a9d144e5b6900089e70a7c76e44659c460f3e6ab80d31b8905866aa8d2319c6058469f435186a2005c11384f3079e0ae4232824d0a262414890451388ca13cc00b8351079e0ae41268f530a262d1a232c01706a213cc1e782231dd2089c68b8f5303d209dc79c866108ca246c470840d268e34ba232c01706a23d4c15c84650a271acc7aa44f3856e005a1e7c01706a2089c68b82231dd200b47a981e90fd60ae43e4878b1a2e37b4029851312223a421a8c017044613cc13b82b9117a005c1a882271aae3fbc2798dc5056e1f1c766809d1ffa400c52183cf01622d3a3e3c0d31c4513ce00b822706a2355c02a82231e5a00b47f781e905720adc1268f7909e6388c3e388012026206c48d8935203a1f04302829329d92006766809d20060f3c14784bf16a91f1e1a880170446089c6ab8f2d005a0ae415b824d1ef213cc71187898ce60a3c365d003013a3b32279cf2d03d2220c1488f210f822dfc38689350c9e49821a8c017044e088c15c82b709e61acc365827713f601543c48891120a3cbc4828ff1056e07a435187c710023b3c04e81b1200a04e4ac483cf06161c8c1a849058c0e1a9a448c223057209dc45e90528f132db448e81b10f1237940698d988f1304e400b81e9005a1a8c3e4878b11211b2e27986b30d96005c15b82b9044e088c0f4824d0f12241402a8b2912363cbc7f886a31d9e1f0404e837914d22c948024b2980aa1b2c11181e91eea3fac79486a30f820de48a0809d16523ffa482cd53123635623c4c6cb002e07a44828055173a206c60d8c2f1e4e379477a802f11061e244884c2f80aa00b435187c90f16244260dc1e91d2e375c5ab8e84973b3dd470f8f2916af220c3e086a2920b34346718d231aa6220c40d87c103663542279c017056e0ae4113822309e624145a3c1e90446089c15b8b4716ae4aecac447c583d23b3c6c78e850cbe1f14ae34b57856e089c3b981b1035e063cac4864f0d021d641b2915c968f343466b85e32b8e1f2c3c08b471aa619ec32f8b3b1ab12d1e66b95c70f961e042f191350d05241613b8673002e07a45ab88bd120924766c780d31bad241648e890501a62d1a5b6cb6d1b82034c70f4b6d81c2036c6ba4b578ce6338c14f89fb917a3562279c017056e0ae4126846509e627ec48d80b7049a0ae415b867304460a8c0f48b57013a06bc5b68b831dea3dc42f186a3079e0c2c3e58c05136a1e042d684b71ee92e0e14786611e4a10349a3942a96db5294147819896af07a4597ce851d2e198420693471be127ee3398227122b3db433bc09d19f913ce00b82b9056e09343398227044607a47e484f31e12015401686a30f921e2c33b8911836204e4448c077102f108c26944f38bc60adc3398227044607a4279802d0d461f243e5878b0f02203c70f82911ee9203e02a82b70ce607a433b81b1027201dc06d880f0cc237d233bd17f1bad19ce51f800516ad13ce6868d5319c6348c2f182910cc2220c5ce90c288cb3d245c2428d850a42ec5b741779a4a33e47d54027989e594a00bc017004e1d648468ba482c73eac79e8fa91f2a380c7ad81618bae3dea013c0170cee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5da0ecc7e70fca21d443b862d0c4e108c05d85ac83af000c00b8001033a08c479e8d9d04f2089406f8d16833b033c0018f5300023cf43668037000a005c0f48183033a06d6129802f01cd06762688183833a02aa073cf3d1e7237b401392df06dd033e00080031e7a005c06780e704ea09e46ce9589044a1bc43758dfb02ef03546f640e7ab1202a4067806900063d4c0008f3d0d9a00dc002801703d2058c7a886f10bae127426882531e8a3ce43958661180e3a440d8808117de35e4435879b01ce09fc2f241638002005c06782251749033e0018d1700023cf405580df1b3902ee23690971e9902ae00b80031a2e00041148045268a000c0008b7080534e143ae40038002000c13a80ab02c6000400b802907ca0fac001827904ea38740f480bb007e08943c68db30e6a033c2fd880d02ee2ecc06a8e0f061238241b8934e82ef0fac6d9878d07ca00dc37886eb0ce21de40bb81ab078e49741b8910d12420a140588e0f1c120c24493417783420edc6388084805300040018275005202ae3578367117a0aaa014c001000609d40b180290f1a02ea014c0ab00520004001801703d205da067c1e91f563e547d48e03019e1cac2eb805709e63eb20bbc03702ee203406a80b11c42383c3958c3882ef3e547d48da70e562cb2067c27503d23eac7ca8fa91c06180c39585d700ae189c4388379239e0c1c1848f8b2a960dc400d90da817700a434140ab8002000c13a80290dd61bc400b80ab1bf608c2055c02900021bc40018279006e005c0f48231273202ac40680b101aa38847118e0f0c061cac2eb87d2815707a47d58f951f52369c7d286030e56175c23687d280530004001827902c6005c11283eb07ca00a413c808f2b9611d402880cf15fe4c541e940519d6a369a014c001000609d405d809f02c609e400b83eb07ca064c06380512b9611d44a2864d044a00dc84b8029019e1b6c1e940298c9a09e484b8225036a07a47d58d2d1b4e3e945b0802907da03842f08fa70db63eb4302865f015619f443c83790ee216dc0ec86f3058e0c1c1698f8a8177005c000800304f20894047c8d1017500be04a8b40800700bc0008037000a005c0f486290556000c0008017005e18a4115402f8002005c118818302c6000401b8005002e07a4148804507d60f941298177103602d4269808f012a108c0138143035604e40eb802f0d9a355c06c8e22805f00bc69641d784f6015401782b50fce1f8c3e887e903ae16c406c823b1be900be02a8f5b1f4a380c0178883261d05de0008177052201140c18253016a02540138ba921723e9a0c1c001002e060c01b8005033a08ac0f486af000506760008629002d060e3578001006e001400b81e9030608b412980450ee5060e00b864d2c62058c0008e1d03d216cc9e18229008a094c05a869907d60f9404a809b1f3a009c7e181431eb206ac92981830db6364a0c1cba90f11058e0008037002e058c0c182792b12067411282ab0eb2186400284c997ea1c342c88c00833b058c0c19589000209d470e8017033a0d9c15586710c0e19142bc419d82c6060cac48001002e08c401b800517ea09e413a8e1d0c72193c84b8a391892132423a8037000a252c3ac870d1bf24304600865d033a3e94577900e853f02c43d941838002387400b8183053e1a8c1b382ab044a18e432282710ce2500c2e78df88d47005c0008037053e00140f486290456000e1299395000518a61128ba28af3500c2e790c0853f060c0b18001002e0a7c15592bb02ed0a7e0c18163000200dc002801703d22fd4114804504a602d413d80950d46193c90c84d316a250b20c1d58902c700040b18017030615e413c81e90c5248942fd86eb04ea1bc46fd86710d5e00dc0028e1d2732203c406829f221a02c44a3429fa1ca497414f480f806e00147d58da71f4a11b44a3910d1d4649740d846298dd609d43788dfb0d5e18a2406cdc31b8a35d49b585d71add18a613c8037000a4e643148c9f101a03540588e211c1e1cac5fb480d9b8635d49b58f368c533eac7ca8fa91b4e31a47d245798002060c314429f836209d437586710de200dc0028e1d099615e489941838002058c00b864d04f2089440786db0d5e07a484b84cb08ea0f4c7d58d2d1f5a015432f896d03060a7c406480f84f220060678cc08f133eac6968e031eb63e9c7d28883104222221c7cfab1dfa34b47d38fa5084e22120b1c6af000200dc002801703d20e3c26882530f12000c9a095928007009c0b182b50fce1f8c3e887e91002220c7118e2127c2180c00181d690033ddc5b78df48f1301143578037000a1dce9a286a3808a09ec01386a312162f5a351cfab146e180c7d44683800218a6118801689a300041158016871f0e3c0229345002e0004129864b0c8218d40138045015200dc0028e1d0d3246743ae858f16b21ecc5a9427b84f634b21c7c001174a0a421a8c8c51f4d0a4600b8001045101f65c68ea28003005c15b8000806b1a042908ca4800300d41a88001189620047a880170eb23d14748872b0362121c652870d209249ec2699058806b0d4400080171d2206c412f8f451dd208bc0a682f31cb1000600b82b7000220041a88017006a41548828b3b0492093482a81e9052201f480b8dc51e5a180c7a5939b0f9621747f7872b102e18aa03ec24d0d8a01f2148d1051242) (ReplayFast.packedGroup 6 0x66e09a819b02a60c842a741998936494c0d8807c82ef01dc3758163802e0002067c0770dd609c405dc04500020864b0a93ca80ef000403b80cf2a6e02ec15b8001017608748828077049209340b187c51d99058e0678001017608743ac81b12b121c340da81159f4249aa067c2b90177000403b80bb2a6e033a033c60d2796019c88940cf8176033c6638cc90002075c30693cb27d2019c032827c8177033c0008077017609344168f5d08c902ee15d80cf203a1abc000807704923cb46638cc9049a02ec80b86e90c0205dc6ab811500b64f442e686170c2a058c09a81992346002c224824701163ac486f4163835e3b32067c00100ee033ca9b80cf02c6075e8828077057e075c12682491d6a370c6cc82071b59058e000807727d24f2c009806500ce26fc6b4860d019e0afc13d816284fb4afc329427b800201dc9f493cb00ca35a41268b6d04b21c6c8888569092d0966306936082c735646328ce318ce1acc12c86531a9e16ec1da8246819f000403b82490576033c7fa86131ec6078c00c8df8819f033c0348077049a0aec05d8001049206f448f8f6323ee2c22067c077049a0aec05d8001037a04540678ad50baa37cc2dc85c10b861714abe90df0362464c3ac83b10e25033e03b824d01761abc000824902c64f440674163857601dc12680bb022a1ba400082490b82185c30a81dd02c60664005803d048e44fc0d78ee28333021c0418449025a09f43ae93c30ac252ea0b1c077049a02ec3578249019f335c6868d5902c6033c3e5416380ee093405d8249123e571a08ac00100ee09249ea93cf03be319c6ac8c6519c60194a3681630542353c7ec81b10a9a247c7b140bb800235a44df86e70a2501de000807704ee085413d8199000201dc13b81150176441480b82911aae085415f827f03ad0a466638cc9042a4f3c9e88183807e016c1b69597010d0456000807704ee085413d82bb0332000403b8277022a405c6638cc9042a1ba40c18d57223a09fe1088fee8307016c1b6803f0306021a08ac21502290666000819900ee09dc10a827b8c26078c004844e8113022439d4199800201dc13b82150176441413d8199057e075c034800100ee09dc10a82bf05220844882827f1fe23d9c14b82951fcd09fe13f8dac8523441480c80771b86000413b8215057e09fc14a8f8c84ff4dec51f4199800201dc13b8215017609ec15d827f016e01a488e8a81052208447f88f67052e3c140cc81ae852340643e38f8c84ff44745408f8504220cda13dc00100ee09dc10a827f04f60afc62185b92abd09ee13f80bb220a01dc6aa8cd71a46024413d8d230eee21e43f4819d27c109ee6ac8c8118fa1f8451f878104f509fe000807704ee085413f803f188616e40e6427f857609fc0ce8a8084ff31f4540427b816224fa05dc00100ee09dc10a80aba7960024ab740778156000412f8f2d017607a410e821b05720adc80b8fef1aae22e4395802d0f921f2c3c5885d04f609fc4928e23102e014c03b813903623b3213fd01720aa404c215862c84f7405c80e91051bdd02ee00081d9015609ec12f8f2d0176405c88282bf01ce075a05dc25f0176000213dc00104f620b436f8f5d1aae404c06d8e2284f70aec357825f1e5a331c6648001203a045480b86e90c0205dc6ab87d721d6060e9e893cf025a112466c41158dce20a480940e7840e3fba055c0010156184c07382b7022902ae12f800101ce0adc05587d721d64f449e7854b025a185c30a827d0eba157c0c140ab81ce02ac15d9105123e075e15b8a2b050655ea073c0ab0002039c416827b057e0a440f4821500c2249482a861904fe075c597429184f60004073882d01560a443ac95890e1a2cd2148c0010c260a42163c92903cd0a4635286a92b1219bc87c849484ff348c6868d551aa634fc33085e30e5612dc25d867d240e18b213dc2b901ce00040ecc613022b24a40f140e78156000488280e7057e085410d8115170a06740ec8ecb1d9e3a1475c86011045076603081d7836256240dad193115a079a0cecd23033a356208ac0ab01ce000415f8759043608548828619170a31f408a849d0e02562438690d91f0e218431784e31c36375208ac1151c4a036c80a4115822a12dc70f82991ee9039e15c80ab0dd2000407380610baa29f449193d528e6185c30a825f0b3204d448f8f6316ee2c220cec2970ced039e05586e90546000412f80e70fae43ac9e893cf00763df4096844927861d740c1c56119b1039e88280011252039a08ac65f03060a6471081151bc9060e77a8f77022b082420640e781ce078c2ff8163022a4064797817799fe08243918f62822b05dc7108de5041204520bbc2991dea3ddc67f872b2949058e48f8af481cf32046ac87e1019f1e0451d40bba796002400993748157000410e801792524f2a001c78120b9000600b8001006e00140018f531e7a02ac0b18231017609d40bb8d9c817708ac79e86cd03d206d2055c0cf0e46000c7a980011e7a1b3400b81e9015609d413c8d9d01763d4407380e301aa3d3c6f680df1a2e3a446fd8cab0f4e3d52073c5d703b102ee00180ab1b3a000413c80cf1ea63cf43668037000a005c325864f01762fd2055c0031ea6000479e86cd006e001400b81e9030602ac1158253272a039a067c00300023cf4067819d04ea36740eb81778f1a)) (q (ReplayFast.packedGroup 6 0x69e056806b0052066c0d382250c9e0aae1558000834f00a41aa81a6863f3e942338fa6855709b42698800834f01ac11f9114831700143b48a848277371c35f8dc0815b0004014806b03160aac0cd958904da0f2418f81e902760a5461d80ad27323ad40d340ad86a2038c0568f7520223fac833901513b6304a1a8cdc31b824dac25b8c52863f0004014806b031609b486442c79f5a1ae47d442ab83160d5401442958d821b4c80c429199ce0a420c5c29503d2066c03580290542200415582c70d82062a163c67f1b8d062eac483c9099e11d40c580df18510aae035819b027704ec9ed42a184da000214ac19b00d608fcabc85a915e60ab409d4291988a345a11fcc191791069e6e38f611b7e370c6d685db0f21062e6e38d9d1b42335c3318aee80d700a4022c261000100a6022826f005207a4000819b034e08a411583e50316050ca428edb15fa01ac11f90b88407080c11fc6bf0dae3eb2101cfa70d8240520d3c029008a09bc11f82028317009c534813b0316069ca4282288507192c115423f812a240a0ecce1524a2311a022c1d9008901ae03584431e9e3ca47ba90151c3e40247f586050cc64e9c02b809307da00e42f487cf213a21643ba82db047e1bcc0788fd306a643520ecc2b70051017e36886bf203100a60ec826f005200040cd8af5004e29a409d809500be0a4414189ef055a245c48986870d1e3acc8869067099e2aa4269429195ea0ab42d4428399520a1c665427d8be656aa0ecc02920e60762014c1d904fa09bc03b80bb033600041f583e5005206e40d386c1290a009c57e90b901e509f653781d9033609f478c8723079245341f08a6900522be485386bf18aa1dac451885b077a11d425593af214d09f60cd8f4927b509ee9888a0683b34454022826f033601dc0ec80590407009c8a241d9817601dc57b80f30372128436b84b7187506e65758f3c83371a34000413b9e7a3d6c1498fac81e73e9c27c8f4e8177080c79e93711f5101de20d8b7b1e7901160228455228901466b391f4808b01ac8a24037a3ba2d6a014cf551e5e07b47f840178896022a003c9831d45000603b801704f209d40038037000254dc1b3802900a201dc01b80070002005c13a953706ce01141418279089e002401f93cb012d011603b8037000e000400b82752a6e0d9c0148279008a014610b808f07d62e9c1f24045800e01dc000801704ea54dc1b385ab0b520a9c0284017800203cc3098017000e01dc01b953704e2011410c82ab00520fac9d6895b1dce1a94337866d167e36cc05d40f381e601dc1b38007000204ec12983eb07ca026c0b185ab0eb21c34893811082c72f647e841518c1a1854456940713f104ee03b82710132005c09d9313046504ee03b8007002e09c4079800107ca0fac04d842f027602640f481bd043e0d5c05a8563008e125c5d4838e82771d6404c85c10b864c4c32340f380ee0d9c00380370053001460280292b11005e00081d90372005a067c5ab0b520a9c7e8409b80c2064ca39409798423ea47ca82111a59005e00b816300ee0d9c003803700020fac03e82831b664f3c032407d8b5616a41538bad1df901965e38efd1a5a08247d4402989921d6200bc00700ee0d9c01b800512962c341388099000206f400b891f1d160c3c02d803b2372052c012815109ba52248c99588802f01dc1b38007006e001458680010c1a04ec77e80f31f29001e000800700ee00a403e83e5002e085c03283eb104e023a00bc029008a02d404d801f003601f40e48097000e01dc00083eb019e45940d583e5063e0ed40328db3002e209c10b86130d5e00dc0de8759278646743808fc3022220140ab852503362f6c449889a83373eac7d48f950e562842067c029008a000400b80bb8c2658540f3407d8002005c309800700ee01f466e827480fb00040ec801680cb00a400080170c26001c03b821919ba01dc13a80bb0053000400b800700ee09e46e9861307ca0ed41634017800201dc37586ed002e05dc00385f1043218341f593cb27d201948b281ab0052195c66694d70d0100a668e8e9a802f01dc13880070002005c1f583e5174e1bac320864d03d209e4376881b0c1a1abc067401780ee1bac000801704f1001e03b807d0de200040038029160a066c13d821704a6023a13dc19b00fa01dc5d282328053000403b807d0de2001c13a8925033609c402282170c2600dc00281bd0eb21a642fd80b5233a00a4494875d03ce163c7ac827b21824a6cadd427b84e235dc98c8c1d12ba396c3568bd717b630fc2618b3083af4434652419b8002001c7ae80770c26066c9e8808e833700040ec800680fb001c36d819b0c96190403b8001043209c46e98671043e184c0de902b094e0d5c2e98563273e079c38e8077000206bc56a807c8337001c03b80011eba066c457808e8337001c36d80010c2606f40cd902b27964e7c00c856306ad066e03b8dcf04e1066602280b482fb2ea41a88d2c800f01dc3758007000201dc13c8219089e00249e541778432112c01f943e819f2cf458b8d2d1a1a2de46ac4007819e094c04c800100ee1bac3768b17015212743068037000a06f495f81770c96193425387590b664f0c1ab80b50ac2158c2be858f0996010c0cc8ad5290e12240cd81b11302469428785250df2001c5e1816502fa34ec430859f1811) (q (ReplayFast.packedGroup 6 0x9c000817d04b2023c1338001003205f4013825900ca55ea047c08f06ae55ea0bec00102fa099c000817d004e075c000825b0032058c9ed417d80320d9cac440f38a9606aa00cc0010d1a009c000801901e60afc4789145038a023c12d816281e700040dc826701e605f20dcc51301e70d4401381bd0556000200cc001071e099c00080270372006407941b9871e000413681b9056e08ca0dcc00104fa096c01381bd0c1a087432783e507d6134c0d383ab063e19940dc43ab82863dac0b1438f8a2600040138367003206f4155c68f0d0e5644ac783ef208500662f593cb00321a1c1554367856e023a1abc261123d06360de827d031a44348854065811e09b40324351804e087c10e864f09a605f218fc42f004e00042f5860d037a1a1c0dc42d7923e55ea163c03718190a5614a8f2e855706f430686550a92065214acde505323bd2014c73b0a9200a2148c0972af508fe000802703af184c0eb41eb8f1e56220ebc6650d4907360028e30838b06f4332861312b63b9c2e9418d9ace1cd203bc6d10e56121a014c029006f001454440299b6226ea013c037004e01dc0cd8001005219947b586a50c1e0634118822b0e76329401f8549242d06360008029006e01dc013819b0cca1a943079407031a134c056418d805200047b58037031a01da0dcc5d3221a1c1c8bc81aa80a326144c48050832b359c7c7418d84da08aa01bc077056e00da044c09d0f7900de0cd80010052063413086650d4a183c354848f2bde3dac127802700ee1cd439d822f0e9a1d442a488950a1252040ca81b9006e255404441b98ce618644a88088831b01dc15b80290336000433286a50c1e171c478895b1ed6009c03b826704c200043d8873b194a152411784d3166e06c47648ec71b1e3b2c4aa935681770b5c028402f85ae4942013c00100ee066cac480bb004e00a47b5802f2bde06340a0cc3b1d6a0d42013c0bb033600040a093db04aa009a0a0c295017608ac03b40bb8336562415b807681133d3c7ba828f1ffd01de0cd8001005219940e2807701763dac0a0805901121c643524141800200a40cd81c5028201dc0dc80bb1ed617dc0dd8665052251648528011271e44340888ca52bde00040c681cd16562c7c4dc8e53163102ee0dc807702820714391819b005200047b580bb03ae09bc7e086a92bde5514248818d03d6152482241eb963e2c9c58c94b507ee0b1a0ebd395262a00040c68b2b122607343ff8b19101612ec8088d53085240220e6c6650a922a44af8861103d506e60a08029000244540dc81cd1ed600020dcd1151ed602ea0c6c18d0dae1b447d4418d9f4e1b4c80840778282000403b826d218a023a03bc29500ee05040e2819b000200a433280bb01e606e424e868f099e563c2698599090611049c7818d20ae09bc0eb81eb0c1e1aac3998ca50e8e1c043a8811105562bd41568cb128123a8a0f5c3570e661c1c3938d66831b0a540a080bb031a00020dcc141000202b40c6c25b047d03ce000808f02fa564485493fa80ef05040009115063e0504014800100ee09b40478adb015901de000819b222a050403b8afd01e607ac36b81b8828300a40cd80010cca0504352860f0d52123c20e95ef052a071415f8261194a41ac1b38c51162a1cd439d874d0ea214240c693371a4d0d9e04594550a920104226414180020a540a0826114de093c88f4141852a00040a09114852b00047b58028838b000401481c5033655ec14a831f817607362fb81cc852b55ec0e2814184c229ba056c141052a02b20e6c0bb052200fc0e642c79b7e3d347938cdf2015069e1f883f30fb905061638d74815b380c06b8fa6805300040148255028202b411580ad028202ec056814100d6066cabd8001005206fc3358917034d0b1e6d380dd1b81069e13e81a683af007c0eb959e83b3121405241a7988e1cd2056c001005209540568edb0002066c0148141034e1e3412d83c915fa080c0ec8c3b063e0a5607180d51c3d07666d38dc71b3a07642bb8d74834f02b40d380011db600a41278afd040607ac0798f291f4e40547a7900903660a1c3e183ab1fd507ae61d84b70c31069e0d380ad0052000433581bf0bd61b84832910d0c96000433581bf1f9d07666d38d9d03d636620d3c0010d1a5622056c141045207640cd814100ee069c000802904b60a5405642ab965654ac4dc42958002096c2f5866b037e023c26984cf2b1e18dc21c859909b20d5c291877d07c9088e2e782d683b3050403b82292229069e0cd814100ee08a4abd41418002093c01440ad815a05047d38c251aa5050607080e31a5902b66d38c2519ad01ae14a82c6805300a4000806b04c200fc0d380ad0bee06ec34681d928b21a1c1f2873521f21c043a687510e0e311c84f85c507e603145af819528064e444bd929b010205045d941d980520d54035c19b034e02b400080290bee06ec035822304da1cd487c823128021c1c004800b002201340ec920f0cd2134c24980cb0a25088e03580ad0c9e00a4111819b055501ae0cd80ad00520004136806b214a0984ac88800847f009c57a406b80d60004014819b015a1a1c000826d0bee06ec11f880115fe563c84283570e6e51640088d6686af1c5c393910c811300fc04441a7815a000401485f70376069c34687350e0e1a1c62385c505ad0a4667382911e79) (ReplayFast.packedGroup 6 0x205440c87f71006051c3d08062838b268415992bd093a0d040de81c5027a1e8c3d08799103203b41ed80b7227e2aca0e2c9a11da201bc94d8a2c837b04043c794dc83735744034896502ad06d6080878f1b61058e01492bd14ee13145338a7902c626848b181b51431058e01492bd098a29e48a98a6d14ce29dc03885370682482c53f870d02c506d625180c12aaa29b494288490f7e1e6ca7192a7149e53e451641418c361c04ae840ad827201bc56c409789be00146d8402f8a72040c1a4963e80530e640148c0f017200a60148547070e00bc5fc8a670162458c3718ac7093a59040af8bfd231204fc3d78c0d0f32516c5ad402f800a00a40a0847f14da458c50c839714ae1d94544813f250229e2014c029181e00a44f6894900520e5c1c38a6701620a7c017911b093a06e447b88b3037a05948c487ad105e1e84056809717e2187403895630206361a04bc0971b6a2fb2056c16523121ebc41d87990162162435794b1015a155c3a08f7f08de2fc45fe83f91bb601c499781b501861792056d1890f5a1e843d480b10b1207140388c5b0b2602b494c41c58b122f9c08185011b0d06f65db83491b6906e688d849d053e02c42c4858d0846526c5e18bfd02060d2489d816524361eb43d78ddb0e021fc441d8305121241a20dac071294102f629b8071096646fa014c029017300145454029805200de00289a0805300141cb8387069a14e423f81b5223612740a0813b00e21d9401b88e911ca295ca588a7902c61c040dc83f507f2103c080813d0f3a1e7c3d181470fde420424f83fb060a0c0c01480bd017240dc16291fe837301c46fe8843093e030c5214163a84e43441fa810102c653520a0d153028106d60028765006e454c536819da41629fa0cdc71b031b04b4194417d82ce29420b1d16702790586283872c82a30ce4091839d2c5105063b280368277001453640cf83ca33a406740f382ce14ba067c4ad1ad502ee4d081131b3d02be29a913c815b0d245fd40a186662e4204dc9cb172d025e1a48c0a811f057c5584089866a2822035ccfb22563632032c7150625018e091839d05864134186836309f6140c8f99519294e43fc05c8374808b068c022405f8b0a5942028ccd90ba901162a39244805f27f440e402994f24554536402793ae2c6a00cc0191af60384717401981b6034c6e64007800e368c06d8d70800f034c0708df68003000401380070052086c00c868d057d006600382bb004e00640038029043601f49e88617279e20b4000824f1ad24f6c133804500a20ee4017805f028100be0178ffe80a30334a6380a1092501160138019000e00a410d807d000255ec03093cf00a24f441308d69099e134c224804511f9014609a812d24de020a022ccc31942081c65e402980021a340148007057e00a4ac48027008a076c0038019000235a40de873504fa1c1c3a88687017501160138007005200640008d6900c205fc0f386152b121cecac48549228a093c133958f011206740b0802f00be02bcaa4402fa02a0a5c7ba4029800e0aec0148019000e009c6b4802f05ae009c0038019005e175430a8f5d27aa00a4000824f1ad2464c39d891f0a922bd413384d3033a2c4c56c8e9d016204ea017c2b7000d00a6022800780021a34013800700320004014802f0baa17142e6806127960634ac4402fa18a00ba014c027000e006403093cb0052001c04b91148053066c0138019000e018400085d527aa4f2c30a82910e6a459439d874d0ea222540634007804e0064000800700521a3410b802f2b1100a6000868d000e5624028802700320184a39802922ca521a028c0072b1200640138001005209bc418806125ae4b22014c2a10336001cac48001004e006410c85f700c206f41f583e52b964dbc0c9859924de031c1b580a1100200a4205938509ae3f8c7e183fd0ba61d1c5ba40299002134c0798450800f000434680270032001c10b8061043e06d439a81bd00020194035898900524ec401d8095290a25bc4fc91e3011e152466c4029804e001c10f800100ca01ac00c8217005e262439a870d04fa01840da81bd04de19ac8868028805f0f943c683eb013609ba003c019000e521c94d871b004e076c1198001015a09f403081bd019e3dac8a2802f04de2b3499284d3040641943d8919d27f601446ef8c2d08062fb2028c27d26de01443a89179036101462cc806300a219a424940cf8032001ca43929b004e076c1198001015a09f40de8f6b005e09bc04d84d3238e377c101954917da1bbc4f44007804e00640308219036a0004056826d0362001a056c06107ca0fac5d3809b032609bc10c81b5035500be3358831005e088c454408f93121c1c828407da7a2185402d93cb036a442200cc0010d1a009c00c807d043620b4217805b279617340008261049e0634abd93db052a3e14103833680fb009c00c805b0002023c05693d12796184c346806b019e095403e40ad80021a34047958900320fac1f2823f011e00049ed816304b602b424b84d30cea020476a408f804e006402d8001011e4f442e693cb0b8a0632047c0010d1a009c00c805b043e06d410b808f02a227e494d81e6811f0064013800100ca10bc13e8217037a09bc056866b09a64434a03406580b6087c0da8735042e06f433286131736359c94d801101090066000868d0032)))) (q (q (ReplayFast.packedGroup 6 0x6ac1cc947d1d5d0fe64408ccc87e315341da871b25ae04b48c9892d2b720adc195860d279619547d08e9a87df04944878333075e3f84915907f08ce2daa1f6d5e920ea255a1eed4d7211a054a1bfc38d1a1d0d4617a8e3280c301841a8842d06fe06e42ce958886ff0d4459c806086a306e40028c030b222fe2030c061037200145e142ab8b8a172c3529064840701cc219409bab9e1c149124061800a01840dc894c80c3018404d81b902ca160c002820305220e344a484b7231234ec430859f0a62303a148c58f0e1a4e3c88b83ef1f6d080e030809b0a82135c2ce81b906a604a42cd8583000a56242c7878f0e1a4e3c080810b199a0fbc86d8351282a34ec4308d7917e210140509270813706e404d90f10b22252204dc1b900c200142a6809b0406300c1c6864902ca160c29393670212431c38087ad1a7646ec42788610a3a462c7c383f5093a1132101c1b902ca160c0028291071a080c00290c71a7621841554203840641b4618409b82ca06e400290d9071a431c69d809b18190b2e25580c3054e0e120acc15904f106e60dc82b700c206841bf41b980c242840d081b905960dfe1cc83ea85970f7475741b980c206847544151871a000208cc6b11f69028638c91c0813712fc9fa40618b3a001403081b107da02841bf81030232026c71e81130b1e2e649aa95eb178504661bf81030a6602842ce800500c206c486f8bc302ca4b344a440a187da018408c837f02a22ce4299800523221c0405085912b2a2e4c8038862814300146188b910142452a0a8c3f1096e58d40dc411987da167403081b1026a437c38d868d07f2046429f87250e1e163c38682cb0f1d046600281b50e36044c6428151177a0fec87d924110c61c043d0922502322bea1fdc4bb09562edcafa8bba82a314cc2c1800502ca18fc1c68ddb259a12ec0a88be487f300140da858313a650543d68d3b109e21846bc89df23761c0438692f313c90fb62ce80612b120dfc299800500c20fb45cc92b50f42218caca8bf887db0dfc2ce80610362160c00290df07da2f040b2863f071a55246ed929b22290fb600284bf076318fc5e1437f800a01844f642cb89e2445c7df406187f20184165816d076e0e543a383812b720e54299858306fe55141d892b50f42218c8e59595097e30ea1d8cbb30ec62ed21bfc59d0002040c2c18111022637fc0918333216a48ac38082fb0eb2093c12a825b1afe038c72542cb80c20fe429985830b3a0b2c1cc868d057600043ac838d0e020dfc09192b506661e843b090b510c6226408891cb0b1e1c34388849d2c461bc47f9861b251e24f449d919c86ff0e642ce8001071a2e3a165c3f900c214cc2c182cb22760dfc95a87a110c6472caca84bf17990dfe2c183ec859714cc2c187ad1a761e8443092b5239612fc5d94223893a5a1a030c061077256e2030c3f902060ee42ce840302da0e543a3913f06fe0e0405b82cb07f601849ed957b054e046403787a307621e648f48c3a80c30fec09a83b90e3654e48b2832b022635a42ea8249049a018403e873b0b72171411185490812013a201c59d08060e6400082d7871a0b5c5f0440387f2040c09a83b90b3a1c6ca9c832b02260e64000838d07f601f458183fd868a01bc67643fb856e45921fcc3f90e8e0ff4b11858f07f50ff61fc827b2a8a0fee24c811087f327742ce838d073200021f9c6a10d3e43021f8c533000a43ec31f8863200e2e221f6d13b171d01d684b807487b71a2c84d43d3876e56e21ded3dd27d21baa1d8d59526d212dc9b242c9855a0b221d5c58510990a360fb828c873b07a44f5438f8a5245d2189c0d106250cf6a33897c80cb0cf4032409baaa6026a1c5c58b07150bb61768e6286db307c84b4367800a53921b1c21b21d50d7610b836c86af00a445a43518e861bfa1a6c1bf11b50ce615c8230866f0e243f6431f80521e52189c02915710c3628c8e16860b1c648bb430388da223a16bc76317c50b2615889aa82674f540ef813324090b161db83e485570a449248d7917c90a86002876915110556094815523910a7e50c8005158d0a56560800514250a4629393c684b33d1c77582051a3108fea2f8420844706fc961816a84072fa461841e590ce211c9a641d7897612dc5f241c5855a11f20dcc15b000a27845c88c31177214b495a91012275067638182c882c7463c41a4029873200a2056c8510ab25a5a031c0ad15b201cc4cb402980c600140b18ac702be2fe4014908f0b1a0e1c0d480b12c8258145fe8c0329364a345f8416380c600145fc8029257a12741c3916313da06d48a887a90f5a1ebc0a3882f0f4220ec0b18bf100e20d744778c0282c700140588589257a12742c6854522a6526c6068bfd08b2582c23883f50d9a1acc8b090ff00d225e4209953a82a34a6c58340f3a27e413a02fc52900bd018e1c3816314ce2a24159806322c628640a88a4f072e03cc52b41518052018cb028a7f22c6286453392bd14ee15148c98ccd0e3604b430d87010e0e0e5c0a881b914d90546096871b232615142cb84c1253610e431b844714f228b446980c1067e175463d406394ce058c54482b30052423c95e8a77070e26840d481c5149e018c53c84c114da054452b8b390339018e53389a1070e00a453b81631512423c0d481c5149e0ce415992bd093a0e5c52b83a307b6) (ReplayFast.packedGroup 6 0x52ec26543738a620dca1d4c311143204442958a8506e7290c52b858114ed0c4650c823907320f941cd800101761c0496b95eb0afa163c0888311149a290453a895915050c46295928306e6292c51e8335024a4a843db87b90c5e1fec18884e686e7290c527925714ed08e61cc8001081a0b5c1628499081a0e641f2839b00024b5c2538187a7b6057c05f81870f6e1ee469d87fb047230ec5d9945122720cd4092831084731d8c11c412b94ae2a2c2428a4e81770e642ce858d0eb61d0c8798759017609846f340bb873216742c6875b0e8643cc9b187590d1e1a341f583e5003a06941e3836b28de16ac05d911b083a04aa05dc59d0732163487993630eb20444089837304da02ec08485cd071a0ea46c180b1187917365f181091b3e1c0c34d89d485af0b5c1c68bde8b3b16741cc80010eb21a342e6840d071a173c16b8bde8b9f0ed422345cd87321d64130832507321d6434690f3088e0edc2e6459d873200043ac868d0b9e103416b859c8baf01842ce45cf87321d6434690f3058a4b5c2e6c40d0b1e088c11c8ae0818b41e426280c5063d0c5e0e08317199e0c142d545bb87323fe20d3c68d0eb21bb40d38ff30de2430432586711d2510160dc846485d72ec476b8c3684732ec462a8c37116e2e02010c40500420baa0cac54d0e8e0e641f294db088e57f43858243049e44340ca902d16861cec11c8517824e4e5a033c3e502620adc0338ccf0a2d16de5458b8717c616dc62c448f87320f949b18a8b170e2f8c2db8c5906720abc599815b091d16de6c08c3c8b632a2c5c38c590ca230f21a7c34f14590ce62cb868d06ae454c00e83db0eb215c43a187130a761e14a58877b063e23dc31a83388b5b26740a889d88b57467499c45a98222044c9ae459d82a22f7a22ac455134d16662a090a5267e5124a60457998561744a9780bf16e6248447e919c8aef0ed41cc94db0e8e04b426b858f0a824b5c15b875d28de093c19583810ada468a2b3d33f265209e22afc99100c227322abcbb10372293a2a8ca03037226822a7ca010372267a29bcd6313b9129e2538a8a8a6b14ac3818109271514be1f2824f106d078645681e08a4b293c7a08a568a3b25444aa8c23096630ca289c85f2491070e0e181ca8a1f0e3465b4439820614e41a484388a131e1c123450785a24d3c21b4325864a43741b943938c72549a095d33b21a203d477040bb81762a2a085c079025503fe08580fe858b0e4c16244cf899e4a8491d8a308a0306840dc89b689f71cd43c9908d0e4113e6626909a86770cec52744f38e321524a9044f185622eca1a7ca4314322a2c1a78a56867726845218a1909060cec1d792a10f721e843fd915b2a31137e4d48a051392254c4fa44d9a9062b82268cb49017e2ad2267ca451eae28ba264cb1507d512b60e883af1e8d129e61e8bb518b222dc5c344a18ae246743088c9889371a1c828910d2a7912667b48ae087b716ec0e483da87530e343818e7c83cb0c1c299871511d6467431a8ff30dd6127452183a90d221a8487a8a790ffa030c0f244918a6614e454140a189ae14fc2c7870d271e1e3c7f1889f0eb61d6499994f7009641442b5929101ea0282247c16517a6281a244c109071a1fd467782091cf1121e0f4808b17c21a7430f8d02871707a4045937f134201bc0838cf4855f454c346838b055d033e4d08a5700de07a4544847d1432187c0678a7929364712242cd631431007600e800f016a415a241ca4303a2293a1d4ca4f14860ea452b447f949628f47a18a5288fb0ac45d54465896e12fc539417382e624da03ac04b00e9115615382b116f91146081813d0f3e34ec89c8c3b0ec630da13dc27b14050b36347824f0e260b341bd444f82064cf43cf8d3b22722c82224c9c1139e270a223c39321e64cc43ac4443a626423497c441d883210742664439a2e241848f544338a8650a2076c11f00de0a9c05f80ed0f2e1e848b78a8a885f0b2415389c4884326e44d189ab135a22dc4d9441b8a5a139a009c01f0026002c00d8402881b2a2c542876315110dae1b588f088170b34a344403a9b634a21cac88121120fbc0ab42dd823e45ca155ce8105ba3a0a111c2ab04460444201840b072a322c05f868d05764644a85931902121c042d989770e8e4904979849d10961bc47f98c2b257e174c2a885d0881704442ce839900020e347c142ab82221644155876318750aae0888591187a088e08882ab08160e5420681090d1a464415d89770e02104c111924088271a3474982431f6e0044a248158881b167403082ab0356515a205c1110212167403082ab073200041c6868d05761d643809241093a12ec25588bf21c61bb449983f317890fee2a690e70e363334096925b02ae01f4194908907df00546c242ab87de04442c8810907f60e54293806107e2100c1558f591f42008406388f11bfe0494202870124823dcc25f83af16cd10168bc96010eb10aae20183fb07de0fc408885910212149c2c1859d05561c042739241109612fc6ff8c2b25422d9a201c1110b22100a1f7c1110b220fec030859d0356598c6ff840307de27d2201c06115a50aae2a683950e8e43cc8bc914f0e6a1d642b382390e2e055c9f88afd055641421fdc11100c20fec2018701199a3c7c1e383990eb225ac19244038212149c9b39241097e2f821fdc0610b3a)) (q (ReplayFast.packedGroup 6 0x2ee2328f8681131d643ad82610e86379a036cd3705c2342a032c24f07c20e02017c399027a02240178065057601b42db8ae6805f0e6409e802f01130694264402f827a4d8c03282bb00da0e6405d82b701120dac06482a30b1a165c0818349019e135c8f2853b22363f8c38883e1093a00bc076959b0b561c7c0338131026e468c08d8ea7151e0e347f3411b80de351c1fe865b09de147a076c399269e04aa017c349020614e4017843922e23a9c05f87a300de1e649b28b6a819f0d240818111022645648c28e6d10aa0e343b092cf151d032609e9363140e019415b82bb027a4d8c4de8399017601b4044858d068e03240d291e52446044408981730116122424340c980ca0adc15d813d26c60e6405d806d011226a426f923713b902260448a8a818f041c1fe4089a6c628b42c68089034a4794911811102264bdc1c54089869e2682036c065056e0aec09e858d26c6165c05d83990a2240b41b58267018e01b40648089076a0b34a6d853b223651bc09b849d0b622b4454c80b1068a4b4a044c065027a1634816824f0e8e0adc05d83990111032603680c700ca04f42c6902d049e1a1c34782bb0a220dac3a382b726c602ec1cc80c929b6004c1bd95fd070251bc37c9463059a0574828800922363c2c20e8ee102360c6c937810306924cf43cf8d3b22722dac227806f19c2350414d8d14819341ac032406d818e019409e858d205a098412786870d1e0aec288836b0e8e0adc9b180bb0732281c4de89a9068e02241da840b29b6004c1bd806d059a51bca31853b223649bc672841d1dc20c6c0648f1b1a8207bc12c40c98192196450289c9136259e2064d49b080e1aa4a5981011c3237ac14e8448818f04f42888065056e0aec9b18a2d1342031c50b8a87148229d425c80ec818f019415d82b7145a04f49b189a100de0d142c6902d049e1a1c347851106d61d1c1a980bb07320f2450c853901120ed4009837b059a0e04a31853b22360574672849d20c634fc69080ed0722426411b4089abfa0f842de4065873204f41f581a507ca0e6c0328089018e033c064848f15cd03264498ae726061edc69d810322722f3c0648ba0819f022409e9363140d031e044806507320f941cd813d07d606942c6936301764b5caf58a070206031c5528ae3155a2b441568333016239742d48da51b9213aca6240c782064b8c98187b90f420c7416e8b69174230e460b80bf06660ab4a4d80cd1c010226032839907ca04f41f581a501120f1c09e80c706ae1d0c3a2868d01760194044839907ca4d8c08f40c7827a4d8c1cc83eb034a0f941cd806501761c04044858d019e0dac0a289a90a72040c1a4818712022adc551838d26ce39b47ca81111b9237741538fe30e22031c54b85ab1c1e076c1428f44830f2aec553838d107d05161cc83e5073600bc1f581a526c6137a067d36307324d3c06789a902572aec2878aae819f4d8c017853713a102261cc83e507d606942c693632bd60e6c04489a902060d24572881f15a60ab405885a91cba369429d8dc92989022601784de80cb2a2c032839907ca04f49b180bb019e1a341ab87450e86022408fc33921360abc9774089827a033c032839907ca0e6c1f581a52506454c9b1811f131a28245058089141e4c1495990f4823f454c9b1811f148a264452491a1260a433a08fcd6314ad033e032839907ca0e6c09e83eb034a16349b180bb14ae04ac06789a11432059c516811f0a720d248d0868906d61ee408887a11fc61c44891814500d255fc2d581db046218ec536406587320f941cd813d07d606949b180bb0e024b5c545928313424c141a48a4f00ca1ee450c92a11485019629c886f0f421fec396916f028a019430d81cf145904f61cc8001033a0aec11c82d7027a315c0dc82231ed20dac25396630aee06aa09ec3990002067415d823905ae1d1c15b957b27b60a8c05d8701068e0c440c390a1076e05b413d838100de040c127813d08a21d743cf85550b1e18bc20d8110830f4f6c1cc800106d612640af80bf087209ec0c38577022214d461b4187893213640c343118372160c7b485310ec602fc61d80b1096e0e1211cc19d057610320f2c58f25b106761cc819d03ca175c0f2819d0732000411c838d17c508e61cc83eb035607941f283c7033a08e400e868d0736000405d831107320fac0d5812d0d1a00749e183e5073600041c684d112722ad42e887b70c5e45642424311825a088c29884d70b1e1c442a0875d071a2aec5e885790a2507960ce823907320f941cd82c525ae57ac2c781110446079456f8c351dae2eba0f2cae122b2212c615815f0a6a47345cf419d95160e641f28311076e02ec8b2934f07d6064c0d0839b033a16b45258a5309220d2497482c30ffa3e2470387a501b247ca0cec39904721a340ce858f0eba02ec38883e506220edc8b2934f02860fac0d0801d0aa2155c52b81e5145a0ef4292419d87320c448b283e5076e0fac0d082390d1a02ec0889319213617ec38987432c4615f42a8855702460672188c23907320f941f580bb0356286418883c706e604b41cc868d003a4f0c52a8a411506238c1d484858222135c2c78fe30e22150424243a98a4e160453a437387320c441f581ab07ca0f1c0968a1904721a3400e93c301760ea426b858f1fc61c442a0837311be12162d588fd1fe6) (q (ReplayFast.packedGroup 6 0x20e04186c70d763ef2041c1191f6501f681786c30d9e40ca03ac6bd0daa40c2033c6c10d9a40ca032c0070a82135c096802f0b1e1a34032859904da076c03a870d00fa52ec30594e92a224794ac44065805e04b42a0858f09ae019412d80832982019ca4f408380ca1a34017812d0a82163c26b870d0e9a01f481d94bb206a53a203ec00700f901963468007005e163c13780750e1a1d34032807d8b2e562203ac12d0a82163c26b84f5298201d4033d3e5297501962a084d7025a23f4052871f0b8e1714a5d85230af653a420f80a3226d00be096858f0031008e2b5858f0eb900862e088fd08bd007e1a88e3c803b0ba474140198a820434a5b401582e2090483740118c5e34ec0bc84631119001e1cc800705761a3400883d3002a007c2e588ab08d5005600a800705760e64008802f0c96459434686eb03d2515c00e94430326069c3ac870d0342044c08895bf00020f4c9a781430e161abc39183c907e600642d6876f114a21d426584230ef218b4338967b020e0b6473440198732001c15d868d005e005432586eb28ae004400e83f32886064c0d3849d0eb21c340d08113022256fc000916507a64d3c0a1870b0e023e1c92088610c5e138c1fa84cb09e61de490786712aae396c17782e3215e3d7a00ac02f000e0aec34683990eb23a4c00883d309f219c43758649048a45941de9457003a510c0c981a7093a1c340d08113022256fc000934f02861c042218e5b009e523c2ae80150b5a2a4c08380d519b500560dc952b1326157c7a0898e802300440178399000e1a343ac870b28ae0aec00e8019002a06aa00cc02f000e0aec96b871b07321a343ac870d07f64974a6b8f59206a4be2008c02f0732001c34687590e160aec00e8011002b16342a280c523d900460178399000e1a343ac870d02220aec00e94430736515c0d5854d078e005408a811b1242004446f892b11fe3b5c4b140118022008c00f81110446149c46688c324ae235a00ac01d0825001e00382b7005e0084adf8399002a54e438d8749077204d40888113065601f400c8001010601841c681090b5a0ff45804019805e1c6c01083b9026a0cac1f482b72b7e0e643a3816d227e01943ae83810baa3d742b18df309e6185c9c84015800e0adc010802f0732000400c80a10222044c00a80670e164d3c027955f011202142d6810707fa3a9405d40858372020e4d080c71459019e3ac82610649005600c8007056e00842cd802f07321d1c1db816d263e04cc1f394db088e57f4a8d8065272e090c1248015001a008c09790c1010613cc18284d30a3a1cc40e181cb145a0184549850080330e6401081a10991001e010802f07320fac1f282c522ca06940d08193028602840888113000e1c049a783e502860fac0d081a50032101472d82ad18a9006672d82ad0a9e54ac62a40078142044c47880010e6a1d648c192bf1ed61a1c24b801d221a1cdc2a4851d00ce436c00a801b001a091c05a80850396001c00c82991c0902261f082e480cf019c17782e31f8d019e73382d91ce1013e73082ed05de0b64726402180424d8c1cc802f01420444089908f0b1a47b42a2859706d6032402780890e3646c4496873b0e021c1c03383e1062e047c1c98e5b002e033c076852d06c24d9c54740ed859226e2067c10907fa10ba044c04f019200849b18399005e028408881130a8a16342dd850701121c041e381090176033c870812a819f4c6c4d440bb9cea399416c8e6e809f00841b59363073200bc05081130b1a47b42a2908f0e8e43cc81687070e161a1c02780210b1a40b401790f30e161c1c380874701920dac9b1839901420444089908f0a8a14bc1f0801d0b56046c05d85870212396c067842106c22a5c1568a8c819f13c48d5842e819300841b59363073200bc05081130a8a423c2c685970192033c38d91b1125a1cec3838067062e0f8472d80ed0726047e00e85aa81db11f451582ad1435033e064802126c616ec15b833b14590326010836b26c60e6401780a1022616348f68545211e1d1c879902d0e0e1c2c34380c9009f1c6c96b83b50e760adc133826100ca004c64d8017009e05bc47640c9804216348168687005e43cc38587070e021d1c1b593630732028408881130a8a423c29783e1003a16ac08d910d09e61cec30d80bb019211f472d40bb8a8a165c9c9951b060900861cc802103561322010c399005e008405d80cf2a72088c319815116922ad45e58bdc819f0e64000802f078e0f9415b81e1019e088c386858f0111033e1e3838d16922e2c55a8b01066212b205dc02f0a9a0e6400080bb2a723334096919302221c0454284652482040417c82ef02ae0d54b378f1c81770e640108a19005e0f1c37d84cf07ca30ac15b885f03c228b423f80bb0e1a163c2cc8324817702ec0884021805e15341b583992a8a04441f881950736033c111802101da0f8400e811b03c211541758a9515422aac0e88331194e3cea08dc7070e8e047a067c02f06d655141f8819502221d1c1a9854d073200041e4802107221c1c4048813019e03b41f0811b145a047e1c990511ace16cc121838304ea09c49cb81c70759046e38080010e4607a423e81e109f61cbc3b68465248204041778e5b195a3e64657939328c103b61cc947d0b79033e46e88cb118e23544ac88c08193289456c95d11445) (ReplayFast.packedGroup 6 0x3fc3aa925d032a1baa085c2a50a9a042c15c80f501fe054c119807f0261054e152854d021603fc0e38131804a03fc1488f5924c904b607a82a50256001c096825d0bf604c493181530b7e08da0a9c0ff072e1c343aa8f9b032a3292098c457046e1c341578db11c8a1b4c71c412d854a04b438682aa825b0a9409e80f50052001c0968167026104b683b8081024e42c4a0f40f5800e193c32580f502ce00a431c8197054a04b4098c4d31d1104b607a821d0e5e001c1cb86f905a20f0c09840f58c961cc4152812b000e03d409681532c6a0abc6d882371c8e1b3471c4153825603fc0898dc91bba358407c84ed11920092096c72f0e62054c94e8239025a49d410f827a82a71cc487b907d0a2d03d6152800702ea03d40a98355050903d615281750c9e0d9415b938f01e90ade0ba872f054a001c1cb950d04b503d60e38355022e03d482f41758c9e05d40898365271d05d6003864b0c9e0a94095813d04a209a410c878f212a0abc6d88e471c7235f47218e351c6e1b340ba42af8052001403e8a130ed22852155c11302790a960038029035d04562a680ff052241e408a42a39b2a0b7c6cd42a1829a06c214ec1ff1a650a6e5f98b1d054a2d92095c68d02550a1601481af0279029e0538145073e01f455341678052552403e8167052909ae6858ced05fe35320e1ce990386082477d401d9d8a0074756412b84d603fc01480070d1e1d4c3439589033a45e4095827d803e00a40d840a5a396443c052425b92320f0482541c3841e3a620bdcfc71e3a0ba47fb4167897e12ec565408d94c201f60bd807d0386059c1d08353030200141e4802907860a840e695b7134214cc1a081bd0119070e03e825b02f609b400287670172333438082a10386519453f8a6d07da091213dd51f065105ee0bd826f800a293a12dc25b04db001452b425b84b601f40e1c0ff00520a840e181cc80fb00a403e425b84b6060400283c9005206b44ce8a7b02260d040838e3c84b705ec0028a4f000a29fc2bf85270ed2268411b83411e662b2408387010f3e18bc8c58005005207344ff871b237505ee19783a5060e06041e48029035e05ea08ac11503cd09665df800514a5020e837838107764e5a03ec005150901d604180750d9201f2127c635291509160028a7682c31c5c38c817302c21d7a11cc3f921b908de00382c6844700a407641cf8e861d340f2404b8a7600a43c7870d271e3f8c0f587590096073c94841eb80524e0c388942683cb1a3c0e741e1803e422409e411f823e3bc477b82df1de507761bc8c26818f031c0f241d1818e16aa017c0c7005d073e063849a8397031c2504155818e05520e1c0c7064d06fe063831e8373031c20841ab818e43020d3c0c70c6106960638fcc8343031c7db419d818e44320cac0c70619064e0638684830f031c3044179818e1ec20b9c0c7233905c606388a682df031c6b3416b818e05aa0b0c0c720a1057606385d2804b031c012415185ca3afc94e8ee2828b533c5634143835e007e00f814305e60bda0a1cec505fe3a0a09ec13d09aa0aaa09ece3b1c7a0b6c719401f803e392209bc8bb12ce2c3a099c13314420cc45234133867e0cbc50e412f825e36ec1748da8825f0b6c6d5412b99e645e4089411f823e3dbc16d8f64823f0bd41748f5e82373c3c79a82df1e39046601490fc821b1c6c1df40ff800e253400288e6809f013c72840ef818e06fc96140ed818e1d6413e858d0a8a1822063c007018d033e2128d5e8193041c2a940c791d600144a740c587ae000205dcbbd176e0fdc5dc40a7969a2aec1d38bc2814b048c95b4075854601d403e409983f60ffa044cbf3000a29c2042c3471615019627e8160805f06fc429402380ca008c26b8541025a52ec003802f0b2e0e5c9e1958880cb001c01184d70a8204b4a5d88fd0b360f0c06690ab18fe0d7c54f402f80461c7c2a0870d2a79008e2a0812d0b86021401180890132008c003858f010a1664032871f0b8e1714017812d0a82135c3a38301014a0dc415f868d278609dc291903b215902963a3871f0b8a100c20f852327860afa04cc023010a150409685c3072e0226a38839509e9008e032854109ae04b447e871f0b8e171401780891b6e0cb42cd85690ada077406680ff004a008c131824b014d008e0428065000e04b438f8089057e1a3426b854111fa008c6db4089800e1c7c2e285c30b7200bc096854109ae0ca466c856d277a03fc1cb834d20dd0216032871f0b8604b40ed85a5065202141f0944b22610216032812d0112170c38f81db0652021415c843128e217bcac4408980ca170c09685a50e3e076c194808505720eeca3881ea810b019415c812d0a82135c47e8541099a1b8a032c0650e3e04b42a0858f09ae021466c861303b618342cc830f01121ce404c40a195d2001450d40998052001c7b1408980521c343a986eb2af502160328029025a1c7c2e1832b06520da4a38913107be4f04032871f025a0cac2e1832906d251c4044406580ca163c9f9802f09ae1504096871f0a46107c03285c70b8a1704042827904e2026401283011dbd021626b8541025a1c7c66c85c30b1e16641948085014251c43a380ee814304b4044c4d70a8252ec017858f29d102162a0812d09ae336438f83290b4a01942e185c104ea0dc4680408381063ec47dc86b51f75))))) (q (q (q (ReplayFast.packedGroup 6 0x4453340ad9616001451440658a9a0e4a008c065015a00440028061158d0046357800500460044057858321b214fc386938f0b1e1e3c4a68101020a27b429981250b3e12d40c2412590c234ec93683872706061a082c6af0046004405790d90f1e04042c7870d030200142728b99024a269448c837f178502be03280ad800a3022008c065000a30240c28011000a008c25a85271f0e27b4430862f015a33345cc903f228902b6380810925e900460c2852d020a057c00887b70f7234ec31787a1228623cc1789170802304140af8595000a008c981839b015a34ec317801122864b94479873f06b20e1c3808bc3129a2fc43ad87590a9244bc21b81e4815b14b42c38065000a2184ada8c0880cb01940568109000a300a056c0af00464af403280ad030b00145fc414781fe088a056c49d000a2fc40028c03016216248b492e507ee02b20a2c005036903b62c6854500520e4c0a380ec815f16340148023028a190c31b80ff015e051e38381d0828b008c279858d0a8a00a407f873b0e6a1c5c38581d0815f15140148119039e1d62032d6030047008c2d38005181d008e3b28a670e461abcac48765004618745f889490b1a526c5fe84590e561b4435c86c511f616240588ac708e2458c41a883913da051c3d084790a0a451a011c7650d5e1c8cac4858d0046299c4a4949b17fa2d6c13281c480471d9435787232b12299c4a480231806019408c87471786059429a40658e4625243b28bf10046300c380895710a242041c785051076212c61584b107560fdc53385890d5e56242c680b100e211cc23789ed0cf2156489495b1158e2f0c0a2818480471c8c3b28bf1129212c453386af2b1200a44a6858d03d6031c709870100ca27b48948023158e2e6445b8b5a80cb01c408183490f06019429c842300e2448c70987a30ec21c048408899015e140c3964319805a22849d0411d8b1202c44e788f5020220d408e4317896e296a013c02713ae01bc4f842a58dee0a94011871286230f2c000430f8e3628d2186cf531ef2388cb16901685cf158c2b2427b84f62c2a0ebc1d727ed07ee0fd82111a09013e0278e6085c70b9c1718c8905f23272171c2e305c2321a033c92f0da6019a173ccb919420b9c646430580b20092181c6710dd50c0610a82be822304445de42d38ae615c426d84dd07020e0c1dd82d285ef1984181419582222794002899a825f06540978d9685df026478342ed84220c62175c54102a90ba67f781fb1ea509fe80b827f1aad0b761b1943f007e09da16cc98715ae030c55342d78a9a41e216ac7472bce4c2a166c55b0c92130c2a490d3008247dca6c42c9819a37620c9c5c10b92064a162c6a10d3e05ba15ec68d05725a4215dc3d5000100862b78020856f0a4453342af85720f6a101c4bd04050aae0fd8ace854b03fc0b94015872e00520e0c1c10df205720edc1f715e1060e0ed818282c70cbc19b405f89460fdc02f80df01b2058c834419383260a860b9875c80bf11ec06a805e80c70a84002806285472fbc0028a6a854325fc4d7413f800e04fa148c00514860f241d3829e85071314371850d24120a0c24a857506ad0a0e068957c84f701845104263973201f4557425b94ca0184603421f98be31742bd421d996632d42bd41ff86860cd409bcb9500c2291a08fc39d026d026615e8099032a098c7168189032e001c01496651bc2036410e4099832e0af40958f130152087c08f827303fe3c4404c8f150d6208dc30082bd02563c4c3588f170e5202442ef81890572417443c887d0fd221d46f485d90c4a3b941088d0908464f4a04cc1971e2e07fc7888729057a04ac054821f04e6047c78985df04b61abc36f811b0132417212dc25b046d026643e88752c5e0264684882d1dc9096e0cb81ff1e220af409586c51e2507fe15e812b032e3c4c014818903fe1abc12d86b31e2a001c98a8de101a6087212dc197057a04ac10f80a904e6062408d80e101ae34247408de1044e01649b641ff832e0af40958f13043e047c0488661015209cc0ff825b1e2a1b7411b41ff9e2e177c0c487e10f0219f484881fe84b708f46f48de11ad23b9210fc197057a001c0148189049638b406f821d9d020a8468441ff88d23c34b38811a832f065c0ca82bd0256257c00382db05ea062410e8f930496047c0ff821f1c19000e00187ca843f0b6c17a8029043e06c475b421f9d6e02740a68fdd1a7a08140708c6f1fbe0a5c48d8fe483ff0bd416d80070052034c0ff421d800e00a406f81ff9d6e0a8469e419785ea0b6c15e812b12be098c7168257023e07fc0cb86610bc61b3433d41978bc621e443e87e921060dbc9d08e0d272a34f20cac12f054506366518cbb05b632fa0bac0f5054a0f74085934f000e096a0b3cd8b216d042e07a83970e0e1c34152810a825b0b547988f9f1e060b6c7c8410ba3261c6c87794711f424f2c0c640f5854a03d40858167025a464c9cb929d2be5059e08582af0e0200a41c3800702a6059c14a89e72ce61c345ff416782a6001c2c181b502a6001c08580f5054a04ac1c383970e1a044c7228e470d8a19cc5618d1b1781054e0038a668217001c08582a5072e1c3405383c3022639040da811580fa0a7a085c2b901ea042c1418ca50e360452098cc91192e0b6c649410b82160a9409390f701ee0ae407a812b0bf6) (ReplayFast.packedGroup 6 0x18401a8387015a36c40899668814b00a4082810714fe03d45308035014602140528a59097612a4a9540a5805229842bf852d2536291c18b80a4820f00a407a80351b62028c042811304f60d14b3440f5806a00dc1a0800514fe041c0898035005259a2051c39701ea028c08a80050052302401a8115000a010c4f68583070e376a08ac11514cd03d601480f50209043601a963481eb03d491240ad800a279c0828345066602b45ca929b24b62fac29f8bff000a22c45f9410b80520c3c95f80ec815f0c0c13a4075872605ba024c0290b1a0a8201ac04900ea00d4085407580ea02bc0244035800e05ec01a804900ea04a42a680af28ca0e5c1ca40af872e4d3a03ac397021a1534096907900921c0401a8029000e04bc3868e731f4204040f1819b015e01d40928133077e120c7a3410d8a9a04b483c803527a200d41cb8007009204bc086908d0052066c05783bf02cd04be0ba8048821b04a42cd8049006a153407f814d007a55b40aa8d73021a1cea07bc24514b501d60148074815f0e8c03ac0050031012600380ff005245e439a8717015e08dc0b881a1009204ac12586dd05cd012639a80350a9a33348bc914f0e2e01246899039000e38b403a9115056208da03ad1790e2e33342a680350e6a453c02490391a2638b40038397036a1c6407f80290c7a12947ac9035025e0aa403080b1053501260ab835500e900d62a68049006a33348bc8735229e1c5c0ab822500eb06241cb82d0806b001c0bd83990092192c9328029035e0ae409586eb0092192c01a807f24ba148428c85150a9a496c932926b00ca03fc3aa816f072e41ec1df936f02d5012602480750052489439a914f046e089c82f83e3015d026600381048093026438680f71f42045c024803d02d24974096417b805204120b4c0650e361cbc0f3822e81330264325812d846e001c01480ae81331d54386854d0e9e019407f816f23261cec29085150a3215ec22d8007072e03d41df8e8f033d01d6032812d013205a439782330092412403a41698e6a193c07f812d0e2e0194322817311b23d6491280990e3640e411b8029206a134c28e8e2b0fb2037c09586cd1b95026609687170e3640e40328029010201fc03a92250e6a08940bd84d3013101d628c851501fe00a4397870d0eaa05bc3a9811701ee41ec37584d300e904b6ae7854d0e6e0d949c78f59206a573c2a6873706ca4e3c3a7806501fe05bc3aa925d00520e5c0ba82390b36134c09680491822045c0b4823e825b153439b875304e619c40968236819f033c6ae902108524092067c0cf1ab610ac81140cf884e033a0aec7090e2205720c2cfab202e1af480e408d8052023414a417da70e081c0fd41439a8e4ac4685407d80fa001450c40a3962201f454d408f805238fa042c99500c2279a021c04302ca023a021c17d141900961cb800700520e1c0e68e3f17860594012858f1806252492c80291c7e07342c88c06804b04dc1cb800700520094006812b0eae1d0ca3881af0039009600687550e9e00944c580430b3640ec81a40438052001c00680251316010c3a78755072e22040d78131207602d2012c00d004a0e5c3a7812b0ae615b43aa80850146560409bc007023700a40e680fb803238fa042c12b004a003407b90b1072e04040038029070e073471f958912922f0c15c86e70b1235dc7b18d1b0162222c1a3825b15890096012800d072e22040038029039a38fcac486e7010a00641e14085872e001c0428137026a0c8c6b4819e810b029c4a1904a804b00341cb88810256001c13980250b36146c28c94c90b364ee41e0818c804b1d3c3aa85ed004a3f0ca84857a804b0e5c33a400d801a04ac00380ff005256248c881cd1c7e2f0c0b280250c8218d432681730eae25242c78c0302120e1c92c811a804b003401480072b1246440e68bc301f638fc0c482c11ec602140c289ed023e00940818e4f1cba300c10084f71db609aa042c00d0052001c71f9589232207345e181890582021208dce0b05450096014825b00c2009207dc029000e38fc0e6958903120b0415c813d010b050c27a825b00c2300c012c0850fe5003609585ed001a1d54ad8811b0df2422438980fb004a04f60038029039a38fcac489ed0572040c08f9668823700a400381cd1c7e0a1400cc0611811003600380190bda04ac3aa95b10df21c4c86a80fb004a00a400681ad039a38fc4f681031c7a03f61a48c0e801b006407e812b0eaa56c437c8ccf21aa003400d859b0a1202d413940258eaa1b942a08edb02ad00662f6812b000e00a40e68e3f0eaa1d3cad88bc302ca009400c871318061bd408d950d0279046e014838724b2096a012c0070235006626b812b000e56c407f86e50a8207142cd91d10252028c00c860b02ae009403c91e0838b00a4218813d92320f040b3411b805206c409e40998a3a026416d811a836b00a41e08919035e12320a1c0290285028e81d80a2832f043c13e40a3814609ca035c1ad00d504de002802904b604dc03082591bc62d520c5c0330bc211b48454187860e0cd416183c112323f120c0c029000a01f450b87670529007600e8181032e3a320c2c029035a007a0bdc02909a614740bd411d894604720c0c2f505be0bba03ac075046d028e0518896824b00a40568a1d1442287c513857f02c5041611b80af8316)) (q (ReplayFast.packedGroup 6 0x9247bc8091202600fc02c80871ea60a4c6f487df1a6a0ba480b8445201a00cc23380b3000a2d3a014c0031b8a07a401f945500b2021c2a58cc719923eac13a80ef024e3bbc7a981f7202e1114014900c811b000c0f48039198e3324046809f8baa060c9ea408d800600e40f48059007e021c225808185d2405a01cc0031e5a00e4040808d03d203d46ab805901ce09e413b8007013e041c06540e7800607a457b80e7202d03d60018209040207bc07e408d800603d40828f53007209e40468003021b4e546ab4105800603d47d5803904e200945d39003051602046f9800700021b042628672811b000c07a82791f5602047968b45217e023207ac03901ea03e600186050c0203e207ac003010200e47968105202e35a47a98fef01ea1f3c3e181b31e420bcc8068f011cf503d60018fef007203d47964105800604146ab8f2d0d223fbc00191031045041e00182bf098a0002082c003015a00e207ecfab01f3405c6b48f528103000c01c80811aae02b67f780ab8006016479689f705e603fc73d803d01f203bc03e82768147000c7f78f2d0366475c80690171e420bcc22280a28103000c01c8f2d01023eac0558d691ea63fbc30280ad0bd2179c806901f13ee0bcc8598e7a81eb16bc36540ad800626d418586ca8157000c8098691202e41042ee89608103000c5a540398006388c01c8fab010203646ab408d800622e40d9901710364032040c003011a2e8c01cc003011a388c79680811aae00ec1268f79047a1f6c84187d10156404c0568f53162e510480b84411fde17748068207007240da056c00321ae4e9a055c0031c4602341268f79047a1f8443682990cc602046ab84770766405c05586af0d2e26fc3028f5281571afc11b4081800602347118f2d000609347bc823d0fb6420c45c9017010206cc052d00d1036036c809408180060202046c0031c46371404687eb000609e405286e7044e029e00382be814b000c796901701ce000c6e287eb0006405c3008f2d1b8a00c413c80a50436001c7f785dd057e475c357850a814b000c79690171b8a00c47a993a70f9e1f0c8eb40a386ca39ea046c0031c46371406b9012810308147f7407f859e3d4a03cc20d1fdd01ae1858fee80871b5c11b403584163fba014c003000e404c23380031fde07cc1ec8b06804b000c766401f800607d41078f532b4e405a00ec0030001006600181aa801b1d64001c029013204ac0568137000e028c0148007003e023400c8003003a0d5437586f104d20e5c021800c803f00a400f8035000e0e5c71f8019000600741aa86eb0de209a40128043891625240d78d77078602c40524025803e00d4006401f8032000c00e83550de212740038029015a060471f89ed072e0ec200ec0070146006400e86eb0de2000c1348007005204dc006848b0085003609b8029000e0e5c0e681af00190076001801d043202aa00ec01f003a000c1348007003200a40e683970e12009408d807928e210c44f680fd00d501e6003839707860c8a012c003000e00a41cb81cd178609a400c934f004a0b0c03c825b03fe3e2469b80df1b5101e60038025005207341cb8bc3030e303a012c029039a2e6200ec01d003f001c01481cd1c7e300c1cb8bc302ca0e1c92c8c0e803b000c2f880ff0b1e53d43ab8d130c6a05ca00cc25d000500361e180a7153e0b22001c019000602b40124003800e00a4001823305720412001c0030e6a001c014801d036206bc0a5814d00fe01e40c495890256003407f82b90dd609cc11586f118d624940b5401d8006001c014801f003a00f407c8197022e020403c8105000600744128735025603fc15c86eb045631ac17580f481f705f407d41018386050a001c0ad000e00a4ac480250006006415c8232803302b401480071c7e0e5c0e680250031000e0568029000e38fc1cb81cd004a000c00ccf630032001c01481af0786029c7438ebb040e3b4a001c0ad0052001c71f81cd2b12000c012812b001a03fc1c382b9010209cc37586f1023608ac054861301ea1ecc60195bb02b903d60038029072e07345e18e3f158a301c15187b51aed000e05680250256001c0068029070e000cac483970572073471f82730de208cc5e189ed0152127403492990c7e0d246034003815a0094003802900061cf47b181b1027a3a2a001c0ad000e047c01280f5000503ee9c380fb12d2342a07dc2090f55000e0958007001a00a40d88ec11d8633ec74a8e831d7a1b142ed8003117103d60568007023e04ac00680292b3e022c21181b126263b0c6c68e9505ee3af2056c0070145021621191de80fb00ec04a8304808706bc1be400d801a00d401481cd008600a40068035000e03ea021c007005201f4604802900fa0e5c0068035000e2f0c082808500860944095824b046a0e1c056829f0ff249641318c030862009408086f1093a48fa056c07d001a00d4047c007181d02160068035000e023a006c0ad000e028c0068257005238fc0e68085020625240d89306815b001c0518dc9072e0944095824b004a02b2006c00d1b92044c1cb95810b1e135c0148007035a09441259635004a3a2c7b182331e7e03e40988508801b001c0518029000e06b41cb8251001a078400d83970256092c056c00700523f2c08240a59b2236241448d6c80cf019c11b40a3821a03d401480a3014a) (q (ReplayFast.packedGroup 6 0x36e00182d281b3000ca6c40d780060aea06ac0031021031e00182cc818b000c16a40b38006064a056c00302c102ae00180c4814b000c37e40a38006159a050c003018d027e00181d0812b000c15740138006004a049c0031d25023600182e4810f000c13a4083800616ca040c00302f101fe0018278809f000c027407d800651e203cc003270501de00192be80d7000c270405b800631ca02cc0030eb5015e0018c7480ab000c3ae4053800609da028c00304e100fe0018e768077000c677403980060e0201ac0031fd900ce0018d3e805b000c18a804e80572ac41c68a0c8053000c3a3816d010500960018150803f008c1634001800600040018029004a3eac00f901d0056355c06c80df1c46371424583768057000c01480251f56007c80e802b007600b424584c11c463e040ac8adb042e3fbc80b8f5307b21b4c146402d800600a401680251f561334225901700631b4c11b402d800600ac01d8029004a3eac00f901d0d5e1b6c2639017272a3e040ac8e23042e3d4c7f783d9051900ae0018029004a3eac00f901d1b8a09d406a8dfb1c4500a600180251f56404c0718dc501ba388c072810c804b001c00180250052355a012c003003e40740158e23004a37140708b3b202500a6001802b1c4600a47a9802d1d9a027480180ad000609241108f79051e0282016c003003e407401481e9057e1b74040402b800600946e280291ea6007c80e80d700ae034c8098d570dbe00ac11082be8057000c00f901d0dbe37147968277006200b415f8227202e3fbc05187c106f20aac8e79003060e0c247eb8371077d009600180250056355c00180291ea63fbc0fc8055049a3de412f8f2d0066405c01a8e23013a400c147830b03a61f3c3e181b31e420bcc4fb900d1cf613bc4f9403580062b740524033800607f445c87c106f2220c43480eb1c4500ae00180250052007c80e802b0d5e1b74001825f202e3fbc3958003202e3fbc7a9824d1ef23cb42ee830d013a00d4801402b800600940148f53000609347bc825f0056404c0018f2d1fde00e401990028073000c04e82bf1c46089c80b85dd0da23dea01ac0031fde00ce01980ab1c4500ce0018f2d1fde07b418589711e420bcc4fb8353110239ea016c003003e40740f481f1057e1b7480b402b8006097c796801f203a09347bc802b1c4600b40198e6b138e403486b8adc8067000c2258441202e2bb4806402d80063cb40f488831fde1f0479082f3036639ec806844106c900ae02c848b264900a6001801f203a20b46ab800700521b7c18080331c46034c6e28ecd000609347bc801f203a20b46ab86df060254cc80b8b6303d20004001801f203a00cc71180531e5a177401581a9027200b418c402b80063fbc395801f203a00cc71181a3005600b62118429201a256c913402b8006014c79688b90f9621743e4878b0f8200b42ee8fef005618ac73d85b5036e03c485e40338006184c49286a704ed00a60018007003e40744168d570c26404c06d8e230baa35a40bf82b9202e3fbc00e830f00ed007e00180292026007c01c8cc7199200cc6e2803501c603847d58d571d9a092407c8221007e016404e8f7928aa021c7f790030cc602442a5814b052e08ec02887db1ea61f449da4035800600cc6e280292026035c7114033800600a4809803904be3eac01a80dd1c4500a600180331aae00a47d580df1b8a03647118035812a066401c4033800600e40148fab003e1a440198f7904ea0a0401a809500b63d4c302806b044a405c0c28fef138e40342ed81dd0fc621c460a83430c4d01ae001805b1ea600d402c80291f5600cc7bc866304ea00e401f869116462bdc2118441202e061480685db03b5016e0018039037600a40198275006a01f401f8cc71992085c1ae943f0a962f5201ac003005200cc7bc8039007e3eac00f8e23012600d47a98217287e05dc2118441202e40342ed93a910e21fa460940358006388c7bc8663003e18143e64033800600d40198f52806b000c01c82531b8a00fc0148fab198e332410b805b06ba50fc2a580d51c462f540774033800600e41298dc500523eac01980d51c4500ce0018029007200cc1bc87e31f560a1c7f7803f003e1a4402c803520060f3415a8185044a4f1201ac003121900ce0018fab0c0a3fbc00f8c79274e400c4868e22805300e4124800300723de40198221042a355c0148f528067000c01280010b4600d40198d56806b000c01c802504be37140488663003e00d47a9860505261f346f48e230fb602743e8900300d6075201ac003007200fc0008007003e1a44a208177098e405c88186668067000c01c8025000e097c6e28cc7199200a40698f531c460144083818f019900a6001801f0072097c1ba80911b89007e0018039005200cc124825f1b8a007c71180d72026000c0f48007057e1b9c0009017098e0b741744033800600e4014801f1c46097c1e7402980063eac0f480291aae3fbc10681f3202e4f347a94029800600d47d5401f800607a40148d570066007c7d54033800600a46ab80331ad201fa019c00304fe00a600181e90072016401f80870052097c7d58079202e112c001803903d200a412f8fab00f200cc80b4079800601e2019c039007e515402c80870a9610ecacc4029800607a401c8cc71992027c0018dc50072023401481e9000e) (ReplayFast.packedGroup 6 0x13647c8041800a04c2012c0250006151c876814f008211d40238003019a0234002804d075e4a843dd88450262030c25186951c4e013e26380f8809b00140994047802208da020c011000600fe11b8027007500960088005000608dc013812d000a04c40128003002208dc08280b1021900960028126803b00741b68002803b425c2fe90930376028402693850a7a010401f801d214a08c430980250051010638680ad0e7100fe84985fd0376020485282b9003d00be01f823680531bac033401d808203642c780290bf213a419e801c805300344158441003a2cda012c68d003d007688d8002800f130407c4003803a00a40038003071a01840ab4003804a00a4017801d024a000c07c80e301ed000e014802f004a0494293857f0132017400380eb0d1a00343808003015203fc063812f09560b2ca9580f10136048a003c029005e0264346800d0e02017400180a9004a00740038153071a04240ab92f320e23eba017c09900ba03fc2578025003a29fc1c6811080530264346800d022a017400180ff095e00943a38ef9100a00bc01c8029008e04f402780d521de29fc6188129022e057c05f883d0329013e04c805d00063be4346800d01fe00bc01484af100a24a4012807b024a042403e402f8d1a0034383870b0006090c1208253049a00bc0d39313009e184c375407d82a204f4a39807d01cd01ee04c805d01fe12bc0018ef9100a24a4012807b01ee022408d8109027a51cc569807d817e374203dc0250b22054a02ec1cd00fa051425b801d0296041c5ae808f0a56056c9274051846603c408082ed1d320a74688403f8d2600140a6402d88a603e2012c0990d1a003401f802501fe073400184af04be0934028807b008e00b409c805d033501ee0128099007e073400180ff095e1a34126825f00a20034070816700bb04f477c80f480a33d6481a4047801a047c0468ef9005100fe07080d701563e5c01f811f01321a34006803f0156038406b8f97004a0734001870b0e0e023409c8ef905ae00bc014403f8132073438d80ab01c2035c7cb80250d1a00343858707007e0eec09d925d05ae00bc049403f80f6007201eca5f21460322012c025039a1c6c06b80ab01323a8464b8c9521ca0ae407c80f100e633ec045805d007a43ba012c09901ae02ac01282b91d41009606b80ab1d420094852801d01320e2435780d704be09841248d8d1d863af444e8e94804b007404c80ab007e0ae4012403f9cfe0bec17c82e11d5638e494e8e9e807729e4015c0050259009e262813f2b4200fc07c802700561a34a5880472b3e4c4c03f803b0dba49ca01dc68d296200fc07c8543082e131401d4047807e03e42a184170d1a1314326803b889a00ec908403f88460a0c013802b0d1a014401f8052804f0a0c262911b00561a3402984c5004e499c02384170865025e07e80f8804f528c07c802b0d1a014402984c5257a02e42c686e3119e0154047850d0a8e1d1c24a849323b6027436e8313019e009c07881490c4627f404b8cf4805706ec34684c5001a0d5c2fd81a4800f001c01540f7800e03da008c0070021008e003802282af001c12c4155800e0ada0a8c0070efd053e003829e812f001c04b414d800e09920a5c0071c7d05260038abc828b001c4a44143800e24c209ec007035d04ee00381ac8273001c0d84137800e06a2099c007173104c60038bf8825f001c52e412d800e2ff2095c00713c504a60038bfe824f001c4f64125800e2982091c0071329047e00383be8237001c5a74117800e2d4a07dc0071465039e0038ac081ab001c55f40bb800e2a72046c007078901f60038c0880c7001c5e1404f8e9608b4078403f85723e0201dc5f90019000e00380030d1a00343868113009e00ec0d8801d007e018c675908d1db1018e00380f100c6192472282111c7900fe0038db1028a537401b403b800e013c346800d0e1a000c089915301a201f40458063007e36c401d8cd119e233dc05d846d071a296a01fd15300fa044c002807b134206f453f89ff007d01ee002838914ad013e34682b901fe003415e82c50c961bc438580e701da43942654003811a1a34001800d0e161c1c8468053009e519403d404f8d1a0034846804e8167163406880b3048d023600380030a9a1a34006870b0e0e03fc83c808d00920014739801d29ae0e24029802f14ad0236346800d0e1603fc04682d7037d023600380030a9a1a3408b8053011a013c73980070006045c3468053011a013c07880f900e61534006870d1f42075c83c87d903c6035407d404f8d1a003438683ef100e1534346800d0e161c1c83c804f005e4222046c68d001a1c2c383864928ca046c03dc07b011a13cc027802f269d023694e936d0119046e07891930e1a046c7d081df01f5046e0038e56822f001c001854d0d1a0034a6b908d1ce5000e07f868d0c96068415c800280b3163c3868058820f001c0e68e3f020e0e345e1411581321a3404140b98ac615d402a408f8172023a086c0c308021a52083c42d013104168a980f8803f001c00f40fd80e603c207cc13b000e2fc207ac029211103c6003911481df048c44340eb800e2d540308a3281cf06e4001819c8113001c52d8061011103960b9805881c70fb417e8f22815f053ca88814919b1000e00180ae81c3000c18840df8006387206ec00305c5)))) (q (q (ReplayFast.packedGroup 5 0x22c03e801f0b2e00bc3548045019a0b640238e29190602340a19416806731b464180d318ed009e001800f801e01e41e8400f801e009c03c80950096007a013c58d0d1a01e41e880950016003c29d80b300a5004600d834b006d0006008802704c200046a440278066009c02d8d4c804f00440138d470086098434685f30d0e08dc35c8d4b00da0704309822f014d010e0088d490086000612f824919aa34840488661000200746a1404380923484685803300061634ad8804d06b60be40218d368093318c63080830006163402a95b10e86142443d806c804f009c0014043910233b2013c5ed004e08dc008802301fe03b4053403181fe027a013c0110dce04146a292bd09660512008c0331a5600c40088d4b00c6351404280df1a921adc11b809900060f5c013800d00ee012431a860d008604c4096836d29ae017c20784fe810b018c6a280310022352c69586e10139018e01880111a9634ac01986c3046e000c1eb80270262128c09640319a8e34ac031868d0061018e02881bb1a8e34ac6a486c9046e018c3c98003001a17ec3758613037d018e078800300a207240dd8d2b1a8e352436482370dd6093c0df4043845259b4078401180861b6c11b80111a55010e6958d450086181c36c80df000601dc0df405b85f6342a02bc04f046d0006000818a808f00040aa40418002052201ac00129b900ae0008a7e804b0004521401b8002054a008c00105660ab407d4005871200d2000c0050262011c00885890006010429d8027020a1a3406883570dc6013439f849d02ca0e34058918900021ea43d6801b00ae016c42b859308c2018c08189728037000c020853b020a162c99480b500360212008c003008214ec0088237004e34c40d18024802b006c9cb8014804b000c01280050056047405d4085800601042c5853b2666043c042840e80a74cfc99480528083011c0018025000a0414068804d02ca0104058928d022d02860138236813b1b0411b409b8d1a08da04cc04f0005021e0438236812f0ae411b406d80da00ca02fc58500bd0036346800c812b108c2044093887e03e2045c44101f1022621a80f8810f192407c40818c6e03e203fc64301f101f621e80f880f7106407c4063825600144cc4061848a04c201bc037024d01761378132809b09b4031403f861e05048d840258006004401f800300c2007c01280f10082454c06180b1054e0172012c061004a013411b80d122a61a341ab82b9012a0c4c00680df0e8605cc0e38635054a1c4c459946b0dd6021c6e486aa80cf03fc08540618082009406180b1009a08dca7c80f1054e439c02ec4a3012e03e4074917d093d) (q (ReplayFast.packedGroup 4 0x1d94006400f80ee1c1c040809e801b006c00180a10b2e00fc047809b00860034028858d008a15c43a280ff00c200ec012849f1086212402d882f0f7e00ac8aa91e50a7607ac0ae80f1001e009c04b9543081e00a405780a3029e372464781ca804b000c050803b0186009201fc003014200ec01f8037009a02dc0608121029d013602b800300c2028401d80ff093e013402dc8410c5e255c380800c80af000c01f803700c2028401d84a300ae021cad09193019a0b64148808d1c4d00fe0018051000603fc01f804d809600aa01fc0710006028401d841500c202f4419803f0ec203bc02e4001869601bc0004015802a0132029c6af014d01460828236801b003411b404f81b60132024c0c50099011e079804c808b0134068823680870d5c11b404186a60292009c013009900e6ad8804c80671d1c026402f82da0132013c635046d007e01c804c803b1174026400b87760132004c043004e000c0498089011601f400e80450012002c698804f014e08dc00385970b4204dc354802f2b62010400f90270d8a40a200fc191023e148c190822e801701142fa80270006013c05380ff01da007a004c5710ac2015426b80270006013c02280070116099c9fc80090016032c01786a90065011600e80270116024c02840438006009c003804f0112) (ReplayFast.packedGroup 3 0x1c2c3838030800300dc00080030b2e00a42c68033004a151495e908f01fe04dc01c811900b200bc2f986870e0e044c0ce8005002a002c0088191001a15ea008d51b009e095406e400d8ade1204996400b805e00cc00f801d008e0764024400581fe163401981190e0e00e42f9809f211e04dc01792bd0a8a019c005813501e20034009806f0042087c00b821c8003000c00080f1004a00dc07f80610b1a012c95e80670056002401a811300ba01042c2838902c60b0c0354001804a004401b8003257a07a4000801700090036029800c8087080c006403fa1960032014c2b30019009e310800c8047008c0064025811e))) (q (ReplayFast.packedGroup 2 0x240d1833f00c200ac0a7800d000e002c002803b232601a41b390cc801b009c039852907ee592401f804305fe20cc3ea8212800b0014005c00f00fe02040724005800a00b2000c0370002186c001802301fe15142c692bd00960024015800b000a00b4034802b00c246a401e400ba4160182002d04700f6) (q (ReplayFast.packedGroup 1 0x16340028001000e01543a2802300ca0062003c0ff0006001400086870a8e008c03a8146800b009400180f10002151c014858d2c0a4af484780ff093a) (ReplayFast.packedGroup 0 0xd80ff0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34575 : (runProg 6 (evenMask 217) (s34575,get4 s34575 0) p34575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z7771,(R u1 Z3 1)⟩,⟨Z1001,Z5047,Z1001,Z1001⟩,⟨Z1755,Z5775,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z7108 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z187,Z3817,Z187,Z187⟩,⟨Z1152,(R Z5183 u78 78),Z1152,Z1152⟩,⟨Z2023,Z6148,Z2023,Z2023⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7296 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z459,Z4238,Z459,Z459⟩,⟨(R u26 Z1328 26),Z5368,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u43 Z2218 43),(R Z6773 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,Z7430,Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4708 u63 63) u127 127),Z724,Z724⟩,⟨Z1516,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1516,Z1516⟩,⟨(R u45 Z2331 45),Z6906,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7610,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7797,(R u65 Z31 65)⟩,⟨Z1027,(R Z5078 u78 78),Z1027,Z1027⟩,⟨Z1833,(R (R Z5806 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2647,Z7140,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R Z5230 u87 87),Z1168,Z1168⟩,⟨Z2051,Z6314,Z2051,Z2051⟩,⟨Z2819,(R (R Z7333 u16 16) u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1404,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z6808 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3047 u127 127),(R Z7449 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z809,(R (R (R Z4920 u63 63) u78 78) u127 127),Z809,Z809⟩,⟨Z1575,(R Z5684 u102 102),Z1575,Z1575⟩,⟨Z2476,Z6962,Z2476,Z2476⟩,⟨Z3434,(R Z7650 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1076 86),(R (R Z5112 u78 78) u87 87),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1876,(R (R Z5842 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2667,(R Z7180 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z309 8),(R Z4122 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨Z2080,(R Z6552 u92 92),Z2080,Z2080⟩,⟨(R u64 Z2849 64),(R (R Z7357 u16 16) u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4550 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1425 26),(R Z5533 u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2272 107),(R Z6840 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3125 45),(R Z7512 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4971 u87 87) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1621 u127 127),Z5713,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2511 113),Z7003,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7685,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1134 86),(R Z5152 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1949,(R Z5990 u92 92),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7238 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4176 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1312 26),(R (R Z5306 u63 63) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2175,(R Z6738 u92 92),Z2175,Z2175⟩,⟨Z2878,Z7398,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z625 45),(R Z4628 u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1477,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1477,Z1477⟩,⟨(R u109 Z2314 109),Z6860,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7583,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z5013 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1659,(R (R Z5749 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z7071,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3525,Z7725,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3604,Z7776,(R u65 Z19 65)⟩,⟨Z1005,(R Z5061 u78 78),Z1005,Z1005⟩,⟨(R Z1778 u102 102),(R (R Z5782 u63 63) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2603 113),Z7119,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z3823,Z191,Z191⟩,⟨Z1156,(R (R (R Z5189 u63 63) u78 78) u127 127),Z1156,Z1156⟩,⟨Z2029,Z6190,Z2029,Z2029⟩,⟨(R u126 Z2771 126),(R Z7301 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u26 Z478 26),Z4268,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1362,Z5376,Z1362,Z1362⟩,⟨(R u107 Z2226 107),Z6782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2978 126),Z7435,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4720 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1520 26),Z5653,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2338 45),(R Z6920 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R Z7633 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7812,(R u1 Z36 1)⟩,⟨(R Z1036 u92 92),(R Z5083 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1853,(R (R Z5815 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2651,Z7149,Z2651,Z2651⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z247,Z247⟩,⟨(R u8 Z1209 8),Z5248,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2056 8),Z6366,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7340 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4492,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1410 u92 92),(R (R Z5407 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),Z6815,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,Z7455,Z3067,Z3067⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4936 u63 63) u127 127),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1583,Z5693,Z1583,Z1583⟩,⟨(R Z2485 u128 128),(R Z6982 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3451,Z7655,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1122 86),(R Z5129 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1881,Z5853,Z1881,Z1881⟩,⟨Z2671,(R Z7186 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4136 u78 78) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1280,Z5279,Z1280,Z1280⟩,⟨(R Z2096 u102 102),Z6588,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2853,(R Z7364 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z592,Z4568,Z592,Z592⟩,⟨(R u26 Z1429 26),(R Z5537 u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2276 107),(R Z6844 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3150 109),(R Z7526 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u86 Z922 86),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1625,(R (R Z5724 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2515 113),Z7016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7692 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u86 Z1138 86),(R Z5161 u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1959,Z6006,Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z7243,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z376 8),(R (R (R Z4187 u63 63) u78 78) u127 127),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u26 Z1316 26),(R Z5330 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2195,Z6745,Z2195,Z2195⟩,⟨(R Z2887 u128 128),Z7402,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4648 u63 63) u102 102) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1493,(R (R Z5563 u87 87) u102 102),Z1493,Z1493⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3284 64),(R Z7591 u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z989,Z5017,Z989,Z989⟩,⟨(R (R Z1676 u92 92) u128 128),Z5755,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),Z7078,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3555,(R Z7734 u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3612,Z7782,(R u65 Z23 65)⟩,⟨Z1009,(R Z5066 u78 78),Z1009,Z1009⟩,⟨(R Z1782 u102 102),(R Z5789 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2613 113),(R Z7129 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z5199,Z1160,Z1160⟩,⟨Z2041,(R Z6236 u16 16),Z2041,Z2041⟩,⟨Z2787,(R Z7311 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),Z4297,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R (R Z5381 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2230 107),Z6788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2989 126),Z7439,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z756,(R Z4909 u78 78),Z756,Z756⟩,⟨(R (R Z1543 u22 22) u62 62),(R Z5664 u102 102),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6924 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3378,Z7640,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7837,(R u1 Z41 1)⟩,⟨(R Z1040 u92 92),(R (R Z5104 u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1862,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1862,Z1862⟩,⟨Z2659,Z7163,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z262 8),Z4084,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1220 8),Z5258,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,Z6458,Z2061,Z2061⟩,⟨Z2841,(R Z7345 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z554 107),Z4516,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1415 26),(R (R Z5414 u63 63) u127 127),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2248 43),Z6823,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3092,Z7459,Z3092,Z3092⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4943,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1594 u63 63),(R (R Z5701 u63 63) u127 127),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2495 49),(R Z6994 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3456,Z7673,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u86 Z1126 86),(R Z5138 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1886,(R (R Z5861 u63 63) u127 127),Z1886,Z1886⟩,⟨Z2675,Z7193,Z2675,Z2675⟩⟩,⟨⟨(R Z352 u87 87),(R Z4152 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1302 u90 90),(R Z5289 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),Z6714,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u64 Z2857 64),(R Z7368 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z609,(R Z4592 u102 102),Z609,Z609⟩,⟨Z1438,(R Z5544 u87 87),Z1438,Z1438⟩,⟨(R u45 Z2299 45),Z6849,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3201 126),Z7534,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z941,(R (R Z5001 u63 63) u127 127),Z941,Z941⟩,⟨(R u64 Z1634 64),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),(R Z7037 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3501,Z7698,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3793,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1143 86),(R (R Z5167 u78 78) u102 102),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1967,(R Z6040 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z7251 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨(R u26 Z1320 26),(R Z5336 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,Z6757,Z2202,Z2202⟩,⟨(R Z2892 u128 128),Z7412,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4680,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,(R Z5569 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z6888,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨Z993,(R (R Z5028 u63 63) u127 127),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5760 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,(R Z7738 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7788,(R u65 Z27 65)⟩,⟨Z1019,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1019,Z1019⟩,⟨(R u107 Z1818 107),(R (R (R Z5795 u63 63) u102 102) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z7134 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,Z5205,Z1164,Z1164⟩,⟨Z2047,(R Z6264 u16 16),Z2047,Z2047⟩,⟨(R Z2811 u63 63),(R Z7327 u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4312 u63 63) u127 127),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1399,Z5386,Z1399,Z1399⟩,⟨(R u107 Z2236 107),Z6798,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R Z7444 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z772,(R Z4914 u78 78),Z772,Z772⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (R Z5671 u63 63) u127 127),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6937,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,(R Z7646 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1064 u22 22),(R (R Z5108 u78 78) u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1869,(R Z5832 u102 102),Z1869,Z1869⟩,⟨Z2663,(R Z7176 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z304 8),Z4100,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u86 Z1240 86),Z5265,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2065 8),Z6498,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u64 Z2845 64),(R (R Z7353 u16 16) u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨Z1419,(R Z5527 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2252 43),Z6830,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3102 u92 92),Z7492,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4948,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R Z5709 u102 102),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R Z6998 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1130 86),(R Z5148 u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R u45 Z1892 45),(R (R Z5870 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2679,Z7206,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z359 8),(R Z4166 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1308 26),Z5298,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6725,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R Z7388 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z616 u92 92),Z4608,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1470,(R Z5548 u87 87),Z1470,Z1470⟩,⟨(R u45 Z2310 45),Z6853,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7568 u92 92),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z960,Z5007,Z960,Z960⟩,⟨(R u64 Z1643 64),Z5740,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2524 49),(R Z7060 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,Z7703,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z175,Z3810,Z175,Z175⟩,⟨(R u86 Z1147 86),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2017,(R Z6108 u16 16),Z2017,Z2017⟩,⟨Z2734,Z7260,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4230,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),(R (R Z5362 u63 63) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2212 43),(R Z6767 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),Z7423,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4692 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1510,(R Z5574 u87 87),Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z6896,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩,⟨⟨Z997,(R (R Z5041 u63 63) u127 127),Z997,Z997⟩,⟨Z1743,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1743,Z1743⟩,⟨(R u113 Z2556 113),Z7102,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,(R Z7759 u92 92),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7772,(R u1 Z8 1)⟩,⟨Z1002,(R (R Z5050 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1756,(R (R Z5778 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z7109,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3818,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1153,(R Z5184 u78 78),Z1153,Z1153⟩,⟨Z2025,Z6158,Z2025,Z2025⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R Z7297 u16 16) u92 92),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u26 Z471 26),Z4240,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1330 26),(R (R Z5372 u63 63) u127 127),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2222 43),(R Z6774 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2962 26),Z7431,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4717 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,(R Z5581 u87 87),Z1517,Z1517⟩,⟨(R u45 Z2333 45),Z6908,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,Z7623,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7798,(R u65 Z32 65)⟩,⟨Z1028,(R Z5079 u78 78),Z1028,Z1028⟩,⟨Z1837,Z5807,Z1837,Z1837⟩,⟨Z2648,Z7141,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3887,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,(R Z5231 u87 87),Z1201,Z1201⟩,⟨(R u8 Z2053 8),Z6320,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2834 u127 127),(R Z7334 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4476,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),Z5397,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),Z6809,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,(R Z7451 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z810,Z4921,Z810,Z810⟩,⟨Z1577,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1577,Z1577⟩,⟨Z2479,Z6965,Z2479,Z2479⟩,⟨Z3436,Z7652,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1077 86),(R (R (R (R Z5114 u63 63) u78 78) u87 87) u127 127),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1877,(R (R Z5846 u63 63) u127 127),Z1877,Z1877⟩,⟨Z2668,(R Z7181 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z310 8),(R Z4124 u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1255 26),Z5273,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2081,Z6582,Z2081,Z2081⟩,⟨Z2850,(R (R Z7358 u16 16) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z589,(R (R Z4552 u63 63) u127 127),Z589,Z589⟩,⟨(R u26 Z1426 26),(R (R Z5534 u87 87) u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2273 107),(R Z6841 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7514,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z883,(R Z4972 u87 87),Z883,Z883⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5716 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),Z7004,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,(R Z7688 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1135 86),(R Z5153 u78 78),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1950,(R Z5992 u92 92),Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z7239,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4180 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1313 26),Z5307,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2176,Z6739,Z2176,Z2176⟩,⟨Z2879,Z7399,Z2879,Z2879⟩⟩,⟨⟨(R u45 Z627 45),(R Z4632 u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1487,(R (R Z5559 u87 87) u102 102),Z1487,Z1487⟩,⟨(R u109 Z2315 109),Z6863,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3281 64),Z7584,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z985 u87 87),Z5014,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1665,(R (R Z5751 u63 63) u127 127),Z1665,Z1665⟩,⟨(R u49 Z2529 49),(R Z7072 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,Z7728,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3608,Z7777,(R u65 Z20 65)⟩,⟨Z1006,(R Z5062 u78 78),Z1006,Z1006⟩,⟨(R Z1779 u102 102),Z5783,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2604 113),Z7124,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3825,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1157,(R (R (R Z5191 u63 63) u78 78) u127 127),Z1157,Z1157⟩,⟨Z2032,(R Z6194 u92 92),Z2032,Z2032⟩,⟨(R u86 Z2773 86),(R Z7302 u16 16),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z489,Z4276,Z489,Z489⟩,⟨Z1365,Z5377,Z1365,Z1365⟩,⟨(R u107 Z2227 107),(R Z6783 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2983 126),Z7436,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z750,(R (R Z4728 u63 63) u127 127),Z750,Z750⟩,⟨Z1522,Z5658,Z1522,Z1522⟩,⟨(R u109 Z2356 109),(R Z6921 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,Z7815,(R u1 Z37 1)⟩,⟨(R Z1037 u92 92),(R Z5084 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1856,(R Z5819 u102 102),Z1856,Z1856⟩,⟨Z2652,Z7152,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z249 8),Z4056,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨(R u8 Z2058 8),Z6428,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7341 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4496,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1411 u92 92),Z5408,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6819 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3070 64),Z7456,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4938 u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1584,Z5695,Z1584,Z1584⟩,⟨(R Z2486 u128 128),Z6990,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3452,Z7656,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1123 86),(R Z5133 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1882,Z5854,Z1882,Z1882⟩,⟨Z2672,Z7190,Z2672,Z2672⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4142 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1292,Z5281,Z1292,Z1292⟩,⟨(R (R Z2097 u72 72) u102 102),Z6590,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u64 Z2854 64),(R Z7365 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z596,Z4576,Z596,Z596⟩,⟨Z1430,(R Z5539 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z6845 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z7531,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u86 Z928 86),Z4992,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u64 Z1629 64),(R Z5727 u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2516 113),Z7023,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R Z7693 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3764,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u86 Z1139 86),(R Z5162 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1961,Z6008,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4188 u63 63) u78 78) u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1317 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R Z6748 u16 16),Z2197,Z2197⟩,⟨(R Z2888 u128 128),Z7403,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4656,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1495,(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),Z1495,Z1495⟩,⟨(R u109 Z2320 109),Z6872,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3286 u62 62) u63 63) 64),(R Z7592 u92 92),(R u64 (R (R Z3286 u62 62) u63 63) 64),(R u64 (R (R Z3286 u62 62) u63 63) 64)⟩⟩,⟨⟨Z990,Z5018,Z990,Z990⟩,⟨(R (R Z1677 u92 92) u128 128),Z5756,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R Z7085 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3557,(R Z7735 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7783,(R u65 Z24 65)⟩,⟨Z1015,(R Z5068 u78 78),Z1015,Z1015⟩,⟨Z1784,(R Z5791 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7131 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5202,Z1161,Z1161⟩,⟨Z2043,(R Z6252 u16 16),Z2043,Z2043⟩,⟨Z2797,(R Z7317 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4298,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1385,(R Z5382 u102 102),Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2996 u90 90),Z7440,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z758,(R Z4910 u78 78),Z758,Z758⟩,⟨(R u86 Z1547 86),Z5666,(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3392,Z7641,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,Z7843,(R u1 Z42 1)⟩,⟨(R Z1041 u92 92),(R (R Z5105 u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1863,(R Z5828 u102 102),Z1863,Z1863⟩,⟨Z2660,(R Z7173 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z272 u22 22),Z4088,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u8 Z1221 8),Z5262,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),Z6474,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u64 Z2842 64),(R Z7347 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4518,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1416 26),(R (R Z5416 u63 63) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2249 43),Z6824,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3099 u128 128),Z7474,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4944 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1598 u63 63),(R (R Z5704 u63 63) u127 127),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u49 Z2496 49),(R Z6995 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3458,Z7674,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1127 86),(R Z5143 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1887,Z5863,Z1887,Z1887⟩,⟨Z2676,Z7194,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z354 8),(R Z4156 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1304 u90 90),(R (R (R Z5291 u63 63) u102 102) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6715 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u64 Z2858 64),(R Z7372 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4596,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(R Z5545 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z6850,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3202 126),Z7535,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z957,Z5002,Z957,Z957⟩,⟨Z1636,Z5732,Z1636,Z1636⟩,⟨(R u113 Z2521 113),Z7045,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3794,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1144 86),(R (R Z5168 u78 78) u102 102),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1969,Z6065,Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R Z7255 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1321 26),(R Z5337 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,Z6758,Z2203,Z2203⟩,⟨Z2893,(R Z7413 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4689 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z6891 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩,⟨⟨Z994,(R Z5033 u102 102),Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5763 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7097 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3569,(R Z7739 u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7789,(R u65 Z28 65)⟩,⟨Z1021,(R (R Z5074 u78 78) u87 87),Z1021,Z1021⟩,⟨(R u107 Z1819 107),Z5796,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7137,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R (R Z5207 u63 63) u127 127),Z1165,Z1165⟩,⟨Z2048,Z6304,Z2048,Z2048⟩,⟨(R Z2812 u63 63),(R Z7328 u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z512,(R Z4376 u87 87),Z512,Z512⟩,⟨Z1400,(R (R Z5389 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u107 Z2237 107),Z6800,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),(R Z7445 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z773,(R Z4915 u78 78),Z773,Z773⟩,⟨Z1572,Z5677,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6944,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3399,(R Z7647 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1065 u22 22),(R (R Z5109 u78 78) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1873,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1873,Z1873⟩,⟨Z2664,(R Z7177 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z306 8),Z4104,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u86 Z1242 86),(R (R Z5267 u63 63) u127 127),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u8 Z2067 8),Z6504,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2846,(R (R Z7354 u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z579,Z4542,Z579,Z579⟩,⟨Z1421,(R Z5529 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z6833,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7502 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4949,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,Z5710,Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z6999 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,Z7679,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1131 86),(R (R Z5149 u78 78) u102 102),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u109 Z1930 109),Z5953,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,Z7227,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z360 8),(R Z4168 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1309 26),Z5300,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6731,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R Z7389 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4620 u63 63) u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1471,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2311 45),Z6856,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7569,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z971,Z5009,Z971,Z971⟩,⟨(R Z1646 u16 16),(R (R Z5742 u63 63) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2525 49),(R Z7062 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3521,Z7708,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z176,Z3811,Z176,Z176⟩,⟨Z1149,(R Z5178 u78 78),Z1149,Z1149⟩,⟨Z2018,(R Z6130 u92 92),Z2018,Z2018⟩,⟨(R (R Z2756 u22 22) u62 62),Z7261,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1325 26),Z5363,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2213 43),(R (R Z6769 u16 16) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),(R Z7424 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4696,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1513,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1513,Z1513⟩,⟨(R u109 Z2328 109),Z6898,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3322,Z7602,Z3322,Z3322⟩⟩,⟨⟨Z998,Z5042,Z998,Z998⟩,⟨Z1744,Z5771,Z1744,Z1744⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,(R Z7764 u92 92),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7773,(R u1 Z12 1)⟩,⟨Z1003,(R (R Z5053 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1771,Z5779,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7112,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3820,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1154,Z1154⟩,⟨Z2026,(R Z6170 u16 16),Z2026,Z2026⟩,⟨(R u126 Z2762 126),(R Z7298 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z472,(R (R Z4250 u63 63) u127 127),Z472,Z472⟩,⟨(R u26 Z1333 26),Z5373,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2223 43),Z6779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2966 26),Z7432,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4718 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z6911,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z7625,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7803,(R u65 Z34 65)⟩,⟨Z1031,(R (R Z5080 u78 78) u102 102),Z1031,Z1031⟩,⟨Z1849,(R (R Z5810 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2649,Z7142,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z239 65),Z3889,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1206,(R Z5232 u87 87),Z1206,Z1206⟩,⟨Z2054,Z6332,Z2054,Z2054⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7338 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4480,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1408 u92 92),Z5403,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,Z6810,Z2242,Z2242⟩,⟨(R u64 Z3063 64),Z7453,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z813,Z4925,Z813,Z813⟩,⟨Z1578,Z5690,Z1578,Z1578⟩,⟨(R Z2482 u128 128),(R Z6972 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3437,Z7653,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1078 86),(R Z5127 u78 78),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1879,(R (R Z5849 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2669,(R Z7183 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z320,(R Z4128 u78 78),Z320,Z320⟩,⟨(R u26 Z1260 26),Z5274,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2083,Z6584,Z2083,Z2083⟩,⟨(R u64 Z2851 64),(R (R Z7360 u16 16) u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4556,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1427 26),(R Z5535 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2274 107),(R Z6842 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7522 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4975 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5718,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),Z7005,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,(R Z7689 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1136 86),(R Z5154 u78 78),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1955,Z5994,Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z7240,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (R Z4185 u63 63) u78 78) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1314 26),(R (R Z5309 u63 63) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,⟨Z2882,Z7400,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4645 u63 63) u102 102) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1488,(R (R Z5561 u87 87) u102 102),Z1488,Z1488⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3282 64),Z7586,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z986,Z5015,Z986,Z986⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5753 u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),Z7073,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,Z7730,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7778,(R u65 Z21 65)⟩,⟨Z1007,(R Z5063 u78 78),Z1007,Z1007⟩,⟨(R Z1780 u102 102),(R (R Z5785 u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2605 113),Z7126,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3830,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1158,(R Z5194 u87 87),Z1158,Z1158⟩,⟨Z2035,Z6198,Z2035,Z2035⟩,⟨(R u126 (R u86 Z2775 86) 126),(R Z7305 u16 16),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z500,Z4280,Z500,Z500⟩,⟨Z1381,Z5378,Z1381,Z1381⟩,⟨(R u107 Z2228 107),Z6784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z2984 126),Z7437,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z752,(R Z4904 u78 78),Z752,Z752⟩,⟨(R u26 Z1525 26),Z5660,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6922 u16 16) u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7833,(R u1 Z38 1)⟩,⟨Z1038,(R (R (R Z5087 u63 63) u78 78) u127 127),Z1038,Z1038⟩,⟨Z1858,(R Z5820 u102 102),Z1858,Z1858⟩,⟨Z2653,Z7159,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z251 8),Z4076,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u8 Z1211 8),Z5255,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),(R Z6454 u92 92),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7343 u16 16) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4510 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R (R Z5411 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z6820,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3076,Z7457,Z3076,Z3076⟩⟩,⟨⟨(R Z826 u78 78),Z4940,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1586,(R (R Z5697 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u49 Z2490 49),(R Z6992 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,Z7657,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1124 86),(R Z5135 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1884,(R (R Z5856 u63 63) u127 127),Z1884,Z1884⟩,⟨Z2673,Z7191,Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4144 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1293,Z5282,Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u102 102),Z6664,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u64 Z2855 64),(R Z7366 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z602,(R (R Z4586 u63 63) u127 127),Z602,Z602⟩,⟨Z1432,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2278 107),(R Z6846 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3189 126),Z7532,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4997,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1630,(R Z5728 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z7024,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z7695 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3765,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u86 Z1140 86),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z7248 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4200 u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1318 26),(R Z5334 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R Z6754 u92 92),Z2200,Z2200⟩,⟨(R Z2890 u128 128),Z7405,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4672 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1497,(R Z5566 u87 87),Z1497,Z1497⟩,⟨(R u109 Z2321 109),(R Z6885 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3287 u62 62) u63 63) 64),(R Z7593 u92 92),(R u64 (R (R Z3287 u62 62) u63 63) 64),(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩,⟨⟨Z991,(R (R Z5020 u63 63) u127 127),Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5757,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),Z7086,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3563,(R Z7736 u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7784,(R u65 Z25 65)⟩,⟨Z1016,(R Z5069 u78 78),Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R Z5792 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z7132 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1162,Z5203,Z1162,Z1162⟩,⟨Z2044,(R (R Z6254 u16 16) u92 92),Z2044,Z2044⟩,⟨(R Z2809 u63 63),(R (R Z7322 u16 16) u92 92),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4299,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1397,Z5384,Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z6796 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),Z7441,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z764,(R Z4911 u78 78),Z764,Z764⟩,⟨(R u126 Z1549 126),Z5667,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6935,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3393,(R Z7643 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z5106 u78 78) u87 87),Z1042,Z1042⟩,⟨Z1864,(R Z5829 u102 102),Z1864,Z1864⟩,⟨Z2661,(R Z7174 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4092 u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1223 u22 22),Z5263,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2063,Z6476,Z2063,Z2063⟩,⟨Z2843,(R Z7349 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),(R Z4524 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1417 26),(R Z5521 u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2250 43),Z6826,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7477,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,(R (R Z5706 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u49 Z2497 49),(R Z6996 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,Z7675,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1128 86),(R Z5145 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1888,(R (R Z5865 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2677,Z7196,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4158 u78 78) u102 102),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1305 u90 90),Z5292,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R Z7375 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z614 u92 92),Z4600,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1467,(R Z5546 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z6851,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3203 126),Z7536,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z958,(R Z5004 u102 102),Z958,Z958⟩,⟨(R u64 Z1638 64),(R (R Z5737 u63 63) u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R Z7056 u16 16),Z2522,Z2522⟩,⟨Z3515,Z7700,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3795,Z161,Z161⟩,⟨(R u86 Z1145 86),(R (R Z5169 u78 78) u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1996,Z6067,Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7257,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1322 26),(R (R (R Z5339 u63 63) u87 87) u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,Z6759,Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z688,(R (R Z4690 u63 63) u127 127),Z688,Z688⟩,⟨Z1507,(R Z5572 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z6892,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨Z995,(R (R (R Z5035 u63 63) u102 102) u127 127),Z995,Z995⟩,⟨Z1731,(R Z5764 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3570,(R Z7746 u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7791,(R u65 Z29 65)⟩,⟨Z1022,(R Z5076 u78 78),Z1022,Z1022⟩,⟨(R u107 Z1827 107),Z5798,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,Z7138,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1166,(R Z5225 u87 87),Z1166,Z1166⟩,⟨Z2049,Z6306,Z2049,Z2049⟩,⟨(R Z2813 u63 63),(R Z7329 u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4400 u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1401,(R Z5392 u102 102),Z1401,Z1401⟩,⟨(R u107 Z2238 107),Z6801,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7447 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z775,(R Z4916 u78 78),Z775,Z775⟩,⟨Z1573,(R (R Z5679 u63 63) u127 127),Z1573,Z1573⟩,⟨Z2435,Z6950,Z2435,Z2435⟩,⟨Z3432,(R Z7648 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1067 u22 22),(R (R Z5110 u78 78) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1874,(R (R (R Z5836 u63 63) u102 102) u127 127),Z1874,Z1874⟩,⟨Z2665,(R (R Z7178 u16 16) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z307 8),Z4108,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1245,Z5270,Z1245,Z1245⟩,⟨(R u8 Z2068 8),(R Z6534 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2847,(R (R Z7355 u16 16) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z586 u16 16),Z4544,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2270 107),Z6837,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7503,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4951 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1619 u87 87),Z5711,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2508 113),Z7001,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7682,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1132 86),(R Z5150 u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u109 Z1936 109),Z5982,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z7228 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z363 8),(R Z4170 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1310 26),(R (R Z5302 u63 63) u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,(R Z7390 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z618,(R Z4624 u102 102),Z618,Z618⟩,⟨Z1472,(R Z5553 u87 87),Z1472,Z1472⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7576,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z982,(R (R Z5011 u63 63) u127 127),Z982,Z982⟩,⟨Z1653,Z5743,Z1653,Z1653⟩,⟨(R u49 Z2526 49),Z7069,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3522,Z7710,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z1150,(R Z5179 u78 78),Z1150,Z1150⟩,⟨Z2020,(R Z6132 u92 92),Z2020,Z2020⟩,⟨(R Z2757 u22 22),Z7263,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z4234,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1326 26),Z5364,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2214 43),(R Z6770 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2937 113),Z7425,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4700,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1514,(R Z5577 u87 87),Z1514,Z1514⟩,⟨Z2329,(R Z6901 u16 16),Z2329,Z2329⟩,⟨Z3326,Z7607,Z3326,Z3326⟩⟩,⟨⟨Z999,Z5044,Z999,Z999⟩,⟨Z1753,(R (R Z5773 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z7105,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3578,Z7769,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3598,Z7774,(R u1 Z18 1)⟩,⟨Z1004,(R (R Z5055 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1772,Z5780,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z7118 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3822,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,(R Z5187 u78 78),Z1155,Z1155⟩,⟨Z2028,Z6174,Z2028,Z2028⟩,⟨(R u126 (R u86 Z2769 86) 126),(R Z7299 u16 16),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4252 u63 63) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,(R Z5374 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z6781,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2973 126),(R Z7434 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4719 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1519,Z1519⟩,⟨(R u45 Z2336 45),Z6915,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3339,Z7630,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7809,Z35⟩,⟨Z1034,(R Z5082 u78 78),Z1034,Z1034⟩,⟨Z1850,(R (R Z5813 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2650,Z7146,Z2650,Z2650⟩⟩,⟨⟨Z244,Z3892,Z244,Z244⟩,⟨(R u8 Z1207 8),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2055,(R Z6364 u92 92),Z2055,Z2055⟩,⟨(R Z2836 u87 87),(R Z7339 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4484 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1409 u92 92),Z5404,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),Z6812,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3065 64),Z7454,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z822,Z4931,Z822,Z822⟩,⟨Z1580,(R (R Z5692 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2484 u128 128),Z6973,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3439,Z7654,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1094 u87 87),(R Z5128 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1880,(R (R Z5851 u63 63) u127 127),Z1880,Z1880⟩,⟨Z2670,(R Z7184 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4134 u78 78) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1270,(R (R Z5276 u63 63) u127 127),Z1270,Z1270⟩,⟨Z2092,Z6586,Z2092,Z2092⟩,⟨Z2852,(R Z7363 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z591 u16 16),(R Z4560 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5536 u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2275 107),(R Z6843 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7523 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u86 Z921 86),(R Z4976 u87 87),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5719,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),Z7006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3493,(R Z7691 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1137 86),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1956,Z5996,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z7242,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z4186 u63 63) u78 78) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1315 26),(R (R Z5311 u63 63) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,Z6742,Z2178,Z2178⟩,⟨Z2885,(R Z7401 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4647 u63 63) u102 102) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,(R (R Z5562 u87 87) u102 102),Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z6870,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3283 64),(R Z7588 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z988 u87 87),Z5016,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5754,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),Z7076,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,(R Z7733 u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,Z7779,(R u65 Z22 65)⟩,⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨Z1781,(R (R Z5787 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R Z7128 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1159,Z5197,Z1159,Z1159⟩,⟨Z2038,Z6202,Z2038,Z2038⟩,⟨(R u126 (R u86 Z2778 86) 126),(R Z7307 u16 16),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4296,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1382,Z5379,Z1382,Z1382⟩,⟨(R u107 Z2229 107),Z6787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2986,Z7438,Z2986,Z2986⟩⟩,⟨⟨Z755,(R Z4905 u78 78),Z755,Z755⟩,⟨(R u26 Z1531 26),(R (R Z5662 u63 63) u127 127),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6923 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,Z7834,(R u1 Z39 1)⟩,⟨(R Z1039 u92 92),(R (R Z5103 u78 78) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1859,Z1859⟩,⟨Z2654,Z7160,Z2654,Z2654⟩⟩,⟨⟨(R u8 Z258 8),Z4080,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1218 8),(R (R Z5257 u63 63) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2060,(R Z6456 u92 92),Z2060,Z2060⟩,⟨Z2840,(R Z7344 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4512 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1414 26),Z5412,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2247 43),Z6821,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3080,Z7458,Z3080,Z3080⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4942,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1589,Z5699,Z1589,Z1589⟩,⟨(R u49 Z2491 49),(R Z6993 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,Z7665,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u86 Z1125 86),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1885,(R (R Z5859 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2674,(R Z7192 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4148 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1301 u90 90),(R (R Z5284 u63 63) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6713,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2856,(R Z7367 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z604,(R (R Z4588 u63 63) u127 127),Z604,Z604⟩,⟨Z1433,(R (R Z5543 u87 87) u102 102),Z1433,Z1433⟩,⟨Z2294,Z6848,Z2294,Z2294⟩,⟨(R u126 Z3191 126),Z7533,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z936,Z4999,Z936,Z936⟩,⟨(R u64 Z1632 64),(R Z5729 u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2518 113),Z7027,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7697,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3767,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u86 Z1142 86),(R (R Z5165 u78 78) u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1965,(R Z6037 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7249 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4206,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1319 26),(R Z5335 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,Z6755,Z2201,Z2201⟩,⟨(R Z2891 u128 128),Z7406,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4676,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1498,(R Z5568 u87 87),Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R Z3290 u62 62) 64),(R Z7595 u92 92),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z992,Z5023,Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z7087,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,(R Z7737 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7787,(R u65 Z26 65)⟩,⟨Z1018,(R Z5070 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1815 107),(R Z5793 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7133 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1163,Z5204,Z1163,Z1163⟩,⟨Z2046,(R (R Z6256 u16 16) u92 92),Z2046,Z2046⟩,⟨Z2810,(R Z7323 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4300,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1398,Z5385,Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z6797,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7442,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z767,(R Z4912 u78 78),Z767,Z767⟩,⟨(R u126 (R u86 Z1554 86) 126),Z5669,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6936 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3394,(R Z7644 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1063 u22 22),(R (R (R Z5107 u78 78) u87 87) u102 102),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1866,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1866,Z1866⟩,⟨Z2662,(R Z7175 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R u86 Z1238 86),Z5264,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u8 Z2064 8),(R Z6496 u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2844,(R Z7351 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),Z4532,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,(R Z5522 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2251 43),(R Z6829 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7484,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4947,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5708,Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z6997 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7676,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1129 86),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1889,(R (R Z5867 u63 63) u127 127),Z1889,Z1889⟩,⟨Z2678,Z7200,Z2678,Z2678⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4160 u78 78) u102 102),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1306,(R (R Z5297 u63 63) u127 127),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6722,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2860 64),(R Z7377 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4604,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1468,(R Z5547 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z6852,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7552,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z959,Z5006,Z959,Z959⟩,⟨(R u64 Z1640 64),Z5739,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2523 49),(R Z7059 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3517,Z7701,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3800,Z165,Z165⟩,⟨(R u86 Z1146 86),(R (R (R (R Z5171 u63 63) u78 78) u102 102) u127 127),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2006,Z6090,Z2006,Z2006⟩,⟨Z2731,Z7258,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),(R Z4224 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1323 26),Z5358,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2206,Z6760,Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z7421,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4691 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1509,(R Z5573 u87 87),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z6895,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7600,Z3320,Z3320⟩⟩,⟨⟨Z996,Z5036,Z996,Z996⟩,⟨Z1742,(R Z5765 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z7101,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,(R Z7757 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,Z7792,(R u65 Z30 65)⟩,⟨Z1025,(R Z5077 u78 78),Z1025,Z1025⟩,⟨(R u107 Z1830 107),Z5804,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,Z7139,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5229 u87 87),Z1167,Z1167⟩,⟨Z2050,(R Z6312 u92 92),Z2050,Z2050⟩,⟨Z2816,(R Z7332 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4418 u63 63) u87 87) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,(R Z5393 u102 102),Z1403,Z1403⟩,⟨(R u107 Z2239 107),Z6806,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R Z7448 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,(R Z4917 u78 78),Z776,Z776⟩,⟨Z1574,(R Z5682 u102 102),Z1574,Z1574⟩,⟨(R Z2457 u16 16),Z6956,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,(R Z7649 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1068,(R (R Z5111 u78 78) u87 87),Z1068,Z1068⟩,⟨Z1875,Z5840,Z1875,Z1875⟩,⟨Z2666,(R Z7179 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4120 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5271,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R Z6540 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u64 Z2848 64),(R (R Z7356 u16 16) u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4549 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1424 26),(R Z5532 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2271 107),(R Z6839 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,Z7507,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4968 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5712,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2509 113),Z7002,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,Z7683,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1133 86),(R Z5151 u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R Z1939 u102 102),Z5984,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2682 49),Z7229,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4172 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1311 26),Z5304,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨Z2876,(R Z7392 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z622 45),(R Z4626 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1473,(R Z5556 u87 87),Z1473,Z1473⟩,⟨(R u109 Z2313 109),Z6858,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 Z3209 126),(R Z7578 u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z983 u87 87),Z5012,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1654,(R (R Z5746 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u49 Z2527 49),Z7070,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3524,Z7721,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z181,Z3816,Z181,Z181⟩,⟨Z1151,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1151,Z1151⟩,⟨Z2021,Z6140,Z2021,Z2021⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z7295 u16 16),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨(R u26 Z1327 26),Z5367,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2216 43),(R Z6772 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,Z7429,Z2942,Z2942⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4706 u63 63) u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1515,(R Z5578 u87 87),Z1515,Z1515⟩,⟨(R u45 Z2330 45),Z6902,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7608,Z3327,Z3327⟩⟩,⟨⟨Z1000,(R (R Z5046 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨Z2575,Z7107,Z2575,Z2575⟩,⟨Z3581,Z7770,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34575 ok34575)
