import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 7379562412976084877352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 107756703416332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507057873069) (lf 8781713142954398154832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 116559171977262) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688745) (lf 7379562420672666271798) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 101166881374256) (lf 132506252353737) (lf 132506252353737)) (lf 2007157)) (node (node (lf 3691192343) (lf 1008893187614048286) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 1080987063388209228) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 792723698397610020) (lf 761931) (lf 761931)) (lf 3285391)) (node (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 1153022668803866632) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 882802288551755824) (lf 7852597349) (lf 7852597349)) (lf 3440961))) (node (node (node (lf 872488965) (lf 123158389719136) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 131952670539816) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 96766553096206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110620845065368920025317422)) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (node (lf 132504104607913) (lf 131953610063926) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762089264516544363790356) (lf 107764488110136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 10330428896601853558792) (lf 1008908580776837178) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136902151184567) (lf 14966620196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826971) (lf 140748494700580) (lf 1826971) (lf 1826971)) (lf 3162383)) (node (node (lf 1368103) (lf 6862963501421172195358) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 1153049057083326472) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 1062947375842558002) (lf 15369543845) (lf 15369543845)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 837769590141796398) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 1153025967741452302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129722695761)) (node (node (lf 114908697059465) (lf 927851487487967304) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 8855337980866691924032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419557378146326) (lf 17181425726) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 9445854497302812360888)) (node (node (lf 3959676955) (lf 1080977169931173966) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 93467615510536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 1153022670817132582) (lf 1826975) (lf 1826975)) (lf 3178789)) (node (node (lf 57727112241189) (lf 7822257243650597011486) (lf 57727112241189) (lf 57727112241189)) (node (lf 1597507) (lf 15838576652) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 9003074058645175894072) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490145))) (node (node (node (lf 9740205152082650513412) (lf 900827139132686376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189349391) (lf 109956263641134) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 101166210285606) (lf 44535523156041) (lf 44535523156041)) (lf 132507057856689)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 927851479636213832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 17181868148) (lf 6510288921) (lf 6510288921)) (lf 1720442135784570942)) (node (node (lf 1302559) (lf 9150341748868272947224) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1153011673687425032) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 8707664936990316838954) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 57728185999369) (lf 136350046027806) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 828755793682972684) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 140753461166140) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 8265006128515753967656) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 130849266171916) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218402152620) (lf 1153051262549065832) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476885643) (lf 136350381572142) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 8265006136212335362102) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 114361021104176) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16712114419)) (node (node (lf 10671562903) (lf 819747500822282280) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136297) (lf 116562057658446) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007699) (lf 8781442902787499622436) (lf 1007699) (lf 1007699)) (lf 3482023)) (node (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 1071931485487333384) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693605) (lf 1153025970023153712) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 1597584) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 102266124582956) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 130851414065166) (lf 5302231115) (lf 5302231115)) (lf 131957436268774)) (node (node (lf 113809185431691) (lf 1008913531397734458) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863656) (lf 7822284280641524072506) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8117540287063797563540) (lf 130854232637496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1117028513516142774)) (node (node (lf 10330573028832560988168) (lf 109960827076680) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 2097235) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 1153025969217847332) (lf 1663131) (lf 1663131)) (lf 3178773)) (node (node (lf 100616656707719) (lf 864777994169073694) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 792711602964119564) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 1153051258925187122) (lf 7449927719) (lf 7449927719)) (lf 3539285))) (node (node (node (lf 10134560903) (lf 878301993499017246) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 927841584031383598) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551622) (lf 1153049057888632852) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 13577312605488510795824)) (node (node (lf 114358941237384) (lf 13423108168) (lf 114358941237384) (lf 114358941237384)) (node (lf 16443023509) (lf 1080969471202000960) (lf 16443023509) (lf 16443023509)) (node (lf 1728663) (lf 17181474884) (lf 1728663) (lf 1728663)) (lf 9445854496202495295672)) (node (node (lf 1532059) (lf 1080987065535823968) (lf 1532059) (lf 1532059)) (node (lf 105015911276715) (lf 107761266884616) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556802136) (lf 1071947978161750054) (lf 193520556802136) (lf 193520556802136)) (lf 3309861)) (node (node (lf 31338833174537) (lf 7822284265248361283614) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 765702099425329164) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 1071961172301299772) (lf 136904835915945) (lf 136904835915945)) (lf 3260771))) (node (node (node (lf 92918464454789) (lf 11274616867) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 123151745384494) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 127554489745446) (lf 62127843434569) (lf 62127843434569)) (lf 141303419314385)) (node (node (lf 1220755) (lf 15033172035) (lf 1220755) (lf 1220755)) (node (lf 101717107859607) (lf 8265069196502723313736) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7010510435711887654948) (lf 15101272277) (lf 15101272277)) (lf 141303419248833)) (node (node (lf 10551816850382935736334) (lf 10200924184) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356211759) (lf 7010510420318724866056) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925351) (lf 1062942977796046890) (lf 1925351) (lf 1925351)) (lf 3309875)) (node (node (lf 97318121824393) (lf 864783491727212584) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 1062942977795899404) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 8560226103384309628990) (lf 7315742763) (lf 7315742763)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 13086605347) (lf 1597573) (lf 1597573)) (node (lf 129204227498123) (lf 109962437656616) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 140750239547404) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 1153055660998295662) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 878304194132918326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124835161333661736) (lf 9150485880549023481910) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696403) (lf 17181311024) (lf 696403) (lf 696403)) (lf 1117027414004498644)) (node (node (lf 12282159251) (lf 1008898685172187176) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 136353267253326) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 7231952429390097743908) (lf 1007643) (lf 1007643)) (lf 3211529)) (node (node (lf 10773348921001831055364) (lf 131951596797976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 864796144299327646) (lf 8781505937789120135176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443580645) (lf 8781587024572645507120) (lf 16443580645) (lf 16443580645)) (lf 3408201))) (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723179) (lf 109962706092076) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 8707601871202370748430) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 131407344877774)) (node (node (lf 113810124955787) (lf 900827140743299136) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289668611578869858322) (lf 109963645616186) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729159) (lf 13959299132) (lf 729159) (lf 729159)) (lf 13872496543862660726840)) (node (node (lf 828746454143238280) (lf 1117002668415320136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 9126903816) (lf 16711622825) (lf 16711622825)) (node (lf 6510321749) (lf 1153049058962374692) (lf 6510321749) (lf 6510321749)) (lf 3490073)) (node (node (lf 1035927981128999074) (lf 7379517371482252951582) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197744817) (lf 11006148620) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 7674701319752812838968) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 954870333990141982) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 927843783054671918) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 101166076067876) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507192107217)) (node (node (lf 114361021636744) (lf 123158389325900) (lf 114361021636744) (lf 114361021636744)) (node (lf 134152365310100) (lf 9150512907644345892928) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023575) (lf 134154378182736) (lf 2023575) (lf 2023575)) (lf 1007675)) (node (node (lf 12550627475) (lf 16107307120) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 17180983304) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397716005191888) (lf 1153025969352065062) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227943)) (node (node (lf 26940786647049) (lf 109961766567966) (lf 26940786647049) (lf 26940786647049)) (node (lf 55530505183301) (lf 855774093314916364) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899561) (lf 140750642249788) (lf 136904835899561) (lf 136904835899561)) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 13087637548) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049810471) (lf 13825065006) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 11408998442) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464107210014928)) (node (node (lf 10268876933) (lf 16107724912) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 8855446071655795523656) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1153012775078117412) (lf 15101272265) (lf 15101272265)) (lf 141303352131776)) (node (node (lf 999903581552459918) (lf 9150422813661565763608) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 7231889363602151653384) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 8781505956480817807402) (lf 1990891) (lf 1990891)) (lf 3506487)) (node (node (lf 101716705222821) (lf 1008898681950552104) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 1044931877552914444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 1153052359242137662) (lf 16040943819) (lf 16040943819)) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 107214598701110) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 9150512894450206359592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 140753326931980) (lf 128107132035209) (lf 128107132035209)) (lf 7449960527)) (node (node (lf 25840603750411) (lf 900827140072210486) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751766673) (lf 113261912113206) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 130853829984306) (lf 1728659) (lf 1728659)) (lf 7986896951)) (node (node (lf 6715326495144419672198) (lf 11543904300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 136353669906516) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 855774093315112996) (lf 1810635) (lf 1810635)) (lf 3178765)) (node (node (lf 15369314469) (lf 7084306415907579953182) (lf 15369314469) (lf 15369314469)) (node (lf 105565935550622) (lf 1153029265873731592) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 1153049059767681072) (lf 15906676933) (lf 15906676933)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1044913185855340558) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946225)) (node (node (lf 927828394321764490) (lf 1080971125838446656) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 679959) (lf 2097212) (lf 679959) (lf 679959)) (lf 141303956283625)) (node (node (lf 972878684850651272) (lf 131951059927116) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9150449853405433495704) (lf 140746615259144) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1843421) (lf 6789194543922755797030) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 1384489) (lf 100066161770526) (lf 1384489) (lf 1384489)) (node (lf 140750441922744) (lf 12348489740) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642313) (lf 1153025970560024632) (lf 66528037642313) (lf 66528037642313)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303844) (lf 927847081589604398) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092566125297806) (lf 129753378816036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419363505)) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 9150593972437638709312) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901717) (lf 17181769832) (lf 8120901717) (lf 8120901717)) (lf 210014909153390)) (node (node (lf 14765211796) (lf 86871619387416) (lf 14765211796) (lf 14765211796)) (node (lf 35738222026797) (lf 738665109706276872) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564909264) (lf 1153051258119880742) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309867)) (node (node (lf 57727112224777) (lf 116558836432926) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404162) (lf 140748494503948) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835670185) (lf 1062977062656868412) (lf 136904835670185) (lf 136904835670185)) (lf 3244397))) (node (node (node (lf 7379454317793297612932) (lf 107215269134382) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 16107044910) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 129753781469226) (lf 114912858284177) (lf 114912858284177)) (lf 8255332403)) (node (node (lf 1745045) (lf 837753103238774808) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925142) (lf 1008919572671742028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 7010528450110397169700) (lf 14564270233) (lf 14564270233)) (lf 3195139)) (node (node (lf 303139) (lf 9150449835259330035736) (lf 303139) (lf 303139)) (node (lf 4228341815) (lf 8560081958509419560968) (lf 4228341815) (lf 4228341815)) (node (lf 1597603) (lf 828759092486406192) (lf 1597603) (lf 1597603)) (lf 3244349)) (node (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 101159096745996) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 1153051260133146692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 8560081976655523119240) (lf 864783492532666408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 114354578489356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057823917) (lf 1153051260938453072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 116561319460910) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 864791189114060854) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085524113) (lf 11811651632) (lf 123709085524113) (lf 123709085524113)) (lf 66528306159701)) (node (node (lf 2080563219) (lf 1116979578671136798) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558553) (lf 15033172044) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 7231916400593078714404) (lf 1007709) (lf 1007709)) (lf 3293443)) (node (node (lf 1368227) (lf 10201169944) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 882780298319200264) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1044931877553012784) (lf 7047258181) (lf 7047258181)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 131954482741360) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 136350717116456) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 9529950222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192090831)) (node (node (lf 9961448981879698046982) (lf 13087719478) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030800529) (lf 136351656640566) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974726248130400632852) (lf 114361557975096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 10330573011789929414664) (lf 1116994971833925690) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107875993) (lf 12348710968) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056403) (lf 8560145024297365651492) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356228145) (lf 1153051256106614792) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449944167) (lf 8707718984583891894322) (lf 7449944167) (lf 7449944167)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 878296495940796446) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 864791188308672558) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 8707908115977032499214) (lf 61028331806735) (lf 61028331806735)) (lf 62129722695729)) (node (node (lf 114910844559503) (lf 954873085252239432) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416606357) (lf 109964048269376) (lf 12416606357) (lf 12416606357)) (node (lf 1777863) (lf 114362363281476) (lf 1777863) (lf 1777863)) (lf 9445854497302812229816)) (node (node (lf 1302683) (lf 1117005966950203470) (lf 1302683) (lf 1302683)) (node (lf 33539064487963) (lf 96766150443016) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 882796790993616934) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 31339370061863) (lf 102265185058846) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 15972810764) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1153051259327840312) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 107213658619944) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060971) (lf 927851479636181038) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 11140562982) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347153)) (node (node (lf 1243039678052057092) (lf 1080987068958376032) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 1008916274136842312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 6494001601647080685604) (lf 8120901705) (lf 8120901705)) (lf 141303956250849)) (node (node (lf 1288063580369010710) (lf 92369177608216) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738356244527) (lf 6494001586253917896712) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 828755793951522858) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 97318121824421) (lf 9150359772062875484200) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 93462515236876) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579047833768) (lf 7674728344649111994430) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8855301938875533361192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 17180360716) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957302050988) (lf 1153052362060709992) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 13624500363) (lf 136352529055790) (lf 13624500363) (lf 13624500363)) (node (lf 91882494649641645491191848) (lf 9150449851752004452406) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322158224) (lf 127555160834096) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712114405)) (node (node (lf 10268893319) (lf 837761899331797032) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 8855446074954330406990) (lf 66524279136281) (lf 66524279136281)) (node (lf 679963) (lf 1153018272636338212) (lf 679963) (lf 679963)) (lf 3514795)) (node (node (lf 10773096719422698307588) (lf 116558433779736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691405471) (lf 140746615652360) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564517) (lf 1153029268558086192) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 878288798956634136) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 17181032462) (lf 7181279307) (lf 7181279307)) (lf 1080995317913796814)) (node (node (lf 87420906365063) (lf 12482723875) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564863632) (lf 9150449853951027707962) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834406036) (lf 17181376568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 10330573028832560971784) (lf 927851484065415240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 2097375) (lf 12953526425) (lf 12953526425)) (node (lf 2056347) (lf 8560226089090658467876) (lf 2056347) (lf 2056347)) (lf 3293461)) (node (node (lf 127005875314855) (lf 10603577374) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047669808) (lf 78069352218636) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040927463) (lf 1044936275599523896) (lf 16040927463) (lf 16040927463)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 1008906378532012078) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322785372643846045710) (lf 91270471270436) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 13577312605488242360368)) (node (node (lf 936845489248256136) (lf 13423370312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101167016476820) (lf 1116998268757835840) (lf 101167016476820) (lf 101167016476820)) (node (lf 1826967) (lf 127557308317776) (lf 1826967) (lf 1826967)) (lf 2056315)) (node (node (lf 10671579283) (lf 1117015862554853472) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 114358336749576) (lf 138001528610987) (lf 138001528610987)) (node (lf 193520556802128) (lf 140748628918310) (lf 193520556802128) (lf 193520556802128)) (lf 3326245)) (node (node (lf 57728185999399) (lf 8265006123018195828766) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 792723697592205324) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 936856480001851452) (lf 128108608430249) (lf 128108608430249)) (lf 3309923))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 136347495530542) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 130853024677926) (lf 62128917192783) (lf 62128917192783)) (lf 141303419314353)) (node (node (lf 10268876933) (lf 15033983072) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 8855365006862502707272) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 7674593222366639472676) (lf 14564368585) (lf 14564368585)) (lf 141303889133792)) (node (node (lf 105014031999119) (lf 7084369463003828371480) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 8560036922513145774088) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 1071950177185005610) (lf 1990887) (lf 1990887)) (lf 3326259)) (node (node (lf 128104984289447) (lf 900812289283047464) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 140748897206284) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 8781695118660283990078) (lf 7449960491) (lf 7449960491)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 10939293742) (lf 1138823) (lf 1138823)) (node (lf 129205167022219) (lf 927833887450169384) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595131529) (lf 1062963868517138444) (lf 128106595131529) (lf 128106595131529)) (lf 7584211023)) (node (node (lf 1207006484530044938) (lf 864791194952532022) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 106114751766697) (lf 109963377180726) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 101167015591986) (lf 1745107) (lf 1745107)) (lf 991351)) (node (node (lf 10671546503) (lf 1080956279210246184) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 9150593983432754987092) (lf 66524279021593) (lf 66524279021593)) (node (lf 12765696388744587329562) (lf 8560118002699601379364) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3227913)) (node (node (lf 10773348923200854310916) (lf 136349643374616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105565935583414) (lf 1153025967338799112) (lf 105565935583414) (lf 105565935583414)) (node (lf 15638241477) (lf 1153035865627951152) (lf 15638241477) (lf 15638241477)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 878307490654584856) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 11543347244) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 747675607495917582) (lf 44535388921925) (lf 44535388921925)) (lf 1974385)) (node (node (lf 113810124955783) (lf 107215269232704) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357227327522) (lf 12482871354) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974937) (lf 15570108476) (lf 974937) (lf 974937)) (lf 13872496542763149099064)) (node (node (lf 972878684850667668) (lf 13422952520) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 738665108095467528) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 1153051257985663012) (lf 6510321741) (lf 6510321741)) (lf 3522841)) (node (node (lf 1035920284480454790) (lf 819741998700740638) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197695665) (lf 11140382732) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 8560145035292481929272) (lf 15503777959) (lf 15503777959)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 1008913529518686238) (lf 13355835527) (lf 13355835527)) (node (lf 96768634470564) (lf 954865381221548078) (lf 96768634470564) (lf 96768634470564)) (node (lf 131405666967695) (lf 11006345252) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107185)) (node (node (lf 3422724115) (lf 131954482479180) (lf 3422724115) (lf 3422724115)) (node (lf 134152767963284) (lf 113262583201856) (lf 134152767963284) (lf 134152767963284)) (node (lf 9076798002143725928598) (lf 17181573200) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846315707)) (node (node (lf 12550627467) (lf 16644178040) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 6125057697579801018376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764496) (lf 8560226090190170095654) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309863)) (node (node (lf 57727649128485) (lf 1116979577060163614) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 936838887815544844) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803273) (lf 1044949469739221052) (lf 136905372803273) (lf 136905372803273)) (lf 3309929))) (node (node (node (lf 110512261243017) (lf 107214597963822) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770743823) (lf 14227767342) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192777) (lf 104465013653546) (lf 62128917192777) (lf 62128917192777)) (lf 8892402629997261095088)) (node (node (lf 14295441557) (lf 16644333688) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 6494019616045590200356) (lf 16711950553) (lf 16711950553)) (lf 1157561459784024256)) (node (node (lf 999903581552427150) (lf 102264782405656) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 1153014972222357512) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 1153025969620500522) (lf 1925315) (lf 1925315)) (lf 3522871)) (node (node (lf 97318121808009) (lf 11274666024) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 1062946276330831884) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1153035866970128452) (lf 16040943787) (lf 16040943787)) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 107215269789760) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 116559507521576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 140753461166092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449927759)) (node (node (lf 43432789794827) (lf 107214598144054) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607917) (lf 9150539923744552026166) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 17181327410) (lf 1744981) (lf 1744981)) (lf 974903)) (node (node (lf 1253401) (lf 1179694) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 936838887815741476) (lf 2056413) (lf 2056413)) (lf 3195149)) (node (node (lf 11611185285) (lf 7600815249972386922526) (lf 11611185285) (lf 11611185285)) (node (lf 105015844192414) (lf 8560226073697495678984) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906676901) (lf 8781713125362212110384) (lf 15906676901) (lf 15906676901)) (lf 3359055))) (node (node (node (lf 882795696851320965) (lf 10200834072) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538393350157) (lf 9150666019036560490540) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 1062927584633257998) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913489)) (node (node (lf 927828394321764486) (lf 1116999922857476160) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16308953267) (lf 123157785346106) (lf 16308953267) (lf 16308953267)) (node (lf 974919) (lf 107764890763326) (lf 974919) (lf 974919)) (lf 136905641238713)) (node (node (lf 1269787) (lf 136349106503756) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 639585917903945736) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 8560081975002093977638) (lf 1810645) (lf 1810645)) (lf 3473695)) (node (node (lf 26940786663461) (lf 7084387480700872769566) (lf 26940786663461) (lf 26940786663461)) (node (lf 140750441922736) (lf 491532) (lf 140750441922736) (lf 140750441922736)) (node (lf 66528037642281) (lf 8560172056890246201400) (lf 66528037642281) (lf 66528037642281)) (lf 3408225))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 129754184655012) (lf 1008911876090232878) (lf 129754184655012) (lf 129754184655012)) (node (lf 8781650092566125265038) (lf 17181212708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 123158187999296) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 130857722298476) (lf 5973385241) (lf 5973385241)) (lf 210014909153342)) (node (node (lf 1802394) (lf 756688303369289752) (lf 1802394) (lf 1802394)) (node (lf 1423172670715281452) (lf 7010501413119470108680) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876647) (lf 792726996932493354) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 31339370061833) (lf 123155906297886) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 792724797103849484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150666052579048063176) (lf 1071984262045827132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3285391))) (node (node (node (lf 7379454317793767399558) (lf 109964249595950) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 16643981358) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 130853293113386) (lf 132506252353743) (lf 132506252353743)) (lf 16577896691)) (node (node (lf 14295408773) (lf 1116976280136253464) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 1080977167783411788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 8707628904894762926116) (lf 16711884953) (lf 16711884953)) (lf 3227907)) (node (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 34638576082975) (lf 1153018270757289992) (lf 34638576082975) (lf 34638576082975)) (node (lf 8929278100447367282850) (lf 7010591507102250238000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277117)) (node (node (lf 101716705222793) (lf 7084387486198430908456) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 1062950674377408524) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 8560118009301034123400) (lf 7600923341861002149928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 127550328635404) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957302051044) (lf 1153052360450097232) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2885804043) (lf 123158389325870) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 7600923349557583544374) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178546321) (lf 104465416306736) (lf 132505178546321) (lf 132505178546321)) (lf 66528306045013)) (node (node (lf 3691241495) (lf 10604380190) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 16107044940) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 8560081973902582349860) (lf 761883) (lf 761883)) (lf 3318163)) (node (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 936823494652952584) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 1062946276330930224) (lf 7047258149) (lf 7047258149)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 136352529252472) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 11543101484) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 104463134605326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192058063)) (node (node (lf 9961593105863866925062) (lf 900827140340645946) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607889) (lf 7379562422871689527354) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 127555697705016) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 10330573028832560988180) (lf 12483428410) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136901614297257) (lf 1826876) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 8707718976887310499876) (lf 1728667) (lf 1728667)) (lf 3293455)) (node (node (lf 56628540153895) (lf 819741997224280094) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738222010417) (lf 9529573388) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 8781505960878864318514) (lf 7047274567) (lf 7047274567)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 107212987285534) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 900819985864507438) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 1153049057485979662) (lf 61028197556239) (lf 61028197556239)) (lf 62129722499121)) (node (node (lf 114910844559497) (lf 1008916280780783688) (lf 114910844559497) (lf 114910844559497)) (node (lf 12013838485) (lf 927847081589702720) (lf 12013838485) (lf 12013838485)) (node (lf 2023641) (lf 127556503011396) (lf 2023641) (lf 2023641)) (lf 9187586568371679461560)) (node (node (lf 1269907) (lf 13825605710) (lf 1269907) (lf 1269907)) (node (lf 34638576115755) (lf 101164197019656) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401323098192) (lf 936839987327369254) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227941)) (node (node (lf 26940786663433) (lf 864777994974527518) (lf 26940786663433) (lf 26940786663433)) (node (lf 581699) (lf 2097164) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1153052358839484472) (lf 136905372803303) (lf 136905372803303)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 1008913530189774888) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637904994343) (lf 13422362670) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 104464745218086) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347121)) (node (node (lf 10268876947) (lf 1117015865977405536) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 1080973869248512072) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 6789149506826970382372) (lf 5973286937) (lf 5973286937)) (lf 141303956250817)) (node (node (lf 1288063580369010702) (lf 94568200896536) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356244511) (lf 6789149491433807593480) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 8707691958588081111082) (lf 1876163) (lf 1876163)) (lf 3195187)) (node (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912860231) (lf 855777391849848844) (lf 6912860231) (lf 6912860231)) (node (lf 9150666052578913616040) (lf 8560172060188781084734) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 9150449844055423057960) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013061) (lf 1062953972912341004) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 1153055660595642472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 909820593553129611) (lf 1335342) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11216124826914795126824) (lf 105565330604086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898670224) (lf 129754184122416) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712114389)) (node (node (lf 12282175639) (lf 900812294115098664) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 123159127523406) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 1153019372147982372) (lf 1007691) (lf 1007691)) (lf 3547567)) (node (node (lf 10773348923201055662114) (lf 9150593950447406153752) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691372703) (lf 7231979435594699227144) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 8560226095687728234544) (lf 6778560549) (lf 6778560549)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 89620398587928) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 8855337969871575646252) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 6493992582353198022670) (lf 15772278987) (lf 15772278987)) (lf 131957436268750)) (node (node (lf 113809185431687) (lf 12482797626) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 12751192124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 84122774184073) (lf 1008916277358231624) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 140751649882174) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956932425629850) (lf 8707800041680603316260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 127005875298439) (lf 6863008537417445982238) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691389105) (lf 1062927584632881164) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257831) (lf 1062950674377441336) (lf 15638257831) (lf 15638257831)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 12214255662) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322920481182758551566) (lf 93469494558756) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13577312604388730732592)) (node (node (lf 114361021636750) (lf 113262784528460) (lf 114361021636750) (lf 114361021636750)) (node (lf 134152768077988) (lf 12885524544) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023623) (lf 129756331606096) (lf 2023623) (lf 2023623)) (lf 1007731)) (node (node (lf 10671579275) (lf 15033565280) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 129751499767816) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556769360) (lf 8560145025396877279270) (lf 193520556769360) (lf 193520556769360)) (lf 3162407)) (node (node (lf 57727112241161) (lf 105563719991326) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 828752495148040204) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1044942872669356092) (lf 132506789388457) (lf 132506789388457)) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 1008913530458210348) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637770743847) (lf 622638) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395977) (lf 17181229094) (lf 53331750395977) (lf 53331750395977)) (lf 132506789224625)) (node (node (lf 1253525) (lf 1117024662070427760) (lf 1253525) (lf 1253525)) (node (lf 105015642841255) (lf 113263120072776) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 8560036937906308562980) (lf 16711885013) (lf 16711885013)) (lf 141303889133760)) (node (node (lf 999886538786652302) (lf 9150404799263056248856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 8707610875103090622472) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 140748897353770) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 101716168335497) (lf 92364077383720) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 828759092217905164) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1153049060707205182) (lf 16040960235) (lf 16040960235)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 107212988088350) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 1080956277062467624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668971721) (lf 1062977062656868364) (lf 128107668971721) (lf 128107668971721)) (lf 7584210991)) (node (node (lf 1207006484530044932) (lf 878307492667850806) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 97318390276241) (lf 1116992771199696950) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728707) (lf 104465550524466) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 12282224791) (lf 1116985076229275688) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 123159530176596) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 8707691955289546227748) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 11611218085) (lf 756691601904173086) (lf 11611218085) (lf 11611218085)) (node (lf 864796144299327646) (lf 8560172030501967134728) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638241445) (lf 8707908134668730171440) (lf 15638241445) (lf 15638241445)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 113261241024556) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 765690006005432334) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946281)) (node (node (lf 711647915559436422) (lf 954870336271843392) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11289920815357025861650) (lf 113262180548666) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729111) (lf 15838576700) (lf 729111) (lf 729111)) (lf 141303956300009)) (node (node (lf 7969822186296669536392) (lf 113259361976396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184553) (lf 74770817318920) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820749) (lf 1153052357497307172) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 8486322021408760414342) (lf 7822239229252087496734) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624272048) (lf 11408850956) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870068535266164902) (lf 8707718987882426777656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 1080971123556745246) (lf 11208417415) (lf 11208417415)) (node (lf 1062946280693907620) (lf 1008908577555300398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 114360215797796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363561)) (node (node (lf 3422740499) (lf 136352529055820) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 8855392024062220468288) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 129757942218856) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 1261716) (lf 7084261376612771282968) (lf 1261716) (lf 1261716)) (node (lf 1126004372998013082) (lf 6493992579054663139336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214564942040) (lf 8707908129171172032550) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247)) (node (node (lf 31338833158153) (lf 10603823134) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042021381) (lf 1044925280483049484) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803241) (lf 1062963868517138492) (lf 136905372803241) (lf 136905372803241)) (lf 3342697))) (node (node (node (lf 6198790635083801870468) (lf 102265520603182) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61027123585067) (lf 1080987063388209198) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573321) (lf 114360618450986) (lf 123709085573321) (lf 123709085573321)) (lf 9445818464106941382832)) (node (node (lf 1220741) (lf 16644595832) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 6789167521225479897124) (lf 15101272217) (lf 15101272217)) (lf 1157561459784024256)) (node (node (lf 8191210140077751713934) (lf 864774696439644184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 6789194527430081380360) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 1153035865225297962) (lf 1925283) (lf 1925283)) (lf 3178813)) (node (node (lf 128104984289445) (lf 7084369471799921393704) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874311) (lf 1071953475719790604) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 8707908145663846449220) (lf 16846250155) (lf 16846250155)) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 109964250185800) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 8855446054063609479208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 140753863868428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449927727)) (node (node (lf 25840603750407) (lf 1008913531129298998) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030833297) (lf 116560447045686) (lf 132503030833297) (lf 132503030833297)) (node (lf 64327135043605) (lf 12348522552) (lf 64327135043605) (lf 64327135043605)) (lf 7986798647)) (node (node (lf 31337759301641) (lf 1116992772810670134) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719529) (lf 136354475212896) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 1044925280483246116) (lf 1810587) (lf 1810587)) (lf 3244301)) (node (node (lf 15369347237) (lf 8855193846986918133790) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1153035862943596552) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1153051258790969392) (lf 16443547845) (lf 16443547845)) (lf 3440975))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 131952938975276) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132458639373) (lf 1071934784022216718) (lf 51132458639373) (lf 51132458639373)) (lf 62129856913457)) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 131953878499386) (lf 12550824083) (lf 12550824083)) (node (lf 581655) (lf 114361960628286) (lf 581655) (lf 581655)) (lf 141303956185273)) (node (node (lf 2080595987) (lf 1179724) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399027) (lf 1152999579059339272) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843423) (lf 1153018272770555942) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 31338833174565) (lf 837756397210255390) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 13959299084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129453998121) (lf 8707908139066776682552) (lf 62129453998121) (lf 62129453998121)) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 92369915854888) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941189349415) (lf 1116998268757737518) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 93469628776486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419347177)) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 131954281152576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 17181802604) (lf 6510288969) (lf 6510288969)) (lf 210014909087806)) (node (node (lf 14765211796) (lf 6715371531134182948888) (lf 14765211796) (lf 14765211796)) (node (lf 173726931304492) (lf 8560027915313891016712) (lf 173726931304492) (lf 173726931304492)) (node (lf 106994141370981130044981282) (lf 8707655929791062081578) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 57728186064937) (lf 9150666011339979096094) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026930679425286276) (lf 91263491948556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 140753058463804) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342703))) (node (node (node (lf 7379454317793767399556) (lf 10939367470) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622125) (lf 7084387493895012302902) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573265) (lf 17181261866) (lf 123709085573265) (lf 123709085573265)) (lf 16443662515)) (node (node (lf 1237015) (lf 10201727000) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 13825065036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187708924056) (lf 1153014974101405732) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3252619)) (node (node (lf 352291) (lf 900803493458673688) (lf 352291) (lf 352291)) (node (lf 4228341807) (lf 828737102253850632) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 8560118009296671146032) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 128105521225897) (lf 8264979106917989695528) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 140749836845068) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 8781695128555888640080) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034107016) (lf 7822284270745919422504) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 129749620326412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080994218402152620) (lf 8781713156148537688168) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476787339) (lf 131954482479150) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 7822284278442500816950) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 107763951239216) (lf 132506252353681) (lf 132506252353681)) (lf 1675403390463279188)) (node (node (lf 10268893331) (lf 92368640786472) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 16643981388) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 8707655926492527198244) (lf 680011) (lf 680011)) (lf 3350935)) (node (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1044909887320457224) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 140749300006960) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 1335440) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 114358739402766) (lf 1663051) (lf 1663051)) (lf 1080995317913796814)) (node (node (lf 87420906365067) (lf 107214866579514) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446778294416) (lf 864793388137316410) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9003002018649834406084) (lf 129754720993336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 84628054252196339615170568) (lf 12886081600) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136901614297241) (lf 15839518828) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056395) (lf 8781505953182282924068) (lf 2056395) (lf 2056395)) (lf 3326223)) (node (node (lf 88859811084653856798556166) (lf 837756396002197534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 738668406630367244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 1153035865762168882) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 819744752982736926) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 100060658843694) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197523471) (lf 1153052356020912142) (lf 61028197523471) (lf 61028197523471)) (lf 62129454063665)) (node (node (lf 96766755192968) (lf 1117002671837872200) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416491669) (lf 1008911876090331200) (lf 12416491669) (lf 12416491669)) (node (lf 1777815) (lf 129755526299716) (lf 1777815) (lf 1777815)) (lf 9445854497302006923448)) (node (node (lf 1269899) (lf 14228258900) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 9127297032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401323098192) (lf 1044926379994873894) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260709)) (node (node (lf 57727649128487) (lf 7600923336363444011038) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 747687700647411724) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 1062953972912341052) (lf 132506789404873) (lf 132506789404873)) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 1080971124227833896) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189316623) (lf 113254932774958) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 114360350015526) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081)) (node (node (lf 10268876947) (lf 15033172003) (lf 10268876947) (lf 10268876947)) (node (lf 135802505339063) (lf 13422395464) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 747687702123823140) (lf 8120901657) (lf 8120901657)) (lf 141303956119745)) (node (node (lf 1288063580368977934) (lf 864774695634190360) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592315) (lf 747672308961034248) (lf 4362592315) (lf 4362592315)) (node (lf 1876131) (lf 855777391849996330) (lf 1876131) (lf 1876131)) (lf 3277107)) (node (node (lf 128104447402149) (lf 837761893560336424) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 1044928579017981964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 1153029269497610302) (lf 7449976939) (lf 7449976939)) (lf 3195253)))) (node (node (node (node (lf 1335429) (lf 107213658325027) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 1071961172301299724) (lf 128107132035269) (lf 128107132035269)) (node (lf 131957302001836) (lf 1153055660864077932) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1206988890263601156) (lf 1597486) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124835161333678124) (lf 900819986133090358) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898621072) (lf 130853695766576) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16443547861)) (node (node (lf 10671546515) (lf 92368641032232) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 131955220676686) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 828752495416639524) (lf 614427) (lf 614427)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 8560145008904202862600) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 8707800048277673082928) (lf 15906709733) (lf 15906709733)) (lf 3375433))) (node (node (node (lf 10000343173) (lf 107212584632344) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 9150485875051465343020) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 738668408241160206) (lf 13893197963) (lf 13893197963)) (lf 131957436235982)) (node (node (lf 113810124972175) (lf 13087752250) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225878470707) (lf 9150485882748046737466) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002017000365523092) (lf 13153894460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466033208)) (node (node (lf 101715094446217) (lf 1080973871396290632) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 140752455188542) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 8707908128071660404772) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 819747502366670982) (lf 7084369466302363254814) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197744825) (lf 140747017928716) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 140749836877880) (lf 16040911015) (lf 16040911015)) (lf 3473751))) (node (node (node (lf 10134610055) (lf 107212987531294) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 864793387331960878) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920481182758518798) (lf 96768029491236) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 141303419363565)) (node (node (lf 936845489248256136) (lf 116561319460940) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134152768077972) (lf 8265069192104676802624) (lf 134152768077972) (lf 134152768077972)) (node (lf 1630359) (lf 130855843250256) (lf 1630359) (lf 1630359)) (lf 1007723)) (node (node (lf 12550660251) (lf 1117024658647875696) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 130851011411976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345441489) (lf 8781505954281794551846) (lf 141302345441489) (lf 141302345441489)) (lf 3211559)) (node (node (lf 31339370061861) (lf 900806791993557022) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 90163980304396) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 1071964470836232252) (lf 136904835899593) (lf 136904835899593)) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 11544059948) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 1080977167783411758) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 96768432144426) (lf 62127843418185) (lf 62127843418185)) (lf 141303419117745)) (node (node (lf 14295441557) (lf 16107462768) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 116561655005256) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 8707610890496253411364) (lf 14564368537) (lf 14564368537)) (lf 141303889002688)) (node (node (lf 999903581552459926) (lf 100065759117336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356146207) (lf 1153012773199069192) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892515) (lf 8707718980185845383210) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 128105521160359) (lf 927833887449923624) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 96761050169356) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 1153051259730493502) (lf 15906726059) (lf 15906726059)) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 13087408174) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204834) (lf 11274911784) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013001) (lf 140753058463756) (lf 119311039013001) (lf 119311039013001)) (lf 62129856700463)) (node (node (lf 1171471) (lf 900819991971561526) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 12214435894) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 114361155321906) (lf 1990867) (lf 1990867)) (lf 974963)) (node (node (lf 12282159239) (lf 11275468840) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 131955623329876) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 1153022670682914852) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 11342749829) (lf 6862945487022662680606) (lf 11342749829) (lf 11342749829)) (node (lf 105565935583390) (lf 8707745983091911983112) (lf 105565935583390) (lf 105565935583390)) (node (lf 16443613413) (lf 8781695110963702595632) (lf 16443613413) (lf 16443613413)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 107212584878104) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 882783596854083598) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257)) (node (node (lf 927820697673220230) (lf 1008913531800387648) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550856883) (lf 9150539925943575281722) (lf 12550856883) (lf 12550856883)) (node (lf 974931) (lf 15972810812) (lf 974931) (lf 974931)) (lf 141303956299961)) (node (node (lf 972878684850667656) (lf 123154966773836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136902151184537) (lf 882780298318807048) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305045) (lf 1153014974235623462) (lf 15101305045) (lf 15101305045)) (lf 3408159)) (node (node (lf 1035927981061849222) (lf 8264961087021922041886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231119024) (lf 11811553292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 8781505964177399201848) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 1116999920575774750) (lf 13356032135) (lf 13356032135)) (node (lf 129754184655018) (lf 12482723886) (lf 129754184655018) (lf 129754184655018)) (node (lf 8191291231262545068174) (lf 127554355527716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303419363537)) (node (node (lf 10134659219) (lf 1597516) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 8855446067257749012544) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 130857453863016) (lf 5973385289) (lf 5973385289)) (lf 138004951548090)) (node (node (lf 14765211796) (lf 9150296712871999160344) (lf 14765211796) (lf 14765211796)) (node (lf 1126002723126591642) (lf 6789140484234552836104) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564942032) (lf 1153049059096592422) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162411)) (node (node (lf 57728185999397) (lf 113260301500446) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1062939679260966924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 140751447654460) (lf 132506789159081) (lf 132506789159081)) (lf 3195245))) (node (node (node (lf 7379382255801213173892) (lf 107214866432046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 15033172014) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595529) (lf 127554758180906) (lf 132505178595529) (lf 132505178595529)) (lf 7852679219)) (node (node (lf 14295408773) (lf 756688309945958424) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 765702100633337892) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 1335331) (lf 7600923333064909127704) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 792708305234821128) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 8707908131370195288106) (lf 1990851) (lf 1990851)) (lf 3195197)) (node (node (lf 101716168319113) (lf 9150404808059149271080) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 140749299908620) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1153049061109858372) (lf 15772246187) (lf 15772246187)) (lf 3506553)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087408204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 91268994875406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449731119)) (node (node (lf 43432789794823) (lf 1116999922186387510) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751733905) (lf 123157516910646) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 104465953177656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130803)) (node (node (lf 31337759285257) (lf 12214992950) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 136355548954736) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1062939679261163556) (lf 2056415) (lf 2056415)) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 92369580261406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260921) (lf 8707908112678497615880) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443547813) (lf 1153052358302613552) (lf 16443547813) (lf 16443547813)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 136350985551916) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 8781505941087655018510) (lf 59928551661581) (lf 59928551661581)) (lf 62129856716849)) (node (node (lf 97316511015049) (lf 109964249628744) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308986035) (lf 136351925076026) (lf 16308986035) (lf 16308986035)) (node (lf 974871) (lf 130854635290686) (lf 974871) (lf 974871)) (lf 136904835801273)) (node (node (lf 2080595979) (lf 1008919575893114958) (lf 2080595979) (lf 2080595979)) (node (lf 34638710399019) (lf 91268592222216) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827023) (lf 8560118003799113007142) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 22542605918217) (lf 7600896314765679738910) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441873584) (lf 15570108428) (lf 140750441873584) (lf 140750441873584)) (node (lf 66527500509225) (lf 1153049060304551992) (lf 66527500509225) (lf 66527500509225)) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 107213658374184) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994347) (lf 12885426222) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 96768163708966) (lf 1712209) (lf 1712209)) (lf 132507057856721)) (node (node (lf 46730922074131) (lf 1117009268907638868) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 136352327729216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967257) (lf 17181818990) (lf 8120967257) (lf 8120967257)) (lf 210014640652350)) (node (node (lf 1802388) (lf 7084306412609045069848) (lf 1802388) (lf 1802388)) (node (lf 1564735) (lf 8707601867903835865096) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1153018273038991402) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 57727649128457) (lf 131951999451166) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276495052932) (lf 792726996127137804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855486620552901755048) (lf 140753326932028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473))) (node (node (node (lf 1138699) (lf 13086851118) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 102266795671606) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 97868346441776) (lf 132505178595473) (lf 132505178595473)) (lf 9224480056519836713138)) (node (node (lf 2080579607) (lf 756691608480841758) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 14227767372) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 6789194542823244169252) (lf 761939) (lf 761939)) (lf 3260675)) (node (node (lf 417827) (lf 8265042148516679974936) (lf 417827) (lf 417827)) (node (lf 4228341791) (lf 8560117987306438590472) (lf 4228341791) (lf 4228341791)) (node (lf 7315726437) (lf 1153022671488221232) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 104457765879820) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 1153049061915164752) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p21943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac35881df02513d2e3c283aa9e93068c1714f4788ee38ba74ec36501fe0e9c74e8eaa9e8b0dfc7124f299e521aba0bac541022a053c0ba4f43899e133417c4f418e6a20040b182f78a221b6a17ac2f509a20bda712ce2502c53cfe077810d09de04ca79ec51b0a3a0d4a75cc5411d713cee1e7839719753ce627a8ef69e6f037479ac14902b13bde08683191ded3cce0b18e9d07553cc621486130f421b7a797c6930da21b6a796c6930d5d3cae29e86e91e213ca671c87ee9cc3124c7304f2789220f3c24f476d90061db2792c5391e47050c0ad4f1f824a3c7c3964f219d8e1fb23d5c8030f56130278fc8030e6a200470b8ebb8a223aea78ec7f31e2d3c6e29e848109e2154278cc14907293c5e3de85489d7b052475e47878dde32aa3c2c7870f093c56404879f8fca1e7a789cec90a913c4624385569e1f138c2dc86b09e1b0e1c76b4f0b87120ed2768c1431da1151626e84730a893c262d685de80c700bc0318e3f02b53abe29e8eae9e0f11fc22d4f0581ea067a77bc0ed026538862a08e209d2b15041c68e95008e05ca74ac541071a3b4474a814b003d3b8677b8e169c430e2c71047c18efe1e0c40187c30e6a1f0477081629e073adc07f8f018f8a058c39fc7870e7d3bfe76485448edf1fcc3b74efd8f7a1cbe3f9872e9df71a8434f857a9df314e47754ef786a23aea74fce9f02c53bd63bf878310061f0c39a87c102c63bce28285489d5f13cc7574eb386da3acc7614e9b9d362002778c10106ee3bc2769c1410a8e1ee440180ff06f63b4a76aced50e693bc627081411c5738ac0b14eef8b1e177a776c0af08ad3bae24984aa9dd3323c637827118bd3b9e64f83a51909129e24984a69dcb1f0c3e04e2b9c56049203ec0ff1d5501ee03d800900f93b8e18183aa9dc312d42a44edf8d121a2c2bd4edd85060eaa76dc2b7069d3b6627d81329daf185436e4ed590061ee2769c73502c53b462a0838d022a05ba767c5490f723b36401873510023a92751c4fb1d45179608985e48f4f14f43d34ecb829a029c0b64ec18e5a3b0409247738f0e1dca754c53d09e63aa2764c7b91d8f200c4004ec58d46045415b831b05f13b0e34d836d0db53b0606e81589d7f1ee470d4ebd81da056275dc69b070a1b6a75cc38f022a388275bc4e10a911e9e27685370f4d3ad636d8eb39002200c3bf83a681cb03ac072801e9d6314f4757c5390aa93ab61f484229d570d940a081629d5314e43d3c6e70aa9101e20387918f4e1ffc3c84ea7892213542518e3b9c76386a752ce3302c53a8e08681328e7b1f0c39e4ea18f821f0c3fb4e9f874e3a7639a8e9b90061dfa74cc36b060a327a74bc1091c41183e29e860e9d2b05340b7418f805a063a749c31109ce04a23a6c0610e9a1fec38745b18b6616c42694e918be618a2364c1830b661b22747c7f70e631f0c3984e8d8b1e1772745c5910bb91f363e687429d1302242964e8789ee134a742c5ef042d1f6e2f58277010a082a0f5c5ad03d639d23bdc7db0ef53a0e042826f04153a0635184f70bb21b1273fc0870431064e0bc8192831b05e42c5818c9cfb020404746c980ae06d2252c03709491b0636084c50d9139ee2f6860682a7054c0a8801e8def1bdc00346f98df2001a3f4c5a30c7a17023f3c7e70ffa1f423b1c7fb0ec51cce094870d8e1a1cca382c68701c61c143f443df878e0f7a73cc05709a539de2d585de8faf1f343eb4e7580a206ca38dc71b0f9b1ff43af435b874a0d6a3a8c7fb0e991bf637e87508e0f157438387cc9ce71d343fd875c9ce315ec00f81ad0af6007c353811705f939be3ae828c9ccb078c0c08e6d033e157c2b08e649cdb002400581b30ad208623b3c5ef04311c0638087669cd705241a9472b878e00e42d083dc8e0b1c1439547578ff61d5a734c5ef0c111d963a787fd0ec9399e35182fb098e1b12732c1b300260862731c4c705f9057671f815c8e3f1edc38f4e6189d614ec25547898fd61e2272fc181007216840cf47d98fb21d163f587449cbb17dc045821a9cb717cc10c460f8a6e13a42a9460b8c1615843074e5782fa011413781a68177200c39a40b98172004c05d492b9256395c2378461128124ae72b892f08ca24aa4aec30f060a0c444ae4e5986120c4c4b54e119c22383272bc935127211a44944a2f8082169c0d349e393c616f45174e119c1e18d47084e55811614b2729c0870bde08723fac6930d621e561d587f10fe61e02385c29d01991c263fa87f70e121c2c3ca8731080a12f40934e518fea1f943ca4e4f8a7a13c424185528bcb02ac72445e38bca157c2f14e4d838e06ec5ae4e4b8a7a13cc37185549c93050c0b64e2f8a7e38ba723c5f30c5539162fa82189c870d5c720c6d50da615ea212c14d003d107e21284c3083d12961e384a50b3a0f7a71fc145028e007a71ec4f9026d38ee3dd8e398ffe1e9a71bc14d011938d6217845c8f43202c224870b0f4138ce25f86da9c6314f423a8e2f87d2116a716cb6316ea072c5bc462f8be60872316c62f0ad218b2715c73510061cb2714c3271c4f13ec09b4e258db60d4639e87c3101504e610a8219029217d42fb852c826304e42638130869f0d44295834e9c4716442ed4e21829e05ba70fc4e706161aba70ec36b1c2d386e26a85310a9138660a1816e9c2f04140b14e1589c21512709c179031d) (q (ReplayFast.packedGroup 6 0x3ff6107857a8ee71dcc4064f219e423d9a7fdc3fd19913fe61f48477084538f61b581051dea0e9a039c0730646043471e4551898615427f2cfe508353fde1c482b71e793fd640087b89fe713dc2e9841a9fe3002c03b4fef8c2a1b7a7f6c087003d3fae1c38a249fd31b441be86da9fcf3d5c3dc4fe580660f7a7f1c3cb0a593f8602d841e863b0c7415083b69fbf14c42a34fdd9daa386a7edc3510dbd3b5e1be8ed69fb317dc04582189faf1dc43b7873d1d77201c75d4ecf82820dfc3688ece9fab0bd41668e65069d00ee0cb803a9f5f05047d74fd3833e00240d94fd18b320f727e7c14d016205b21f8c3f109a51f3608287cc9f9b185c3244fcb9dca15227e4c0ef0a76057a7e3c3e908a93f16772854a9f870f3c6504fc18d3e125a099c4d102653efe1f18e6c9eff14c426a846d079e3dfa7dec0ad003d03960848ecb0bca03927ddc5d10af516862d083de9f73332c63381c118a93ede3cf87be9f6b118c7364fb386ee050470b4fb18f3e202436f4407879e14d420384a09e533ca42514faf86fe3dc27d6c4491e2a1b627d5c53902b53ea6240853909e2154a7d3c3171955001e3bd80068f9b05043e64fa5808e01da7d1c79f0e753d4e3408f529f4312fc35746a58f363b1c7d042bb8d4a0aec24b4fa188923e7e28686d89eaf02ec7638ebb9d763d5a7cec42d0c4611527cdc6930db10ae62b586908223044415c4f99810e396a7cbc6930db53d7e1858f5e9f2b0fa422b4f9382020c2c0944f9187c6112a3d7c5c10f5e1f427c7c03307b53e3627986e30ab13e2e29c8e4e8fe7045c3f94f8989e61b8c2a84f8180e213dc2ec8f809f0f113c78a86dc9eff128471c87bb0a8d1e4629a83cf0f221282289c51310153d8e07c86909e93043c00f4f0782da053c1c94ed3898e391215cc2b901b516762ce83dc9d4f13cc74ac5390aa51f3636883771c490a4670987cd05213a0e214844a8e53161470946b38e061ec22e6c5cd040d12be3da8e830d660f3434084ae8def1bdc39446b38b721aca742c7b90a993a0e3c987b50b72100425d86b09cdb10a42244e59858a079c17d4e4d856e0bd2517c03707b9200e30a83830dbd1c4630984488df3008c06f80610df21c423ffc3071efd1ff6017803309511fee02684d28fe7044400f4797888211243cd87968fe3045474a470989ca1c2209cc18502711fae0a08f628fbb1a6c7a447d589c23b4a3e5c5311d4d1f2629f8f06831f16340c747c7830a3a123e1c17b1d051ede1878e5887af071472642b5839a28ba159c1851cd905fe0bf82b2856305fc15a420b82fe0ac20d3c17b034d05f60be820a87870f0c1eb44a38922128a24fc491093d06460bc8190831705e40c545138f86144a37dc7eb0df51c4e3f587128f5f1ff43d746f98ffa1be23bbc7fd0eed1d0e3fe87428dff1fcc37f47b58fe61fc23c6c7ff0f191e663ff87988eb71ffc3ad47ad90061eb23bec77d0fb91ece3be87d48f171df43c543e78f6e0f9a392c7b70e491c563db87148def1fec37b47218ff61c822aec7c90ab91ec63e5855c8f5f1f1c2ae45138f6a144a3d6c7b10a251e363d9851289831ebc26046ff8f5a13021f3c78d07cd001e37f80068df71bec0034f458d263a8e36881411e893a5e0a1810902dd387e34a8e1e9d030c9c7514e7f8a823a5a3edc17d0fb539d60c28e7e9ca70c947404e49830639d22f2c5410bc939162a08e489c6b0614729467f830a3912317c53f1c6912660c2862e87b30f1c1ec4497892e19fa06dc49901b5067e0c0819e836b060c0da41b7830606da10ac1850429155e29e85568aab14f42aa45538a7a154a2a8c53d0aa106ce0c181b28363060c0d841af830606ba257c493095d12a624984a8895b124c2564431879610c21edc3c707b50f761e383dc88af14fc22b45598a7a15621f8c3c907e108760c2821c842f061410b421b830a086a10cc1850431116629f845888ab14fc22a445b8a7e116a22ec53f08b90b060c382c09c53043471441738a8205ca0b6c54102d905be2a0816e82e315040b84175871e05d20f5c18303d539760c28e5c9ccb092c7324f118a723c4270cc4f70ba61b12276c5411c3112ae276853b092603e42554f858c261b727c1c3eb09a53e061f48479084512ae34684aa9eff040427081291dfa3852399c4e11c361ccc3e24f7d9d96007a7bdc5910d2215ac2ee4f7982020b8a7bbc53b02b53b2e2a08eca9eeb16542ef47918f221002055c0a70156007a747c4e70626017c2df81291d1e1ac27b9c3191e7d3dc607f81629edf119c7ae4f6d9d360eaa3c9c7f30f25048677e81209ed713940944f698d621fb4400c80310021b6a7b3c6d106f21a6c36d4ecf9d9e3d9625a84b31c493c4629e8f109ec7137c368837f1d9d3bb62a083e908f23bb27b0c3091ebf1a5435844a18922128278ecf1d0fe128b62dd85bf14593d761f184048e6b1cd440187ed0d613d6e180828907553d360c082cc9e0b0b3478282ce9e830dcc349830f01fe139c7a68f408e07001c3db87029cb7061472d4f5981fe04927abc3851c2d3d560f08b609ea7124406e84a28fcb0e0470b479b90061e6a3b3c6930fc904ae0c28766824304ac25a81209e930e0c7a447e58c2a192c36f8ec70fbd1f8e3f287e29ea333041d08cb89e9f09fc1b883aa9c5b34ec0f08e2c9e9b200c3bf87ed0e5a) (ReplayFast.packedGroup 6 0x106c20e80710bb943c61e38b62a1df1b5c2964dfd8da222ba6fdcdfb1b1a18e46fe50ed8c52115286fc62908b933de0f9819e9477121487143d79476437c1eb8ced03a22daa3d6c37f1d490d1e25f816286871db43d682e305c20d0c1a381bf19ed43ae19490e985420efa873c18917c6090c82b50e5a0b20952466c45f1fe62306466846308da2302466c8cd08ce22fa5b1c4ef16c5438e1e383c900de13e420e50e1890a01d286fca3b16f234140df8d3a9fe70f1c1e48ff2a1bb07d478250db89f612541e486a3021a134a86cc24d0c1122d645983cf1169435e188903ea1ab0bd40d481ab02a639041a950d3832a0b32868c0a9085e115a867c53709513eee2e48fbaa0df14e483750cd9d923d9a781c5030a223c0a790c4e71e423d7a865c59907bd432632c862ca18f2234447857a9fa716b40f185951fa543161628352a187187c56850bd842a085c00590bc964f187c51a4b2581d2007a590cb25164e090c59042b5830e06141ab417b82f60ad2382c6770e0943061d58e9b0dbd42fe77a83aaa17b15840cf4191a14e064285dc41900f10b961728398a17316b40d850b787320d4a851c029214542d60098218a16716b417281b0a16305047b850af8b2a07e4856c031033d42ae15b8398a1530184853c7150e9142960148081214742440c950a194be187c569509f8c3e2c3a84ec61314e1426e02881aea133012c0d95097809606ba84ac5ad036527be30a861313dd1f3634d87cca1270fcc24445218a4214540ad49ad86e60db41b389aca1231d2438f808e835b06b417d508f8a623b3a846c04120fd07a60f4804b211716bc0d9427384e602140be50898bd605f2843c5a30b854216022827920fd19e62318ff481ab19e406a813d1c49420e14d86ea93cf279c1bf8994a1031bf40d3507f8b52069a83ec329040d41de2f99076a0f7195c3165079810e12627efc4d51fbd41de2d78630a0eb03b40aa50738c6618b20c5c029031541c60438051017941be27a855485bf0b7c0eb81d5171d26861be838713410b7e69181e116b50b7616f84bf05b904b627b84fb00f104660968118a0db0094709506b80ae014422b50698b36093c30650678bde093473a47d98b1239cc3ec85fe9ce700a4709471b808a39ca048c28d0e360242739c5a704ce0a3473981a695f7187c36e4aeb87c6119c2254ae595d62b942338afa95c311c45704ae388ca11a45714ae188d611cc5704aeb88c611b457550658bda1812831c049025a414a830c4dd08ce151a82fc4dd0a991a9626e83e308ce187c2a686a50f713b5e3688ed69e0312c425e8f010a8d4176235861320b61b6425984bb0a8e3edc224505b9012202c3cf8ee5089212c42a34fb18c261c4434d8fb09b0b14ec0ab4d0197de34041228d84a0b3096c10b45d18ba21b12209c0330b26104c1ee50478bde166c127860899b7336c647864319ad2d8e07784a896ab1f8c3df4b53854a0eea51dca3b03a6071c0ef8b5294772d540ec81c116c528b65168a3b1b0d2d568238b549477342c1208bf6945b28b46908237181528b611a823b17b1278e4f28a2d13c628ea829c02f00f133f68298cfd17d609046b65053a0a608bc1148bd8a0a7414c69040d985a60364160504f978a090462d4be3a0b2413c5f1822d179d413e119904ea0b3301c68f822b1ad1415e82b822f048233ea82bcbe904522f5a82ad05520ae35bc1178c0ca0af08c41238be4a0ab371c6b3823317fd414e605822b1ad941465da82291761413e1228cf6a09b06040c28cfca0970d1463e4ea19d421ac2824c5f3042d411e0e68ce2a08b14dc2748554a087137c2a44501889a14042a350418a66151a7ffc53308e2151a058c0b30162007a7f3c5610c551bde082869509be0e147ff83c59fce1522071c0231ee2059c285813f027a00fc37f80e3078a1bda81fc4e7024940f60a4815aa077143422450398a3614741aa5037899e044c22b9027885e007a130c26104d631ea0afc26718d503de29d80f702bd1e8630f83e308521e8437040aba04e02aa81ac79f09811ec62c782028a0f38fc7bb40ab81561096813817302e2044c212442b80d2019400f415582aa14740af43e78a0e10a421587ab0f62010c1f347b3815e03323a5c7b30e9540ce2358ff4a0631b447fa502f98fe320c1a08c6ea05b053c0b84fdd898e133c2104e179fba385a815c3ef015a115a809c48513a13ca603890129dab1a4c7944e159daa3852814c48501a1409e08784eca04b050c0ac50238b86408603087150fa5407e231901d885211327a4c1131e911c46237842907c61c4280dc47d0aad156627884830ab1406610a8d5aa02f094c71a825aa027175c242841e9ab7404c80c90171ab609045ef5019844208dc11a8be2a02f08a41158beea027404c6808bcb045e33ca809d013179208ec67b5015845208b46c25013844a088c5e7411981ae04624d2d013134a0e1c1be89ac934b26941bf8a40a0270e0c1bc8385134d261e26f89869c5703fc7155011806e0f7a807c5030a91403634d8eff9dfe1b7a805c1050202255a4c3c4d909ce261a589c535094525fe26a84db09ae25fa4c4c98909c22c4a7f0cfe1024d3fd67fa85469e5314c4794500982020492803c3cf09413a867508546a00b139c3da872f0d6212fc092500380160862800c47b0aad3ffe28285031c49))) (q (ReplayFast.packedGroup 6 0x14e47958f8b0bc62c5c5108af5079e16fc18a91111542448c1d783851bc945c6273853922e23c2c79a83b5077e03741af86e91e3e2a828b8d1710dd20efa0d5c1ab131d36d634986d106fe3da20d5c0ff1b6a0ca417f839d0356287c2dd8315153e3d7c3f6876d0fba29da8bdcfd7070a0b828bcc6af0fda02ec76382f71ee13dee20c85e29b8301c41024db5873a06ac4c78dc10d0236d44a640d981b20b326dac63322f20a6414f860b1472287c53b85fd0626370c1d88db506f60e0455d8fd5153d37064a6916f131e0e740d586330d5645e414c829f0c1628e450f85fd0b760c4c6e08f7b1b7945e631986ab22c5433e0d781b100aa16c22cec0f909d23be42ce90cea2ef10443fe83dca2eb25cc4c08d6f130945ce5148a311ade28d28b8c991228e2af28b7c0f902a91d9e1c38766a2db022c10e41ff80ca06a40ff516b8302061412951698bfa33728b3c19504a5459626284c705f5388e10381ff0b5a388a78fc30b1e3d458e37583bea2a316ec35891510fed458631986eaa2bf358410e515d8bde18128adc5690c094566374829b077d3f561c48f0b056e3f528abc4c5098e0be28aac04700e945261898caaa28709443055059a0b20952899c2012266081a82cc56120b144f635586eaa1ab158c2b886049dd73bac6d08f8b0d1e0f727f4c42908c6187c589d05b0dbd1c263408b128b9b16fc38441ab83561bdc2e648f988c641022e6c98f03560c2c273815501ba0e1478f41ab82aa36148a481ab12de36140aa91490356173447e82a522851b2e22f80d08b9b06ac18a84df01ba1a4c07c88f90a66452c4b9898b12d20d7c0a086d11fd23fd4219c8051c721a1421984a086a702a47de41aba25a1ee4763915503561a4c89e41ab829203fc26f80dd225a1ef4397812300b63d6418982ff0f7638e43dc8ec70a660e2407c82b706a61b2c34986db070e27cc15082b7069e06140d5888f21aa128c34082cc83570adc1a7818505ea06ac4418e4121aa17328aac0ff225a1ee47638693225e3d141c38a56a293263c6c28155229225341529143153d45268a48abb01f203fc27380dd02820dfc3688f97100a202c39e8169012e38e453b8b15014214d48038685161a2bcc2139116a2a7198c06651518e623d6275dc7391d75453e18586950f6a1dbc70f82e10d020ab4167514d8a7614b28a5c2a507694526490914781fe3d127f0c3cd093a3f8247cc5330fd623e28a2c37d1fe91806300857a9cc713147314111828a04428a1c3151e1545061bf8f2ea27f025c88b513da25e0e1c526513986520ed2898c6931fd136168988add22722c6c89e8d8501f22c5a6c2d13d0286361458b513d82aa03747bf8af4a27344e458d513b81f214ec812513982aa03d407491390d2a137c299814311e223bc4a885e50156007c1af838b014e2af40ad86d10a323fd488b8463161d44e67688aa09def13e477b51378b32404289ac45908ba0fa42475133809606da898c9df226241d44c85131963644b43dc8ec716361a4c897838714f124be236892ea25f3c0c36d512d8a663ada895cefd1d6d44a62888164a24f0a0c48d415d9ad20572892c0ff1d4544466b483da921b16e42dd890ca1830a0c349861506e2430280ec61720394056004800b01693ab627884751d591fd61b98801096a1fd27d1cfa308953ad605d8ec720293a7e1b98e9f0a223ad2168c19502021a543da876f2222387c17080dd0d020ab41684f1f82023c7a74ec3591d39440e0a083651e652006349837307563ccc3bf8511100140561b98fad9f2e14447b84f6d86ce3db48864da381763b1c0b285111f2d368629c84e9220535be21483e31f59357668390151ab935a607a81549ac3051c0ad42bd857a35bc6d183411b8d0af615e8d69067a358215ec345067e3682083c3c9092a134a06dc2bd020e036a099c4c50265055e28d852b02ad448e1e785bf1bed2e4e5c98ded03b234a2890c18703060bea88fc52b02b54476211841d1b4f164c1ef4d759aea369c1a08dd6927f11c4232893e8d0b124429a878c8d071a1434182b10e021572203c46f0b72101a88dc6930c261b7c78a901c864704340368323026d19f616982cb0cfa0b02423c8471092007a42cc85910b6007a88cc53b029203e40ac511788f23e527d6c6930da2184c7d6511589e211d42a94eeb8a7213a407c8eeaa22711f42a984c3098e115c294816c822714d480340d78226035c00f511182021a5427387b50e5e1dbc7af812705c616dc02d81a1032a080a3ecc2450fb11c6e0e3871a9dab137c76a440789ae101a3c8c4d70f2143662f790d895cb2b845724ae388d62b8a401c69b100541a62f79068a02b088480a4989930e26227afc4e71ebd3e4e2738f92a03714e480d4119809204620c7c087042905e60bc818ea21f09343e350cf89d2433a886c6d106ce3e5a813c45b08b20fbc81345458a8a11cc3df87e30c99435615b8199032e4352885c46707c611223cbc4290f2d442616982cb0cfa1a42883c14f02d944161e3853b220703e42544aeb88522baa82ec6d120b93b9e14c825687433b9c1cf83a1190144063e6889ca1ff138426d88daa1fb0a9487dc6e5077d43e614c825aa1ef21c446b85fd11e13a060768e8096c714ec5b150f589d214dc25350ed879615cc1e4856d08fa43b2879c3c7079215b42b284f10906) (q (ReplayFast.packedGroup 6 0xa244c880f189ce29d4715406b80d603c40984a1d943a0a0c14489f2943b29e413f8a208ff32af41418a568f03401c2a185392252001c06e8983029203fc2738f591d821cbc38680bb0eda1e043fc83ab14da40ac141871b152d1f9e1ce8a1d12e51a1e1cc8cc08b871a1c3f385c2a3030a14741517f84fe25a28bec39d22f305841cb476585621d940d3517587323cf28b9c0dd200945c61068356a2d316340c9515b81ba44a629c8f349f7f11847df512789be0dcc34980ff1d6a3c0c779c7b91de63892473d06f11ce154a891c4830c1d447634a810505c21dc4772873d22391be637c87ed0fee02ec772911d9de63872803c36f06d629327d0c4b51f411c6e34a830506d6041417186b107561c6c0b34ebd860a0c444b74e8386be0eaa71ec4631d0527f626f83051c791abe1b986ae907b14e475e46af8d26200425a86ae8f2b16641ec451387d211e488e4007a0ea001a0d5c6931d8e368c4fe86de800f06ac003815d943a23f450e90ef0d5623a44c58fe512e614d42488f8b1302138c41e88410a7205048868513100a109c2148e39130a401c49080dd02b91abe3ca86ae886317dc218511b9d8e4432877ca1d12f540fe2dc8f5e9df313a477c47ef856e1fba815c36f04fa0eaa1fbc3f70dfd1fbe18b82ce8f2314d42dc90070f2238e425d87ef1e1d287650e8fe582923eaa799c7ed1e1d3a7623a83e909e23f947564e558b32163c20d4d7ba24e254250eca1d062203fc1b98fad0e5a40fc53ac0dd02a9292e18884e70d260dcc8bc4a1d81fe3d1455649fd812e184471849f18f1a1cda490c47d205523a6822860f11cf121c3764007800e263a3f2ce5502711be634a83050d5d1a162c785da83ff0c5c0ca829503fd0b46214868480870c443da872f0ede3d7c70f90d71d260b84171867701a6010a0bdc17b00821d32071c0e314ea0a244f840e384fe0a0c50e404385621d940bd4007929a446c89489210676446c8ad8a4b062203fc021821f22320a5447488e7153e29dc58a869505a243bc39c878121ae1f940b383a701be038409f809d000e0d72021c1b92236456c525831101fe139c47488e7153e29dc51c869504fa43bc79983ab21ae3a4c285813f0efe1e0405d87ab0f6a038c0218f5f07ee1be2490d11b22b6292c18881ab02c21aac1c88e9d13fa327c66083390dea0a5c8b4892093fb05841c88a4b06221aac8b88339224627f46dc8a5504fe1bd414e8d7aa2e3292c14a8abb22d30c4407f8eab153e0b4439c515ba2360c440d586ab0dde32ac18b91289d3b2aec74e8a38a2533d0450f512381fe440c53b827f143d42ae1ab90ab06a9446e0d58adaa1df0dac396872f01761db43c0816705c6099c1d54a4b86de0dac52550df86e61a4c3f687f901763b1c3c286df1f2e0eac13591289f5b02ec7638fac8a271b44289910ca03b1194050901ca0370a541294f3781a2114c0634f1f8abe456a354c56d0aee1aa40834dbd8aee15cc1e590ee9b7715942b685da998b15b41e485730796437a584c4210cbe10722b7c5670ade060c0c085db04011d9e22e865708ad06ae83a81aa8b9b011c05a43e186520a4c1df41aba2de06ac1f085cd1f1623f22e6d16f03560f844c58dbb0c661aac4c085b9079e44442e685e3198917368b781ab07c236ec4c59111065223f44c083cf08de0a7c1da835f0b9a11f466145cd930211bc8ba89851e163ec44b743e18b9a0f846dd85390ece13c488a855308be246c1c38b088ecf09ec78f8933123616e43b345cd87c2139c6dd85391b7a173479b91150d260bfc4a28917062a184c2dd891f0d620e143f68ec70dbd3cde31986ab0bc644444a3917112653c7e23789328b9b0f846dd85391e3e0f8488885cd126536f61f08dbb0a720ca46de8f1f89e244542a9845f076a0d7c584c9451612246a2d0c0390b4136f619480ff09ce081c1da835f0b9a3d145588f0b1e6a2a4c06e8f1e8b9b03fc4a383cf19420c2c7a289251e16247a1f0cdbb0b9a0f82584c0a1223517363198f8b053214e430585cd0aae406c22f815b029245a48b945cd9f160a7c14c91110c66182c35585e30a720ecc2e69171142228c42dd83130bfa36f22e6ca1b062617321f0cdbb1f164444355863307c2178c273853916120bfc2e69171142216ec6da91228b9b139c50d8aef0b76017c23786931b6a1ac42e68f3715712c267c591110d5618cc1f085e3161245c450885bb062635f41408a64a2e316e481ac3cf19892c267c58b0915dd0f867c583290a720ed41af903515de0f84891d03d15610f86349849101fe139c0a086d11f2e2014403880b0d0a1bfc39e842708520f840b48aed012e11f422b50359f160ca41038539161240f41e7849108de03fc273869319863d1423e8ab50e220f8c81a4b098a722c2481e8ab8961311bc1da835f01fe05043688d6f1f2e2c24405847d0e7a05a404b80cc840f0f6c1ec872b0066164c1034dbba2e236ec47e82a5132136ee8b8917d1b76254429c86e91f52155c03d866d122e45fc4994dbb8d560a947c59123162e28842f18af5062616fc02f83cf1b763e3c5bf517da2e20a8414f8950a2e345c447e85391e5626428b8d17d22e20ca44a885390dd23ea403d8917207a1a4c07f9183222246047518ab0a30703fc7518ab8a3030f3c02f8b98a2ff16fc02f8ba0a2fb45c4891c6ab0652) (ReplayFast.packedGroup 6 0x59c0b284bd097e143c28884511e2a1b825cdcb9b10050cd619a90e89ee714e47954f69890e3e327b2c5ef1ce93d861b9886a9e730434351832722413af60a086d11eca1532435cec701763af23d0c16702ca12d443545018e7614043cf84b1089d127e26a849e8227135c08945f78bee45b2283c4610f4103de07b85069e3b043c81b47ad82823b1c05d86d10f593c261c386151d693bf62d78e909de73d5c74c4ecd86e63b3275ec16502ce144471946c78baa1b1a75ac7b9068f02ec76386dd0dbe14441a34e9f86e61dfc3c18ef51d8e3b948078e32979f08fc5e74e998f72152a749cefd024539666958aa2995b0c6c6564d538e5a1cbc05d87bd1aa539467db844a9c630c1c3ee4e2b8a622c6270ec3871b6b185478186dd1016368e772873d1aa73adc2828f709a57138407f83850d360f1478185051c4932b635182cd0d821b0c2ca84c709ee0bec72c8f089927174c20f4b9b9f8a202a3ffc05f0ffd29f61c38afa93fb03fc0b3410389be040a474cf0301fe137c3498fad1de5239e04d861b0d651de618b8765832a0b2a39cc37b14f91cd618884ae8cef0d6433b471b892a3f8a37cc22f1abd170e2e189448cef09f41d445c38142246a2d2c319059513fe71f852c87eb0fd418284df020a0dac77a83ab13fa1a541ea8289050e13fc2a4854d0a0a191c39a8e1c89ff1a5408287b90f7a02ec3b687b51f66059c17186b106ba01142d390810ef10fd626f86f9060a0dac88e8677020a3bd41d586950e36152470d854d0a0a13fc70e87390f6a1dbc37f86b105c60fd42c085a5038e170a38dc30506d60eac34a81050f721ef405d876d0f6a3ecc70e81670e360b8c358813d008a099c14285a70ec91dde07f90d6893f14c424f45d78bae106a257c4df0b721dd423987bd22e612ba3a7c7770e9d044607481108fab14cc3ea486b8a0a151a280c73b01761e7c3dc85008f930fb43e448698a1a442a2e3c5c7083d20fe26f831322a120f64fc85bb154120ee5cd8d2b037e354a400c5b90a891fd61a881688fdb14cc7f447eb8b763d82384c18703020b2c16680dd0e111f9e0a482b48f230374093476b8ed632aa3c0d0d11f7a115a3b1c4730ec51dd6239854c8ed745fc64841038fda040c3fb47638f72417a3aace2b1eb2141489547078efa1d52380c3e320be1ee43cd8fb48d9b3f2c3c146af8d261a1c35885031e391a1e3498f6887ef0c4407f84e30d263ad41b98e250fda1cb47b885090d623a4c1fb873881cf2d4462d81bf18d90276073809c8d0704141b5816682073b1c77281028c3b031c068809708be112a1d1c1c521190e7e1cf83a31905168e1d08cac8abb061c0c2834e87ab0dbc76e417f80d605fc83a897a865f39447874323853a096a187c3e308c2100a156c0510369082e2cc8597094d05fe035817f15b6046c87741ab832a0a5412d417f80d62b3489687b91d8e297c0aec693070e44ba0a8c52902b5036e33586f481ab0ca414f916281330a641da407388de1e42035c073013220f40358ebd01321e04039409980e6150c0358099073a05841ca80d5065e3a6410540d580d601cc3f387cd228e25ba039c0db00d741d4039806b06220e740ae898280e701ac188809906e61a4c1ce86ab0dde263c6608073192245f44b480d50f723b1c36f861511fa0a8c4c840d59c3644644c5407380d61aac1ce86ef22fd01ae04c8317073a1aac65586ed00d603544008c8101fe0a8c47e406b8d560e7404c831719561bbc7b984f500d601cc19183db194203c64a38933079e24f206ac099062e03c415b80d501fe25a486f827d1f42259434090d281ab026418b86ab073a32ac377869306e60b54078833b056e324c06a87630eea054413e815d14d90546349835d1d3d03c61ce8099062e0dcc8bc8c9e813302648c280f1013205444fc87cd13fe20f404c89f9073a1aac0b0833907323a620a8c0f101320dcc3498151075620043fa877f020a16fc7638a930dbe06ac54c861f1499054613f891b01e20e741b980991e8205440bf84f50d56239c13f8a4d0d260e740b0810522f60ab48ba417f81e20e741b980990a8605fc3e6820b800e2a5a0bfc6930d5629fc49281051d763f5c17188e90f6a071c8c18ab882a31a4c355896f11fa041475d8fd705c623a43da81c72306262a081d00f1f2d03c604c80db873a05841b986ab0dde1a1a04ec15101b50266078830f0622258c79c80f1061e0c444b18f7314361364435886905aa0dcc349839d0d561bbc50f8e1b0a621ee43dd87eb01763b1c6d18e3913fe3e5c36f82b70a221b3c3668c9b13e6058c06a8099013a187408187690ed61c0c341870707aa127a078c0f106e61a4c1ce86ab07563db440086af0fea1dfc3c184b501fe040c2c08ec71b463b947cb86df0a061b3c366854902fe0c646558f390ddd05fe2d18611012e0b544c7896312e620ec41f85bb0b7e0adc2ae899113021c042408e310416325c221898481e305fc078830f06223ce44b140f182fe3ce40bf8373225205047a284b501fe03c46da89631f5216fc4c0512982fe44a42738f411d6a27fc396915b1eb105fe1ce86ab0dde05fc8bfc3a5197105fe355839d0dde32ac18c817f143e449c4b1417f9e8245fa06ac20b01aa05fa8c2c30f060a27e28c1c4d90d6144a68bf8962a05709fc1428a2481e340ac0788962a057)))) (q (q (ReplayFast.packedGroup 6 0x268c83a89650202058c5188a3f02fe1a541858e8f13ca0ca465586e9147a3d5c799486f88e228ca283c86f1452141c17f814320ea25940808f6710163b1c7728f77146e136c70d8ec10a7228e2437c50705fe246483a8965020221c443791191fca289451b8a391ad2386c05587b90f8a0d7c1c5876d1d8e1e145158fbd07561a6c13486de8a0f41d44b28ebf147e1a541858cab0a0e1bbc75f8a3f0d2a246483a896506162c8c273814302023e8429c8a31146a0f8c3d58ec08a0f2464438886f1ad228940558a3306be0e2c7188a2914721b447d08a310a0e28d275fc91902c612ac51c8a371c361f143c28e3120ea25945158303007628f42278a249c63289483a896502021a6c1c18ebf14523d9c403880b0ede3b9471889e5053e44ec51b8a331fbe1fb422f87b314693afe512838b205a28cc05787ed146912b607984ac9d431a6c8044e9f89723afa73cc4f50dd23ac2593c9a3147225947f588e890d704147eb8fbc8dcf12ac51b403b80761b1e3638a2702020db434d8163147212ac51b8a251c361ee43e2876d1d8e1e1417186df04d20eaa363ca2502c628e427083710d8e268c74f8f031b460eac255880b146e1b7470d826b10d61ee2363c11506e2058c51c84ab071e28dc5148e1b0da21b1a01dc303144e00ec4d1838f14521b441b38a25022a058c51c84ab146e386c363c7b91d8e1b745938919040f02bc722403b90de21c417f8303144e0c344f2816314720dcc7818da3101612ac08886dd146e184470d87b910d6025c5128b27123211fc7c090270546081c03480f5007512fe27986e30d8d058e48c8a3109e63da451e8a331d2a11f451a86e70c261c441f18fb11d421e8c3cf8a27097e1cfc40486dd0a221b445148eb902c6268a373ceaf0dce28ac1b88a24946328c47c589188c3b0c547ea430f861e016c30e43f19cf20fc2894c6a309a531a663481d7189544760808e3096af2dd45b281bb16ad437686e82cc877b0a941de4dc1853e37020e9cd3f03a634e27b5c05f1ed53f1e01b83da88ef11dc7e34b95879e2e523ecc43b0fb11df622b86308e4f18dc2d48443014a18843be8726a22717ec63ccc7917762ed41188bc099ef00c467b4c4da22631341208c70a22708bc1158c52a2170b1c0aa50ef83e21b0263bcc77045e32ca63cd0ef18f208bc65a50ef848e08cc63850e999c233643568caa9d5708946384e339776088c5da4e258ae21832382c7051c4a31e41118cb49c4b08f41138c708e0b31bc64682311905034e069870481ef179407b44b986e60d1a25bc4b9096e389239bc8050e6e1b447198eaaa04b317c62781bf168518761f184290c393e1e30f8f869d2f3a5c7ef40ef8a7603bc81250df9c8a005c00c80b6a1af1a8c17d4fb58d263ed27cfd0610c3e1ee43cd8ec71f3e442a09ac4fb066604d2868c109220d43361c38164a0130dc43f64f1389e61bb272bc53308c64022370c37d0c3e1b44370499789ee108a3e1c37d070e265a2f5d0392079060e0c3818305e905f62d485eb04e205f22adc7510eae395c2ad87c299d707f42ef483b9e2633ac0e6883a9e2706240ec883a87ab185478983d4a14f163c302467786c619da090c1210a91397672e85ef1d12086a679c1091c8929062de8930868b08cc67942db949e26a41bb8a4284db0d1413682db14813b1633782aa871f0e3c7624e4b8a72392a846c6e320dd3a1e2ef85dd0d463a1a006c00d058107ee097802f03f602fc8aa50818b120914739505784d218820b7c79b1d8e39b425d86d881af053c0b78bf301ea035c0ad808720710ae62af82b8a0970e1c474503787160ee2596cb2d219e3542804c61f0852416c57d4fef8d9a0ea2789c3470efd3c1e3718eb09db3015c0d94ebda19a1522759c10901da0ccc76c4e97889a1ee23e0c4df1e26443217bc77f1d3e1f0476384b305ed3a361c98e968f5b045427645e982020c2c09245a386063aca1d0cebd0f5a1ee21cfc5a307420e7c64e42738bd209ca21bc43707f60f0a304c21f0c1130862b485de983f19847464bef9e0e0e620afcbef191e057c6144bef97de09ac13c8c5e97df30841348c1e97c7004c00580748d7f2f8c82b824704622f2220ac6bf082a178a392c02717de0182042c0850fb60294392875882fb069c002817c9fd30c0c804414b829605b27d1c49b079e44445a44fa188fa3e82780c0a106de05947808fa29fc733048258c9a9f9706fc0e88d3c9f8b2e2c1fe8dd09e630fac2104ea188ca3cc26c9cf1f1d192fbe8538178979f137c75044ff89fe366431d8d9289ff18fc31e8dfe899700fc264c02100c112d6043821c880b2fbc5e74137896a12f4202410b8a724092075c131026e03ac26484cb021613fa38dc54102861c6a3b3c7671e7f3b24886476789be1532226c79b1d8e113218ecf990be616bc72d86311d22004c21781b30ece0c7268fc31f1e7d341e02581e500f1340667f8d13038e33925f9c14302e12fbe5f78bf3046a08dc6034bf397de2fcc1208d0097df090c122823917dd2f3e6838bcf1796091c6804bcf847a2f3a683cd0717ae08ec68f43f18b620fc27dec69b05c517d62fa82169f6b0dc47f7444f86d23b72226c44f089a12ec7cf4fa1815e444c28c851d08ae133c0b640438f723b1c88687c50f0a1db43de83110d2604041b682e30dbe0eac13480429e2b) (q (ReplayFast.packedGroup 6 0x1c4298e4519b2332c33782d489c70a8c230842911ca0f8c19d85730032001c42982d51c8a025c225821d110a1e8c3c2867722ce21b216ac8e509c6131c07e8115113a1a5416a910511b50ef603a841c86c3041c45d8361116e0ef419d87a886c3041c46c87770c020d823bbc4631165180629988b286c322ec34986d109be0d822ebc4eb22090ef60bf884a874313a488243619fea0df443c4209878e0f2427884810bad041e83a83a106c223643688209116e20cc40d84e1077a212c08388950d360de445b88d9116614cc81988b90cfa23044234107916e1b4408a810709ee22c41f1846709da39141af80971f0e21e21ded07506c2082441983a10eee22da104c209105a0ef44228ed110e50ef6104882d1026210c40b84e111b20ef4300801b17e6221c04b846b0c263a5c2558882877b0de434d86d1077a213c23188478a663fd21dec6e500360cb41de484384120e84442482d902608241d088850eef0dfc0a084e11ee202ec39f87b9101a236434387770a99204e1049075105d0826409856d0ae618c400c88d90742005c41680bd041109862b98019043a15b400b81b7073630fc6a7826f1ae1082630f882d0ae60cec00c821d18f630a410480a104c2210c14c8c8e905b187c1be882d071a32fa416c61f067615dc00e856d002e0b040db832d105a32a464c82d718d520b644e837d0da2395c44d48138742208446c837d0da2395c40f47b3997231f41a08c9a8e1b385c4a346018022007400c801710b10e861b08ea911790d86300884106c20e8429e90db11450d8638687cd06c112de29a84b687430e8430088390e1a0d8427791008e1b0e84300833b0e1a20e43d4c541092a14e43c8c1431b790d8646c83a110a61804415908d10aa005c00c8011003a14f486d884706c20e7419d85730ada189c1ca8613197d1c9e7648fde87431c9c1d0885a8f1f0d9c34343a186ca23641d0846b0eef233447847278a82180419d85730aee210436b90db11463d9c4058ee50e4e14bc38d472791b24184465854b08be11ac46690e312a11c362a0839d0676436c7464709822a437a25bc3670e6e12dc3c6467d890a3fca300c8d9067615cc2bb867d0da20d9c42d86d70e3614e447588d71cae223a201c3e308ce180409484030b060c343d746bf9ff6336233ec8d906ca01f439f880d0cfa1a1e3688f848cfb01f405d87b9095619f487f88eb1c36153446688dc8cfb236403e873f101a0d9436886dd0c2613cc78388f08c5f0f3c5cc44ef8a42436a256c68d09de12b2291d0e70d7d041e3518541022a041a28fc5230a3e134a300c4dd1edd156630186008983179c39344a1806a067a1f3cfe109410f4e63b8bbe868714e42ab430f8da23e5c76490428037006c48d42d587c612441e787ab09821e3c3cf830e80370e2c00d8a56834b184c66f401b803606947548a76834b006c53b8f731f421b440bb838d0c5a29ec53c835f0d26139c7cb880710121ed43b7879f034a0ebc526810106161fac7af8fbd1e1e27cc2db81a11b8229920d2c55905aa0694523903f14c10b56524903f14c5069627386130e22291418587eb1b8a0ca44f54177a0ea25a200dc2d5034a1a5483a838b06be006c536817708c6117c3d98a7085ab0b540d2907507160d7c4b48a5714f6138434d8f6710163b9400d8a6d02ee0efc372834280370a7c14c801a8687117c7ff84630f6629ba16ac32d14f60ca417f81a520ea0e2c1af869509be25a452b89f302021b447b38687100e1cbc3b782e302aa07343c842af9e9a3c120d2c38d149905de5368a5712d214cc368877680370e2c1af888f0c5e159c007881310ba21d434d86d110fa41d489d882d11020f7c080830709b6006c1d7832d11123d9c3438177100e07043b78fbc82ef06040c38d0d030234841a0904c803714d426d8491060e04040c2818102ee006c16a87090cfa1e943d480dd0eda1c3417082e3024e0abc0d2805f068606fc1f383d31a2118be6b4838b14ae17940a1838b007644ec5398a6d0a6a0554074801f02b63b2c05385190a72133c71b8a77209242f43e3862f080a29c4152842920ba29e23f7c29f22711dde2708ff48e5b184c0b746e788d6184c74b46c787061fb2283c8090f3e3efa25fc3e308d2184c81d8f9a864b06f46be43218d460c9425f431d822a39120b1c311218100ee83a8965007628e40b18a3f0d260c7451491250642268a18ec507144e1b1c515803b14723ae44d18389062a0adc48c8ff71c9a3d0c1a78f2b144a0c7451e83870c2a32fa363c03b1472058c51f86930a0e289c83a89650642268c07f8f411d460dcc52589e514523eb4340872d0fde03743bb432180763c9451c403ba0ea25941908a2b0076279418686c7147e1b9c514902b1ed91b9e2838a271d721b1c3738a3e8d8f0c84515907512ca00ec4f2830d0d8d00ee2838a2710e228c44d1803b071e28a201dd07512ca13841908a2b10e200ec51e886f0a9a1ee47638ed7144928c683a8965064228ac438803b147a28941b78db48dcf1b9c4d14871864228ac83a8965147e0c442a18507144e1bbc7d346e782fe0c8648c86e7145241d42a18507144e3b445938a3f06420e244d18965229628cc5128a3d1e1244b2373c507144e3b444d1907512ca03fc7678f450a621b9c51f45078a0e268c83a896510e234ac51c48718a0e) (ReplayFast.packedGroup 6 0x3b9447c88d6836b0f1c1e4841b018210820bac0d5115d05be02e88d90d26235c45e9009111d04f689e805d80ba026e06a8fe5115d017647588f51052017404d813d11b2035423181751bfa05ba0bac61f10ed04f647a882900ba026c46c84630a6610a40da82bd0d362c4c34d81b5027a118c29986130582138408085471fea1ee428487ab07c605d2160c13d0582137423185330a8e1ee43cd8aeb012e434441742c1905e221c51d887a857b04f475c8872836b0d7c09e84630a6640b473f882f012e13842a387b90f361134575861302eb0af443d413d88c614cc30f809f0fda0d7c8168097089a3a6204fc4630a6612cc25d85471f6e39b204dc09b11b211ac460867d11a5026e06a88a711b215cc2b6809f11a619f445f813d116618c443f861f013504f682f87b90f363b1c43f861f06e221a457d409f81aa229c46c85730ada18cc3098627013622cc43f861306e2027c5cd854b11361ee40ba80970899027e2a185030369026e1c58eb9197e21fc1c1889a80bb017442d809b10fe2364469846b0581026e42d85770aca15cc2b688d908c60eea02ec82911ea236433e88c107c20d8c46c80d511ea20a433e88c107c20cd402e88f5105219f4460809b117e22642998ef28137236433e88c10582417c3dc8f5710e5017633e863307820da427080ff0882026c0dc82c10c3618641b98f030a9a368c6a987b90f761ef44058f611d9a1e643c9912f013e111c2228505027a1a5c43d881110fe100c1b0805d08020f44473409b81fe13841e082c10c3618641b98f030a9a368c6a987b90f761ef44058f611d9a1e643c9912f013e026c22384450a0a04f434b849510c6218440783610806017435983d108011256186812900be21ea220c2c110f10da627782c1105d0cd633e8441066a0b0443b433589ba1b9415283690a6623e43dc879b15d6028419a83bf066e20ba19ac6e516a60cd41c4885f0ffe21ca1f0c3e1092a1c041b444958cfa1106160887a87c319f4427870110990ef682f84b90f710eee16090c686d30b0443f43638c3e21120b7c5330852416c0b786d90f7212cc2a343618f5e160c2bf844085ab0da477142c18142187c1c385011e290af633e888684c3028486641078b7a3d7206ac10701aa23d20d2c69309be1b448a240d581aa41d43499125108103560d288d901aa0af41308e7910a60b04231884e85830f1c5b188511cf2214c29884d90da21a4c7fa837d1089098606a82bd058220ac42282bd0d26139c06a81a5067623642b980190ada005c370861f06fa02f4318880b04c23b9418a884f077e23e43748852858306941528814857b069446c90751e4a3b440a18541067612546de86d10a5e14ec4c38693114623ac46b83790cf106d64758e5711ad035619d849501aa14f429c879110b5035646c80d510a6215426f86d10c263e6c4058ee511f2213a06ac1a5020e006400b86eb01aa2fcc1dd80b70aca15cc302833b003a15dc76882c100320a6410e90f7057903562b98541034a3b4416a810706c215b400b81b501aa1aa4313801b02d60eb40af43618ada0b5408385650bba03542bb86eb220a1a4487442d5a27603540d283291da2041c2b9833b003a15dc16083c70af20f2400c85650dd61a441df83e1053e437410d848d083624ac6ba40d5834a041c19d8019002e131c72280b701aa15cc00c821d002215943028ee7033e0826291803a834b0d841de8209093a0b5408388d90ae615b42578363096e189c37981a4896f43cc384881486c7001c46890f3103d0d861de820905aa041c1b0889d21e620621b0c3bd0412127416a8361020e12bc1b1911b0efd12be41190f311c50d8e1828363102e43cc4754481a0823f7c46743bd91b20d841de849c86c70d8c76e420991b20d8424e8209077b1d9c23188d68413127416a8361077a082441c8481078e3ca443283111eda09fc4424481877a0b541048820877b0b547d48a3b104108267c583c700220f2400b84f1041212041de449d820e0d8424e88e511b20b542eb88df1c361ee476386d106ce2bec445449d820e0b547c5882488cf214c225c00711a10b5608388f5089623ac2bb856508962364083836105aa1bd423388f10d2236ec1e3846b119623842dc8fdf1bee38343de849d189203b442083112009119e478810711ea14ec23390f11081119e29d831111d612bc465444b8a7a0cec24a85390f22150c16a810708962154476800711a5112e1b0810711b2112c463878f10121e7c38888d488972364225884d08d235bc427444b8ae60b542b68627020e36ec22588d90b72184c66b444b8a86001c45f431d8ae6159430242d586c2041c46c82d5063a041c41285390aee0cec2b986d70e36150c008801d0032005c46b800710b10c76243853d0676125418e84290a7236f430786d10276050c22588df096e215a225c17f10b50c7619d853d092a14e46de88d502fe050c42742d586c2041c46c82d5118e231426f910d10163b9447c88be85ab0b5422588d909ba23e43dc879b15d6025c76385330852119c1b0810709c60c747b3889e863b180418e88568c030504780888a82e704540b944e389ba3cfc47c444b91b20b541b0810708ce137446a911b1d090b56468810711b20d84410856d0aca138c2f0886511ca0b543cf880922190b5647285bf08c210a41f1844b012e))) (q (ReplayFast.packedGroup 6 0x43415b809d05f6007c84c820d0b66147c1ab448d822e1fcc0a9917088d33d4464840b39f9e02cc00f440389f201bc28943f1850236621ebc64319950ece34d86c6874f44d4246432f85320cba1a6c32d21f90cbe1c6831507690c4e2ca859f0d890bce22e805c85e30cdc87e42ef89a2131c19885d50d89057e1b684e1074e057c2d141cf870e18541a3415f8a061b3209ecd8b07fa2dea083c46906260cbc083408ba24613a429b82a522461e9c29b8f2b02be411409e83b30532022c2ce41cb8d2e288a07dc0fb039634741238bd48397090c1228c0481f7305469782411bb1022e305860f08fa14dc89184930a7a002c0e781cb0a46022c10a867f0a5a0d3407d41cb8bc6072c4f241cf801213a4249853d219e06cc2d882ef01f703ec165413da2461e9c29b8f2b02be13a4249853d1dd61ff4063813d03a2073c18a90ce83a3096c1788252839f178c3058403044e27944f181d116f22dfc0e78b5c827b14dc2748eeb0ffa448c3d38f2b02be178c1eb8755027a096c178c20b22b904f6305813c82bf14dc79584310c1e11f43d384e922460a7c194856f054a36841788ef90bfe00dc2af8561094e189c83e80c105e6187410590e50fe2182c10b822702be28944d08cbf0b263212179c29f22650bc6152868f22ee388a0afc4e9092614f43168a2502be0bc417983f0854b1cac1524775800e2672343c37f0d0d041e272805f020d1d9e30a909c8eab356c12989e48e7318943e4472788da417a390c02f0191048627081208e3714741ab47118d2a2f3a384d09b212e031a37cc0410b4e408a132c2651b0e1be45fb46d787961b5a359c5190a3a0232132c6b31ada08ec5f5425f84ca354412f8d3684cb09741328d728e030f241e5845500b91b66801819e892b14d424a46d7879208b402e410382063cb2359c2250446302a358c0dd07a11006063801300160d162428078845b11fc22b4227844e08b2044c215031e02240b6422d880208b41228344845b2f2c1168bde8d5f1a8c17e46a985ae32520e5c1cb18d231820e5c1cb194a06f462b41cb8382072c6284679a0ea0a6414988f705260a6433c89110d523c9447f46a985260a6433c89111d522454003890e8cf30a6414989070536244c27086a911fe19e44a38531070e185475a85488cf34464485890f0cf21f52354c2990526241c14d89131da2243c33c89090a662e6a352c7271dad1a5e51085b914211a462388ec9208119e64898471121d18863e189e68c370b0c0aa461986560ca403d42bf857e125a0e8c1d103aa076c68241d19afa0744689444b8aa63c4c2ab4401844e35721bac72f0802037422542db935a0b6c30c8375070226ea30cc739135d18062f6895d061a0c044b645ffa1ea28bc77c43c38b0e00ac1e145ed8bda257c4ae89608bdb17b44fa830b141917b6181895d13ed17a62c281d91c2505ee010817a86c30d845de45dd9312261c26a84db1319164e131826b18e612d4612458b8b162d9a136c26d18d9164602f8732894f164c2c884a68baf137c26a8b188b17162c6a345d18b361ec22c5c1d919cd15e619885d08aef10447c745418c72179c21f85fe88a7114c83d44ef8b16064a271c26321111366292851702b5135e01990ca897f163c32f85de874709a41d144b78ca617b431544b38cb21bb211cc5a9210a1c1c3104227844e08dc11f822519f5089e1138bd704422fa2113c22704722f22257c55f0ac218a2254c19d04b11276249914c892b135c79344819ec21ee205ac08701690f56482837307a90bde23d8f8c84ef0dcc17b408584ee021216dc9ad05b5113626f86ae8897139c2f444378b0e10da223c53311d511160188d0683df07bc8594441998a0172218d0ed00b9022e0458430880739242b48e74880304048a743e1830639c2039c4d900e50f462708754878313743ba43bb89c23d62192c64b16aa3f7a0efc53b07bd077681281df03ba312a0efc1c503862d5a0eec1cf18c1071e0e381df1c5a07740ed8b6a83bf071c5b28d3903be34fa0e3c325077607140e38b7e87770c945ba81cd1af90c960e181cb03922de20e9c1d3064a34040e181cb1a09074e1dd81d3039e075c69d43bb99ca338c0ee8cec864b06ec0e0832486d32e040df8d1686c7118c4a0414d831e05321b0cccd087e330a19ac58920d905c666d81710c7218f466a4171991a18d4645414d82e2053410a42c197b62fd413c8ba8857b338c6848279185906d606690bb018d028e022808f01461c8438c417582ea31ac1318c5c82eb09a412e8c7a82cb318c6418269196d053e66f8cd30c6e337205bc38b015e40b204dc0a106de059202ec14f02ea446402e80b7013605d42bb86ab0aca1a4430e86f71145026e04d80b7089601720a7c05d02fe02da06ac4f11d6102de42d80d5016e053c3d488a8829f02dc475885b029e3eaa0b7c79d100e12fa05bc85b02de017406a88d9036a02dc4528ed111221a543528876854b129c16484a8827b10144f240b78716006400b902d016e06d41c5902d012e0af43f7813d05820ee209ec1b507161fbc8168097057a150c09e82a5076a0b0617f805d09be236446084810d261ee43de844d0f6a187c358885f0b7e21ea15ece21098e44120dac05d11b205d4414838b205a388426381b50b6e137c355856d0aca1fbc2ee82a5076a0bfc34986b10fee) (q (ReplayFast.packedGroup 6 0x17405b882091630cb419b88af93b62c0c0038b1c866f0cdc454c0d70f03110441440d78716035c0aa4337862a0cda358d04b12350cde17f83370f0226e452683870d6205523c0c33709c20ca417f81011a5626ac4cf911d0ee21dbc3988807100624144ef829902aa0374093805b00be404c06843bba2560eea19bc337065625ba33fc985130212141f48780866f22a419482ff115e0cdc4b4867f12c522be19586f78dee264a454c32b12b11b2e02d86ca8cff068c33f48a79cb2264a452c65720ee41ac845489f89c203fc7498eb68fd7277c4dc89e10fd6267a44ec1cf1235226e22f847f1dfe187c4eb4187830e060410743f18b760fc244cc68b05a522460c38f4c911732ac64d82d718d905d60ba8ee89113243452048878c6a3642442cb3917fa078460b42b98ad60ae406c46a18d423e0a346c72b0d19220e48d895322622492301c561033a180c87248819236245c88e891e90e7305c5fe86ad18391e5e2b5857122661974872472d92463d9c48e45c188ca1cb22c3c1c10b810b2e1658f1c88c311843cb4537861621ca08dc30d0235052e0a58586854b14dc152487f804239f240cc57f103102f602780bc835b06140d646f9839a1be22a5c5330a9505ee0e6817a857f0afc7dd86c48b471d9c2d1427786e609da282c9b9228e2a8a281c1b305e90df61b3837c84ef1dfc13b80bb1d8e14142818ea490e339144388bf290fb12ac4a3432588d6185c19246898d120aea43dd11319b921e600389048f2f0f3c29a879690db07045b7479787c61e5a17dc6a3021a0c9c17d47b790da264a343c04b00f114b61b9852c860f0504343411b82361edc1838a8a90ef28340bf899890eb25540bf89788d9b1b44366437d86fe0df2179c2f31f5d21ce34a8f788167045489080b302d921c608a839290df277c0038b0490db260c003895886fb0df44d4486b812e27f2434c7b70bd91f263e4895490bb14e476985529087116c22c84c30a32154a416d0c314b9206e4e3861f13511fc6498805f11f50f2e42183ca8faf157c3eb436386c625223ebc5690c191d762f7824f0b361b623aac75515a918e604085e88b0f2b945788b0108c22c2a212c185084a2fbc41683928797374c5c283fd1b95052e57087f0821f043c0a543c982863c62165c3c907960b2a2a0c0131fe1085e1c48216851f16d476f422b9a32359c1158bfe851731345dd426b8b0e09ac31c823f0a821f5c1474245848a302a0f3c1e710b9098e131828b0ec21d743a28757103521762ca90b90b5a425402b885c90cb157c2b090b50365218e10f8218866b0cd402090a88ff701243fd48618002069a42fc0410991217602a8e86893340f424c485785921b02429c5950d81214679e903c8933358424c45f18b5618b431484af0be23e5473b4843908637341ff8b8290870fe41fd8b868e971d2c68e8b5903c2343a3a5c74b03aa075c5c3474b9b5607645be45c18b4e16142e0874b1ce5162e421858a908f30ec5d58245185d21161228bfe9087210c0e081cd16b1210e68e8b87037e351a41dcdd51a36091460142a589d20a92419c5ab1d2120be009800b00f120b61068f488efb3d2472240bd810e05ac05e45f7a0f217cc2fb877c812b1fcc17d40938126000c04a42398bce08e2411c6fd103d05f63ab817c903f09a483f43dd87e60f722f4c025212217a240dc4e30006384a0c8c19100c11c1e3288e7a86c70d8c49c45a987461c1c2d448198c6a421a09cc24b010e04e240bc59b04a233da40ac5ab03f23dd2408c81108e224ba0a8c51902a104be0978154902703142474811927211cc49440e381c6282456b828114b5203e3a88e6e8fff3f146ee47fd9ad22c923f8cae315d211bc57c47ef88de24da3eac007126d1f264ba800712f11f0e2f785f71d1208723d8c14113e11ebe555817f13751ea656f817f13991a1e36882d1100a1a1a3d3d113196908de11b8c528f472fe4687822b1ac5144e65a851318a50aae10f82aa8f3b2fe468782451b591e660e28cf08417087c10547918ac638923c7c38704c2187c7ed477795ba17f4566475595820f3c564420b880a356c1058e68870b0e1477047378c2a184c52c43559c820d52369c60521c91b361be8506876f0a6c37283b68d8f0a6c87d46a79af208dc687469f8bc219ca253c2b7094d1a5e23f86268d1f0684100444180ba02bc36b84408d1b3f4412d43559ffa0d52022c279008919fe1c2886a8b5316a482b46278e02409a2bcc68b0af118061ce86008bd300942f443c3887e0f0a15fc6d3057d10de01384368b672cbc59640d78aba035a260c3f31f45011602284c0895b016c41d441386fe1cda11cc44304f208e2179c3510d0d06a621485b28267264c1818aa282630f241e582f2822f045c0d482fa81e70ccc27d868d01e612b409881330825187602e847f0e0117fe26e8548897312e47b045b388c23e422d8c05f061a2d122d1d09f14f1104e20986c48a97118c2a5901e8b3b3e0458645078c3e141c57d45938c3e027c804456f8d460c6c362454b9f6e152a01cc039083d0b2e22b805c841f0b2c16641ad841e08342bd801f0d4e06b2296c37106ce269a291c6a10d3e1562289c245177513e61868f4e897309ac25c449389260bea0afc30302bd129e0ca90d305973d4c165449389a616c476c43579d8e200c48d409d82a6) (ReplayFast.packedGroup 6 0x1812091c0c708821c2482981b51dda1b14316828e820f159c0c085750da5018e0919075020e02dc14c801b076a0d7c0aa80dd00c63aa40ff89db16062c6c4c78a77162a2aec07f83071dae124429a81410da22c34402880b0f1a38e439e8427022605a489f8af283ff12ac0314123820e02dc0aa80dd00c6006c14c8ea9207a3c2c83a853b13b62c0c58d898f14ee2a7c58a8803100a201c4048e390ede1e7c089911d203a2bcc2ce8a1e820f018c255810720ea02dc14c801b076a0d7c0aa80dd062a048c27080eb13aa270c4ef82931355048e4c18973132225a44c584710d49041e05b829900360ed41af815501ba40f478590750a5e14ec08384e101d627544ef89ab137211c430a900c820f260c4c8896912de262c34d861508e2135477f40eb89c2354c75b80ff02461ee402d80bb10d6031a045c1cf0ec5018e05b8299003605541da916b06be0dd403183891f1610c429c8d6102b61ff42948921157e1b4453d8af7160e141c588406386ea02dc14c916b02aa006c1c4808b1f1610c429c8d610ffa018c0ca81ff0571018e05b83891f1614e40ad852900360a64218815522d635843fe89210a56018c2a18375020e1a4c07589c31356274436689d6820f001c34980eb942e2b9c57e8983020e21ba031c53909ea018c0754389816e0a6400d91628707017423c870086eb02dc14c801b1fca458a14dc811125a1fbc4a442938d223b5a06bc5bd15ed02de05b8ed1120a035c75488b881af035c05b8ed11209035e4a680d712a60a4c4928ecf0a6221f2149c0b70866006c1c483b7127a2544896889d0f71035e05b8ed100360e7406b868d0e1a0a6c78582931a3e0dd418a891b127a24cc492846d03490a4e48286b111f9035e35580b71da2006c319868d0dd60efc06b82930b76452447e8375091e20442f18dfe86eb3bdc05bc0b71e4a22ec05b431f94ea044a05bc0b7123d0c2e03d862e85c3038406f86fa816f253405b801b08661384363869b1236254449e83830c2a14cc2388efe81af006c33c83be81a735045b781d519e102de05b913b01a6252c83a834501a702dc89d894d123e02dc24d83e7120a04041858695003632ac375829b076a0d7c6a98da307a23e4c3fb877100463d7c70f82e10b02034a05bc0d71296035c83a80b7153e0c26184801b131e0c2c080831f14ee2aec7978f21100e16dc3b787dd0a6e287c33c81950d1d0c2600d838b07e240da05bc0b701af41d42ee83091c560dd42a487b91d8e209406b872c86eb0c2483a83448613247c219831520ea177400d854906121ef41af8374886741d447e44078c0606543cb91091ec603621f3d07507cd0c2600d830907e3420c1da430980360efc65583090cf10f9e37b8958868b229c4f042b985720d121bccabf0c322a8a1bbc7b121610d1689985db0d0a4162196c4f70d410cae0de8b60865334c46df81d517410c7e1c1837914a90c56299853115fd02de3ea8900803702dc00d829b062a0c7c0aa85e506560ca46b482c7202e1c2c1a280c6863f0ca41968315016e3b4419588fd11061dcc4404315862a006c18f832b065a055406e8f73016e0bfc07c85dd06ee27844e1895913b626e44ec89d50d2604041bc8f670a623b547bf90311e42201440389d108be16dc71c872f07cd0dde7b985dd07e222bc1bb8ef10a090dde0a0899312de260c4c5869322820ddc29986d1086640c21f8c973157634ac53f431f865a254c18f8904875f1ba4822431f8d2602dc492837f0da2050436d880b0e7a1f3448f831f1ee223f20d1c2c704b5006e196801b0652288c2038d690652006c76888f5163e23cc5518a7b12a60a040d1829901561c241d78d3c8037101c7928407016e006c89d83291436287c4ff8a21142e14c423881a513e5006e1ce870d080e06e405b87110532055416390f9202e364c5f983af07e2006a388c5bb22763b4417f891f128e253449e86950a6211c45e74407862a101a386cd8516091a364ed8007160518663e689e0880f45bc05b868d080e186414c8155058e43e41298b1d0bde1c4230cc4071206101c4a78329080e245405b832b080e1a344a5894706521c3430c87f10bc6444449d893111122e52386c539222a248c49d83071285101e346832b06521c340aa80dd0e622a844fc8a9f12de2a747c58a93152e017c20347318e1a055406e868d05fe1cc4003886f13b627647c5807313a11cc634a870d0656055416390f9053245ac34683290e6214e47c5831d1ac2056c57387b710de285c3fe8529020e248457e47318d1a2c0a388c53922bd1c3634686cb91622412346c32b016e0bfc34686cb0532055416390f904a617bc55180dd157e1b2c2a185dd20161c344ab87110f7a1cbc093805b096a031a388c9dd1ffe274a386c0dd1de2264a365ce2b0a8617742a487b90176248c48e8fb312051a361958329016e0bfc346829902aa037416390f904a6150c2ee86cb12de20f454e90050a623c5a365c5430bba1c343cc81011de227643f5899f13be14c43fb85bb0e621c4436581268f33258c4c8898b0b7614c4388845f1c6a0332386c9c30d2a27fc55e883f12e51a3648f8925120a05041bb870c866f00dc34641bb83760cdc7e58798816f3f9405b48bb9d52241445cc9530a8622c6003893c83770cdc5b081bb16dd0cde5bd8fcb1a1502de458833701ae))))) (q (q (q (ReplayFast.packedGroup 6 0xcba07bc01101ed0c1e00883068163004405840b3802202ca1f3c01108490256008809487cb00443be435580220d520d6c01103590276008809c87c3004429143c7802212321dec0111df50ede0088558876b0044215435380220d4a1d9c0110fe5054e00881528157004405540e5802203921d0c0111dbd0e3600883e08707004471f43818022390a1b4c0110af5007e008801e86c741d44c1434d9c720c7a19acea91ee62c7c2a18f7306573c9443743298eea285206bc0d7163e16fc57a40d78b76035a189c31309410abe41d82af0486091c5e9432386520c8c0eb81d917010c8e7aa8d168433069c1918218864b2a141928a42863b090c1238bcc85e30fcc2ef426d998209b464d42e380223d2427642e18b5e12da169c025037e0cd2069c0d306d207241954245848a34845ec82471a65091616982451bbd0b4e12182d285bb048c887806285a7090460c42af9a5a090460941238246144a13accb1048e2ef212ac3fd02f5089e1b1893f044e11ac49b4227927e24d20d1d113199904fe3518392826306140c0916b1ab600ea02ec255044e00ea011c55f1fcd007670b87b9027e02ec0118682803300440c28fec801b0364157800d033d005e27080ff06d60c0c6a98128802320a4008801905c60b82008c019117a0044169801905c209d402e83c716c6441429d83a1098e081c0d1817f1056213439a8854802309d41e38b6304ea0e8400c827502621bd4882827502620f1c008856d0aca005c27580770536176c2478dff1be62e741fe881c8033006413a83a10f02068a00cc275220a13ac46580190e4e235a00cc275078e2d8c4208011003a006400b87b905ba228c76888591d8e0b840ae888e85bb09d488283c716c62104263805d0022007400c80171052081c695885884eb09d42a181310022007400c801711ea235c0038f2510b109d613a88bd111e09d417082dd10520b8e17186d685bb15cc2b6862911d60b8426f82dd0e02117c2a387b91d8e3ed447842e380ba004400e8019002e02bc0bf885885c304c447a42dd8a62238213ac27505ba11040d142dd904209d6098805d0022007400c801711ea23842eb85310d2609d4414861d11ae1844447844110b20e1c4748eff108211b420188ca8563196412b427591c204c400d86eb105223c42b985650c0e01741e390f711ae37e423883cf1c0611e446542679abe367c13a8d88834704c423388e4826304c413385730ada18a2098c1a310521c0406181308347068c133831c834741d441482b103460b74133805d002215b42b28017035606cc2ef80791e6e071c0b8886685bb099c41482d38ae615b4314838283470ac40d18154856315cc00c82190e0a00ea133c05d05ee0b4c15882671052223c36b809708820b7445b884b11660e1c223846d1c2a27f216ec34d10510b4e133882905a620e417888b685a70ac4133805d1052223c220847f0a7e0f1c42090db16c60bc41cc8895116622d42368de30702212a158c8290cfa232a133c8290c3a1844220867d078e0ac4462884d04ce3a7c41a8b6311850ac6158882911d60b7430e861108820b4a16ec2b100ba20a4447837111d6137430e8611088214fc223846d077a3bfc415869b21b62122169c3c7106e213c5b18e9f15fd0ac647588290882004400e8019002e2164133c4e106e6368c781880b0dba1844380813108be025c240854c84b30fe45c742578e0a095c01d420995522a941e78aa6834f096410440df81be269c1b98a4e81bf0e1c1b889ba814b1a2c18982d2804700fc06f80230eda124408082e10e061c8c3b480a504ce0e3417140a58ea600fc3b680a505621eac17183e5034d0ac63b487530d321a7415882dd034f07140d3438d85ba1a64158438b890a324a1c4c6f119710dd60cc889882bf135429885490f8a1e143de872f0f723b1c3b6836d0d36057c36f4351861a135429885490f8a1e143dc876d06da04047de83ab038a1cca1a2c30d0b210afe22c845b085a13341f68edf057d0cbe6b485e5022a04447be42bf86620afa0afc4e102020c0c0af8fbd1ece0eac094835d0e9e0e8a184ca7d06a23c52145c27b05160a3a183c1851ff90ae65d081bf1aad0a6627f8d9f1c16191c7024293852636346ca86371b2d0a4e14986410c76366a149c8871b1d0a3e6fd863f0c8a381a145c63d0c8e3802108c4ad169507fe0e68bc6836b2ce45ec81d9182d05a60b48ba7048e30c20b4c24304822eb2091c123048609045e041239762091c62c40b7848e367204ccbb7177608d45d84063989a4144145401b803602dc14c806301320efc0aa90751ad203e48a586e50bba0d7c083832f115e03740a8916b01f203a483a8315024603ac4d589d513c2216c349889b0fda05a2091c9931082262c4c189690d263dfc3f6867e820f02dc031801b05320efc37290750132041c58e8a9f06121a32083c0b700c6055400d8299077e45ac07c831501ba452c1af90751ad203a409180eb01321b942ee8107068a26ac4dc89d510b61a4c44d83b302d31c2c1a989d6824721044b7898b13063dfc4c084850e1625a41a983b31309041e2f288a908821ff420380a708021c2a04cc06300364562031c0b70532006c03183bf0132050c0ad85390dd611040aa838b020e03940a885e5071a35a43fe8ecb014e38dc26384cf09a2084409181ab0af2) (q (ReplayFast.packedGroup 6 0x4d61178c7c821b383c3568e08814b1e7c228409d89f60c9c35180a5021a04d479c82b70a820bec0f280310a46012c04e414182821b8405087f4875b1bb42aa430983ea0aa214fc341041109065668a17061a03b44c142298b2a0c22112c29f045e12ca10bc5c319f20904114406380c617bc00d8225075a0ee42a682950b2e085a1dcc425044e0ee41d6c0630036123c21283ad0b5f186c4284217842e16ca212c01b0132089603185ef084a006a031c063003616bc2e6822f044a320a2e6c063176e006c2d78223177516be5da8063003631bc11d8c7080c7006c031859b0b220a8421341fd83fa16ba2e1c22b045e08a22ddc575052908a61158be504522f4211ac2350d4e090411d8cfe846b2fb45fc8235179916ce166834901b116be35d8c1e8827019c27e87fa87db115c22c83ed0cb218a2031c06300350a7e2098bf8844f089c00d829f084d089e00d8227024516966928c0d0482371a1d8c5c312090a7e113801b0537199409141e1863a03ec0eb81e116661d2c1238b5e844f0ec41138665053e006c150829a874f36b41198bf8844f450c113829f98f2006a113c3b10036089c14f829b88ce05541628850844f41a41d8801b042a055425082c510a2116c0c783a7044e09d410a818f0942116c11383a71999085629c8fab207a051c10a422788be089c717829a8b3b166c2c8c50b033d15c663a8cb1045231522aec55d194d003610d85610ae200322aecc9d048e2ee2285c03502a90b6616c86a88a13166c01a819e89bf137c5f382471aed137e118822f18290c7618e879c896733d45f082411ac512b67b98f250a861b2a253c5ef084b166c14a431d863a2fec1208d1488272f841148bcc87cf12842568e89042905a60b48846816f361c05b8bf687b319b432f825a878f0db41d5877f0f063b1c772900f1d850e1602d8120857f0c347b5418383060afa189c8910849072e163831281af035c0e54379876212ca1bac027078d0da6016916886ab06141b44217842e006a190c33106e90c666ad8252813b0c6404e4107820e0f9a131c317094d08861108262863f15741aa43099122137a17bc0a10c3e0c2210cc59b0b2a19c2085c7950b420f642b0821880f701ec08985391e363c440858543063e24f44828933000e03fc272895305ee0c844a2891f07c60de42858509070910160a490aa86f31a6c37f8eba863f3c4483788fc80f7044c788906f11fa044c83785391e363c4403d891702263c4429c8f1b1266017c5a842d1933628640038a1284b7101412d41138a7240f4792852d0b3a044c16885910a86044c00384870c1e3e2c88688051c72274418f89d885a31b8c4f0859d090e183c7c5911102261b8c2d286d1028223cc57b8b19079e104c1bc8caf05a204446b4835916220d4c21645a5873a2adc79d8aae8b3b044c2ce86e312a516762a188788b23150c00389c28b0f146c38d41139e4a27541ce817f0dc62c1a085d045128e3ea4499893d0a7215542638e45012e042c80080dd02261e943cd81a91289046e4348601023617b22c1c1c116d1046e08d89788b03065412d457b8cf63d8a2b9c047003115b622a84c31d29127e07a80e9003d08de24f824f0d3d02662b68099047608da2b6c09919060904627456581d203d400c449f8b36127a1d1c0410e9a0e8a1b4c5ab06d1087e15b821e8a830adc2d244b199622ef41208c5488ef02ec3dc873b0f3e23e42588e3c834306842d9442f8b9a02e421784770a81099e69485651bd9097e12f82668acb35442c38c1089db4244709426d84da31f2149c02f21c2414a147c29d01a104fe268813f09d90a2e149828b0c860a3a24fc5950ce50f1e2c183fd0df10d2e05386b285f338ec24f41ad8d460c6c17c82b706961a241e381ac85f30adc17c8edb04160eca2acc5430655010e0218e1a8077406c01d421f8ef200ea006c21f0019153610f87908627087c1894547843e4062183c3070075041e083803a866f0cdc01d453fa02e00ea00dc01b007514de10f87d68a6b087c4324217843e085a291c21f21590f9e1f3803a8a27087c383435586aa00ea253c4a70075141e3b2803a835b06b401d409d813a00ea1f0c3e100750f1e1e3803a8257087c0954505843e1b62044c21f0111053610f814c89ff087c72e44a9895200ea1dbc3b7007513d610f8f6489d7087c67b44df843e43720d5c1ab0075137610f8ec4895b087c2fa44a1843e3f6224dc21f0fc9123e10f87c6891b087c7e94481843e42ba233c21f2179116e10f9048888f087c7cc4441843e396a0c7c21f031d10c610f8e74885b1c2c01d442b843e397a159c21f05650946128803a8337066c01d424f849e00ea125c24b00750936126803a832b065401d419f843e067a153c21f054d0aa610f82a8842b087c10a429d853a00ea14bc2970075109e10f860a852b087c306421b843e086a12dc25b007506760ce803a84a7094c01d420d852a00ea105c20d0075074610581d100750cae2138b1b065641d456e899112a210ac79289de885713cc74a847d0a720dcc2558b05161e2c5c21484910a6a056c0a48abd06ef1b441bb432b96360cac58f442796360cd619a8950884b0ef43624407856e0b32201cbb7047a2f02200cb8b16e608bc59c43f18fe224520bec75102f90da62f98368857f1a8c1d982fc8023004415f432f8022) (ReplayFast.packedGroup 6 0x37483a896f024207867928a9e81a7006c2f289f91e4a0e6c06480c7073a07840d786f101a50c9600d8a89064a2a1a154c01b0551078614e83d90cce07821cec01b0736391426884c702aa031c06490750a16035c3ae824b0552072c337811b05f90e6e0aa83918bca018a147c3d9051d0b6e00d8e6b05b50e261b9827707550e16810881886cb006c85042f78ace16ea117c01b0721081628d911e80c7029c24f401b840a006c117806285431584610422fa216081417b8cb900362f14123822f19ba0a8463e434f88022ce4823824717450bf627d8dae8543166c82385ef05420bf219bc58720790cd682a846707710c8e1af834f05b50c862d387450dfa2184394430b9402280c50384611409089e3198321044e3aa425680d51cf20ebc8759111127624c44a383f106150c8603d8926863f41d408d430999ce35246a28bdd0bce1f62042c2050dd900063ed87590e3e0204221808f0002021217ec50504950bde10283be812309a4048828d000a208c3b0406380c60912170c19f058e214a16fc51d0a4a05241f342d18856048a14fc66b048909f62ca859084cf2e8c6fc8e0906ea356212cc081005213b2129c30904a1085e2478216816f016405b423f83ea43ba0d0c1a104cd08ee6b480aa846f08dc5a58de307fa37a211bc237171a0ffc6f2423787f60962119c97b139a2a346958ada8457257c4cc8a091a5627d2113c6e90669087e10f8227047608bc63742279d56320a10fce33176d081600d822700c606ae0d58cb5191a08ec5e041ab8356091c20141ab990608fc5dd4177828605241cd414596e208cc59b40d982f62d7a06bc14307ca1acc0ad403b81ae05dc06b839d1af629e4143805514ee287413d80d9135605fc53d814501ba081401d8a57216202ec3dc84ab1c3629ca01dc0dd029206540d583310a0e0c8401d8f1f21aa0d2418f420594f20a1c50e8365200e087c3fc414581ae09ec6bd8a1d14f20a1c1ce805501b226ac53b8145077614cc536414581ae35ec1ce8a79050e01541d2838881b30e7402a8a77111a055479180f701ba14645368a731efe29940388eed018e29c404b85a30a95035e50e8d7b04f60e74141827d11de015458d819520ea00ec4c880d713be05542f28f23065e03742b2852f1542031c181838481af0a0c1ce8d7b04fa015458d817f163e12ac58b8e1b09721ee202cc059047e08ec6ef4059983208f460540558a7214f481e815b0a4a14ac02a80570a1614f429c903d02b61494295805500ae065429c903d1e4a056c292805502620e0c06c8059018e014c028804f028a14f4295805702aa393c16385e3038e14e472785e3072e1bb431080d71bd9051629e84f31d5e0e5c26986b50d6e08140e3839f141d016602a81310a72056c1c180d90a7a40f4292852b00ae01640a8892102aa393c19b8f251ac241d42a18445054a0b141638397065618b417b839f05b61cdc65d8d711b920a7c6d240d9890e0a3c023842c80b314f429c903d02b61494295805500ae04c40a28d611c9e087424c856900b23da4243828f076a08da02cc5391ac240f410e85690ac214f40ad85250a56015402b824f1c9e01640d585de80b314e481e853d02b61494295805500ae1264127854302e20caa02bc2530f86096a02ac29d1ad201542b38181030a15d430281a680ab015c29c815b070601640a88921053a18b47928539207a0e5c0aa82c7041a056c2928e4f0a86112c78f80c5018612fc02a86ed065208ac5c982d080ab18b42a1832b072e14f402a405982a2248414e8539207a05541638d611c9e069c10e844b0ac215a406280c319d6016202ac4f30636015416d83ad13de08aa02cc5390c5a3c9481e83970652168c11540578a720a741068d61207a055402b825104960674162853902b614ac0a88383124218b42fc85430656112c2928f2501b23abc02c40d98a7a1bb42a783bd00aa025416d862d072e1d9c65f40598a72393c2f18cd90a72393c06b40578a72393c0a8815b0706248414e820d1e4a358481e80570abe15842b18023043a069c777859701b2016422586ed0a9e15ba02cc5391c9e150c7578557072e031417040578a72393c0a8815b0706248414e820d1e4a40f42a180571d623abc2ab84c3098e0314061805905be0e5c170c5e306460ca41688cbe85bf3bf417081a680af14e4727815102b60e0c490829d041a05140aa8f251ac240f483a854300ae0b7c3439063018a3a5426284f305f90e36221827914cd0bf61cb832b0c5a0ca417e811b1b6e36cc31d8db085bf14e4727903d1ac23c940ad8145041a0a7402b8151070624842a18397065618b41948cbf13de0b7c64f432986fa037a02bc5e30d72177c2b4856b072e0e3406c405580ae015489490ce85a30b44511817f0652185c4ca422b9a4e37ac6078b910c7230fa10bc21704550eb626e845085ef398c0c183ac80730e1c17b4031806200e210dc5610435150618d86ae855f19bc33282ae89f7370c1238bfc89bb13746a681bf171d13760ec8582896707640e08b6c88a3348c67481cd16b510965ee8c090472301a1dcc5a50772091c1218bd08773211468c4225844a1e8a1d3cd3119e207345b042fb99de34bc0e68b5e846308c417d4327844e1372118c2310466091c6b1423197c208c41d342fb9aca2fec1178dac83cb0ff43e9871510bd))) (q (ReplayFast.packedGroup 6 0x206a251c01b1059126e00d87c885cb006c172449980361ea2249c01b0f5d038e00d80e2891f006c3bb444b8036112a06dc01b01b511ae00d8bee88cf006c85b446180362822153c01b054d116e00d8a0288ab006c562445180362712222c01b1595110e00d8ac6885b006c493440580362b42201c01b12ed100600d8a0487e3006c4e343ef80362b3a1f6c01b15a50f9e00d8adc8793006c56d43bf80362b7a1dcc01b15990ed600d8a0a8767006c4cc43af8036281a1d6c01b141d0eae00d897a873b006c4af439980362aaa1cbc01b13f50e5600d8aa68727006c377438b80361bc21c4c01b0de50d9e00d8396868b006c52f4343803627a219cc01b14b50cce00d89668653006c4e543258036272218ec01b13750c4e00d89a885f7006c4e642d580360ce2165c01b0731056600d8a8a80ef006c56c405580362ab2005c00b08f6015403b824b003621742024077803611ec005805509b214f442e8149093642aa02ac5270daa115c1f685508017002c23d80550cb2155a02ac47b1085002e00d80ad08f6090c33986230c4a095c2fb821d08b60fbc1f4800b00d61cac0ac907500aa01dc15241599f42089a056c227015a44542ca847b1f121ce42f082a303f2033a056c47b015a19542ab40ad844e11ec05680a90aa6130c22a852903020562155c01b21550a9600d8397065208da121c47b0686193c23d81510ad904d609a8bc4821b21cc123810c83ff03ec2c581ff048612ca0ffc58b01f60bec12381ff16650a1e35182b706360ecc24942778baa0cc41894159893e05620a9ce5300d5023600f815304160232037c06f00d5098600d86f10dde195413084c70add098600d864f0cb2095c37788a521ad08b620f806a814b336466983f91991026e1b780a108d6185c280816701361e8425e850f1ca100e601c8511014200e4130878f0a1a1cec25d80a48227006c0894225a2a6096a0cbc7ff0cc60f2a0afc59b0c0902ce6958aa080d702cc112815f00f601ac0cb8af682bf08940598af5045a2bcc88c8aef09aa41d44c08277152604b4143815e84ef0894116806b15ee02cc83a898115e62bd41c789d11c3a2992116cfe501672ac40598277044a41d44c08af51e4a274403e873f101a3b5c53240b384ee0894579806b15ee2ac457a86d1095635a4577822d0a6213544e881431c363af457387b9152617043518111063602cc5764277854a12ac558822500f62bcc152827704f60d9c577822d13a2299429884d51fde386c1ac87c51d660a5c3c2898109f22842152c22500f601ac57b428580360e4a13bc01b044a09dc7598e8106660e541cf427789562bbc558822500f62bcc298897f211e27444648ebd15260cbc499423190063a6c16a422d9562423c577422580362b0a0bfc01b015e08b4438406b95e605fc499806b13a20424103822482ff260413b8311156208c40bf427795e61f04299897d15e61f04299852f221a202c39e807d1e46273a0bfc17f15e908c68608a64832f2bcc2558231022202744c0831b056e0e3c27089d111922bbc13b83731d3e14c470d8f030c221ee43dd8f611c72025c10782a5050a28440cb8a6500722bb434b8932850b0c341428388854b098c50884f914c90276076809c84632bcc83a823115262744695898084632bcc499822d15da08c45478593148908c65738ea114c905fe355893300362bdc118822d02fe2742116c0af08fe081c2678d69045a0b2c29387e684632bcc112caed15ce164c532421180360aaa0f0c01b0dea32e2089c1130dd9074600d817e825b0c0c1e34105820a138418190be824b0a0c7e6400f8cba197c00740d3970610fc59a401587421b02001c5850fd21f3c3e887570e86138c0018728801f37445c583fb1bad003600d89f920ea003417f83390956003c4b780ff151a2a7426d801515420a2400d8a8d220629fc7f2801b151a2a7c80390be802b006c4fc9075001a0ce4007896f151a12ac54e80ff05fe01ec54f8733068a016c54984f70ba612141c58ff9132e2a643648a970b42118c108400fa0ea25bc00d9075001a0ce44fc800f002a006c83a800d06723da454f401589562a840f089b5136e3e2c75789b1222226cc35e85bd2069003e00d9075001a0ce44fc801b09c212ac17f800f154226e418a85490f8a1e144508a8d04760a24741400f8036138425582ff13720c542a487bd0f8a1cbc3c2800f11422a348c0823a801f35a42f28155053a03740748131024a007c07e8eca801b45bc00d8a8d001a034c83a89f913722a744b78a9f061a14c453a83ba801b034c83a85391f1600340079111002a07444dc806b0259074600d8ea7018a0e7c1e48faa825b006c08d8a9115363f0c54a401580362a32007c60f09d20a9424380c503a100367c59075001a45bc00d89f9150225ac02f8a8309822a1a006c155001e004c29c853d1f5640f426c852b01ee0054006822509fe0c7207bc01b00a900361648509001a08c200ad075064a27e2007d0751f16003c7d58d690705003e00d89f9002a003c4498831112e01e42d840d39142006c0698f230a5e05442f2907502aa414c7768f25005e27e41ce811b025a03dc192c30d12dd03de00d80dd01ee17945448a83150e2a14521896b09c223e424f87bb1d9638e426884a30d0238643628aa10b6e0a04192439d81a63c8c297815500b6) (q (ReplayFast.packedGroup 6 0x324209fc15506320b1419b40b182aa01440d7856505da0cda04ac15505fe031c0c7809500a239242b28257009e3c7a04ac155018e063c29f82c518fe0b2417f8b4301ea03a4004812d0262054462f816b05ae07244fc809502ea40bc130876b072d0256043907906ce025464780b1027e02741b240ad818e2d0c5a38b3f015a09a412e8b4f20f22d020c7c18f04ae142418c416b98be07244f9404f840a055400d82c5049e0cdc00480c7025a04c402780f301ea03a41b3816b0162122c2f28ecb093d013e0aa80f901ea432c00d82c5059204c40278497076e171c2428010809f13142668b088037055407a84d901da03a407c85210012031c09683190aca0144029804f1c6a0d241668597016a006c2bd84d309fa40a4008401b8632031c71a8349059a165c05a85ef0bf6148409881ad07420ef416585c5065a16d405881c70c22193c3b5801a813b0e4c3b54009813a095c18c8009208e0554162885103ba04b40638f1f055a0e2c13641dd82aa002406387ad042a159412b83191e3e0b14281400980120e7c096813102aa03e404e8257063217ac28482c9058a16840ee831f0f5a0bd48ab8201093e358428d82bb076e0e4c2d68f3119923f8c10441dd830603ce0688010813b055407a839f018e04c4043856505c6014410082c503ba0eb2004c0c702aa00440688227001202742b28182813b002400880c7025a04c40aa823b0aca095c18c8f1f036603cc04e418384ae0c64331865f10ad00261138011073e031c09681550012004c2f28051009e080410a81831c4e0b141158235051e071a113c12d0979085683a8201073e05540638051042a0b14726821b84b638d418c4215825a031c0288155058a0e2c0dd822a84030044063805105ea21440e9c00d0347269464f82d918c9065e1d783b508c21b9c20040c7818e00420b9cc1b188e096469a416383a61dac25f412d9f5604a407bc0f7002104a60a4814702aa151c2858509033e086c12b4117945a142405b400f801e065a081cb891b9e0ff46ed410196ce350c1fe8d4681e70b1416382f5064503c620f83cb00d503be242806a81c3054477640d587fa01aa05ac25b22ba0c62021c38b1971004606a8947002225341138559016a247c219842d123600ec1184011886602d448f842d0086254c00883510662245a06ac043042902d6021895306360042021c01105fe10b4021894d044e2544860891a808710cc21680b5123e010c8b78946816b10b42198011062e245c05a89471c361f143c28100816b004418b89170866139c17f80f9016a113408185bf0d02398403540b5834610b2008c01112a610b448d80e112a2089c05a8311097902d605a801112a610b447e80ef097a0354182891e81c300444a9842d02c610ca05ac01112a610b448d80b50a86089c83a832b02c623f205ac42d120a00444a9894d224e10ca008c91b0022249407089511dae202c772873d0956251c70d894d20ea23f47d78f25120900460708951085a004448b80b5123e246c219830d071e0f5205ac951085a0db47ad83570efd02761c58db88023004448f80e112a241d447e8357085a0c0c3bf844f123500460a480e112a2209c21686a3013a0adc1c788fd022e241448d803b1c3a073c30a894d0f4a1f7c01c84f3128a15e407885b70b92192c1c08e9108be02d400840f192360e3c4828039128a13cc255856f0d02251c49e8e9d092a01aa070c227129a038448f80f111fa03cc4a38129120a423c04e8924825303c475988fc81e3089c4a6842d0956251c70d87c50f0a03c448b810189f2246a078c0e1123e12ac4a38227129a10b4080892501e2386c3e287850f7638e429884e10baa246c33b8297032a080410782ed0a7e05ca080c0f101c20e3c48f40f1844e253425589471c361f143c287bb1c721ee429884e101c2247c413842d120a3a7c8478f610c22249404b8111056e083c48d83b10a1613e425c8f470c4e245c1ed80f104c633241938c8681c3089c4a6842d01c2245c09484e1020204b2094c42d060203cc4a384d5078e040613f891a81c306e407040f381e623f2070c69b085a0db4113894d0c6612ac4a384910a62135470d83c50f721ef4482876d1d8e1cbc7598ec30dbe23f43678303020204b47f481291f7a1bfc07083a307c616a210ac4ab12a507ce07f84e1061a42fa0e1c3e900d5068e1b8891a81ab1eb41af8eb901aa251c298830f124903564a6907511fa0c4429c82270d560214225832b01aa1554655806b062e16e420a8cd8828b13c40354139867a037a056c3a503860d0a005c00b044e085407b400b8016090c0d3400b8a72090c0568139001641d47929001028a3ab4023842f016a0ac20a2c13900163c9480a90751f4a1cac0358f25015a11ec81e82a4827303dc09c800b015a090c23d830b054602fc2158ead0aa601ac26181451f3a10c209cc00b015a090c23d830b054e07cc756847b048602b4005830b054e07cc26c853d00d61cac09c81458796068c26f83f907fe05145cb430b8ce6111c12b400b8016089c23d80cc8037006c18544c180361d52191c01b06450c7e00d831e84a7006c1294233803608ca115c01b0455090600d82408237006c08d413f803604fa1bec01b06f9037e00d80de8413006c10444bf803621da25ec01b0f0d12ee00d88708967006c43a44ad8036) (ReplayFast.packedGroup 6 0x1241e1878b0e2e021c61c8c33039a217a043c3c30f161c5c26581b9055101260138bab180a2f7401f81cd070a4324604403d80360054078800f0cb619bc65a8067168e012401e8dd11bba302c6a58de103ca206200ac00f002a01d6021800e80cf003c73287a7001e078c00d82a9091a199c078404383ea0aa200dc011001e010c151842b009a069c122866b00ea019c0ff801a80eb010c00782a3085601340d384a116420b7c102849c80cf0acc29a83de8087010c01b8154808745bc1ed8f8b008501368b7804c80af0844007404da26e0552025c42100d5003e0d5821f084e0134008804b00ae12140358a2d0e56003a02bc0cb088e19d2025c04d0022198c025404d802213d406585ef0cbe163c304402b968e32cc1fe8cae8037006c3318cb50cae19bc12d804d002218cc242872b00d60404081805716ee2cd45c180d30056024202bc04100ae360c1ba8d8080af09a4407881e80a730041ba8c04809b006c331866f0355012e06584f50615006e079801b002101266ee8b8b039a352a01ec3f30e561ffa00dc2a3053a03c421586330cb219940d382af01f62c8416f801b086205540ad8561006e077a00dccb5061215fc00d816907fe109401086f880372d9c5c48b8504722cea00ac66b197100361a1861f0801002601e8155001200bc102812d01ba04c429080e901da0034023857322aa0e0c24f8079063204fc1a9815b014e0b2416284d90a5e006c3b5804909ee1b0436185d303ce18b41b386a305b6097c00a40498f66124a00dc12d072600240aa802f01d200342b9831901f2011c2d080ed22aa030403c84f70036133435a841a803700240aa80ed005e0034023807901d215cc18c82c9007a04b470c838a802b0ce418980eb066500360088015003604b4024800d071200f40048155005e04c41c1804b019a3dec0b182c501da05241b382f500e90036024800902aa00bc09880150706012c01e804d00a60b241628cad11160032029c1290292149428e8521040a015a026c049025a0e2a024c00902aa00bc09880150706012c0a480cd003600f40268049044a19a416482c51cce05dc0e9404982aa033402680f9002a051c004802f02620e0c033812902160524292851d0a4208140248056809b006c01e8087025a0e4a00ac01b02aa03b401e800900b604b406e815b0a5e005404e84b305f6074444f8076802b00240aa80cd01da014c149804d009603e42bb803d0262060c04a81170092096c1ec86510bde0f842da80148093055408b803d0ed6060c00480ed05260124025801b040a0b24162824f033a1b047e083550b8a0c1c1b38bc50a820b6c6f88c411b12379c1358dee812b055401e80cd00a6002407682930096006c10282250cd20b241628e67001a0b2c86281a280a703340aa80ed007a0024017812d02a2025402980a307161b02051c419054201e424490a7009a117440a825a812b006c01e812d0712021e3b5849880eb08bc4d2811b1b71006e0aa80ed01f200f4004802f00b604b406e813102860f940b6815b17c620bc26380fd09a2045429780cd0832117c24280750712046c00d8d7e80eb1b14029c68b059202d2027c0cd002100f60048155005e03a416383190ae600f4009804904b617bc161812d043a2144235903d0a2e0554161885101f21484097831b05ce104c008403d8012055401780e9058e0c642b9825b058604bc096813102a201d403c849f019a01fc24280b5084e15f4046803d05aa0e241978367178a428c6868d290272348201ec1510012055401780e9058e0c642b9812f00f201d488b80cd090a096c2f78131084e3c7c315808d0706056c28b84190816105c29086ab063600f472284d3045e269435b8ded1b1237c431e81a0807b05440048155005e03a416383190ae604bc03c8075222e0334242825b0bde04c424f84271e3e18ac0d980b50afa0e0c0ad852f0832117c03f80f909ae0bfc02d812d01ba03f408c8161003600f40278bdb17962fc40e089f2809f428c6818c2d19c600ac051403d857a428c160401b81c6006c01e812112c500f613f828107cd006e0718a7309aa3f7c3de872f024e26444ad82890665002600480c7026205541c8801080130024063813102aa03a407a83530021002600480870b5e021c81e853b0a2e14540a48009018e0814096815501d203b416380f5058604fc12d8099003241c405e90cb007a014c05c80d100360b54173804f09a606ec5a88c5b199213f41f98724810f00240638155058e086a027c6630715006e18d84668013013c0638155001203e404a813f0162006c12d85a1194e2d145dc8c61190232840e2843f142d013e043804f05fe02561b38008810f013c043815505fe03d407680e901f20024063812d026204fc2b280510036096c2d0801101a20d4c0638095169a2d24598843f048102561af809703b602541d28cb9196a2eec6578453087e05944f6409588c20e7422d84010766047423b81668037031c27a824f0035013e0aa80c7009e025409f404f818e055402780958aca1794008404f810e031c0aa82ff012a02b40ed818f0a7e067412b804f20ca05d44f94095818e055400480511c9202c42b28569031e095c18c804f02bd021e5a182ff02aa03d426c85210012031c0968131012a02c462f81c9027e021c1a48c7f05ae27e48b282870726)))) (q (q (ReplayFast.packedGroup 6 0x21e2e7806a80ff1034035407587d601aa036c4f700d501661bf8376802b156400a8b1f03a2277a00ac9df163641d44c880b309562c5c58d9075132200541f38e1b0f7202ec03e8abc802b0c6c58d90751322138407f83e709560e2c15b8315002a3adc77a87bb1c7201b4107818700ea0b3c34087cb06360adc03a82cf0d16044479a8587208e01fc05b805905fa13ac1d4811f069d01fe0cd81ac80eb0b24656406d89562c5a033cb39214a2cf2031c025032206d40ec90a51889015e1d382b903b221b2029c2e505d20bac28f8e6a80931764035404580d6120c008404380da004201cc61f007100f620f80d4806b11d4035402b8a8601ec24d4027945a129c05b401b8036009c0078131028605540ad85e501ea127c19782c9014e0d2c01581068037009c00781310012050c7d581550bca00f400d849f032a3b2c05b82ef0725006e013800f0262055401e80350156050c162801b065e0a1200dc59b066e006c127403d804e003c0aa85e5063200f42b28224807b009c007813102aa05442f28a2d007a043c25d80c7005e023201ec00f063205542f28564804f009c0a1815b0a763eac0aa838b007a02bc316804300ea012410680b504b601142c7913700e203040a58299098237ca024c0af012e050c7d5838b004e056c29d81550bca065c0298009017e3c7c72480e6808700f405381550bca015a01ec1431f560e2c0138155040a05442f28e45021e12ec08a82b5007a00d4162808d01ae109c24780b705920b1c7328cb51ab236a46e182a9047e08a408682d702b100f60a1820509760ad40878fab071605540a885e500fd009e0a1815b0a763eac0aa8151004e081c057817f01c2133c22b845d071601ac7e384af20ca00f440980490086069a024c02702fe050c7d58151040e133c057845702b614ec070838b08ba12bc01e8813040a12ec15a81551f8e01ac01a80d7008720cc018403d8012031c3b581f70169009e013813102aa00f41c880cc804f050c7d58155001e0e2c013818122860394021824b00920b241548eb9047e07d40f881e105fa0434099404382aa050c0ad81810bca0d2c24f40278086061401381a68087010c1cd84ba8087050c7d5800f071601d401e8155040a05442f282b500c6043c390808c807b050c0ad853b1f56055410281510bca00f403584850716019c06280c30976391408782b5008601fe03a80f5011901d62138244808700d42d0808d00863f72033c03d00d605542f28009026201c403180c6808b031c00485e504b60c6405a8f1f1c6a174475c81b6807b050c0ad8fab02aa05442f283f30912003c004813101d203d424f823b065e029c1a58ecb050a023426382130056066416482c704ee0272018c6bf16a1000e6448ccf199631d40018c54801f0a7401e866518f200f4332866f0cb20a7415180871cca00c40078cb5017e148c2b0886300fe32dc13a8c63008a308a018c29d007a19bc332803104ea3332018c0871cca0a8c14e8075007a19bc33586590cca019c0358031083e067c05f856110c601fc0488089178210e46634089848e0222048c03d05460a74043866502aa0b1c120855c81132ecc5d280451785019e0438e65053a128401e866500ea19bc335865901122efc1238e071bea019c6aa8439017e11641c68c4281130fcc14e82a3010e00f4332807507fe0fe404485230ac2218c83a882e810f0a7414d803c80eb00f414e866505460b42033cb9f07f637d201ec03d053a0a8c03a836700c20cd432986610cce085c10c806680eb01d4043887b0539021e03a829d010e0912044cb37048e2e5a043c075010e0a74151827c810f41d414e82a30c66021c2158e650112003c2c88d6902aa167c16382e105fa099c0868247110a288a044c29d09420a8c05f80c50a4619c42af8561088218c488b882e810f091414e4075853a01d4151875d00f3413c65c4075829200f414e82a300ea14240ab82aa80eb33f414e40678856148c11b822c80c30df406f40498112053408a8284807b17940aa803d014e012402bc181093d0126024803d02aa1794029c565034d012601e80a702aa1794013849e807b0a7415180490b3a00f2024c2a31c8a045426884c702aa0a74024866f048a0b1c0e5831f05f9012614e82a31c8a032467985e502aa1c8403c8123099e131c2158481083500f633380c9017e199c332829d054600f426384cf021233f42f7812b105e395414a403da20e0b72015c2251459009e2b3857502620bdc14e8604803714dc17b82950bde0e0200ac37106e626aa007c015001e109a00ac0150245003e00a800f004e006c337824480370054013800f00360a7c0784027803600ac00740158036003c00a80270057199c33080f0804f005400d800f00ae009c07881f50b39009e22f800f04f6062400a85fb005609243ad87e1168e019c5ee80410036300401380c317560124602805307fa0734030870f0ea24214324402b801e2d1c03380150056094c00d800f01e2166c10880c3186e30e461990d90a26095461a8271187900ae5a380150b36019c00d803d00ea03c4015851318c6021c13c826f1ad5021e0bd83d28057006c015404984a6003a01ed047002b2d1c033801b002a003c65a80f1007a32e401580491802350c6e68211039a0104010806b08f20e148648dce809301ac10880c308f2) (q (ReplayFast.packedGroup 6 0xc1c00b40758c66123a037d03d002d019e319844a80c718cc85340618fce005a02ec6331e3d015e31990d480a718cc723404d8702005a025c6630029011e32f8014808b052400b403f8c660e2a019c33b06cd009610580168047446400b4005806e0114002401396a230ac43f8bc4800b001401b8155094a006c046807f005245bc80891370abe1584254825b017a06cc0d88013043a0adc0298406800b00dc04e8029012a011c02b804d019a0554252804101860054048916f202215f401181731c2200cc0c680670e92018c012871f000a00fc0478bae808f00dc066838a8067011c0198bd7186233bc13c80d8808f005431a8c568083080c00440378052055401b8041034e012c6b0903d043a1584023404b8a7602aa023c155006e0f72020c59907b900ce60a8d2f214a310a017c06501e500a68b785a0804301d4044804a8017002c00a401185f6001c1dc400f832a0c62000c00100122cac0aa820502a204c4079804f005e011c0388383093a00cc05281f90aca0c62000c00f00022d440148bc5002200848338c7d016e020c05e8251011e316c38e87190bd21c4c66c858f03d631b4073817d0082132466f85ab05e100a6001800f002a33743208cd900022d4465c8bc502aa091c21d80930e3a1e2421b8cc9006e45bc6d34001801e005465c800301722f14000814f19ba19041238cd9017a17c2000cbc5017230ac040881718b601e4014824d011e31f438e871900021d1466f84ef03d23384636826f015a156c66c81bd0b5607f4655403d80e203ca016c06f1c51000e6698061010a15c463a805d00e600b401e87410eae026c65180031f7207a466781550fb607ec61340038136328c02e81b900061af405380a30711026e01e87410eae00b402e807300c202142b88c5518ea075c0de8ccb18ce07a40f58ccf0fb6309a01ec08518aa026c66180610ae20da2016c05d00e606e4001808518aa026c661802d00c215c463a8b4b007a06fc07181d518ce309c65185ad0d7a307c7458ccd19a213bc3a0875704e607bc65e405d8006018463a8cb100ba0d7c19f80172072112c1c5405d80ba32240018cbd015e333c1bc8ea7071502be0428c550136330c030857102f21d043ab8c7502fa1f6c6338c2703d602e401e405d810a018413d83188007021462a809b19861634030857118ea18cc0078073191201740658cd30c9e333c00182210d5602ba065c08500c2003c02e865d19a5026e0428061009a069a042c06119620554162809b066e005a01ecccb169600f4661406180c2032c25880d1049a002406a863319a60cc404240d580c2032c25880d1049a322462a8073009e14fc19d8bbd03161d1c3bd8cb106b6328a068c061019631545de8ccd04b603445a580d5184e038c84087490e3e1d1c3bd806101962ef425880df0125038e0df81d918ce07ac66540df80c2032c258825b017a03445a580d5184e333462a8cb106c2055401b835d067612d42b0856907ba39241698c6681ab025c00840d180c2032c12d8ccd177a315401484b10172309c040909100c2032c62a8589177a00a42588192819718cc068824b049e32240798ccd001207e406540d184ea411c6664061802a01840078c8880c3018413d80990012065413d801504b6193c669406184f603cc039809900122ef46588ccf00c2315412d802901a2330c0bc858d0e861d7c146829104d20e9463381ed1945018612781f900c1034e007801481a3166400480f300e201a41ee40cb8c8a0f5a04cc1ab013241a410f40a38a7205142a9409b98ea0d0464b407b81960052039c1b9001101861458673002901560e180910145005e00b81b9001209ec039801b00c2038c06f805515760c3403d89c11c361f142968f4a80f7038c00b830d02aa03740dc800904f601cc0f983bb06de14c4529401793fe01ec55d80e3002e139403084ab062a15243dd8ab9069a2aca00bc01701ca2aea00bc54300c20124038801b0956015400b815313862ae434082f9079a08b406a8091002a2ad404d8a5680f7037c03040738956018603d8abb00e60e64071801b063a0184474407b80e60e642a1801b01d501ce0688abb157e14e40aa80dd1f5604ec069801b00f6005407183110d260fdc78789bd0f6a01cc0b789c1137e031430740d181c62afc89380d081db01ec00a40eb863a001c1ca40e58a72034a02fc05f078211cc2de87bd0f261cbc09b82be806700cc05540d3828a034a071d07512e5038603880c681bf006c72580d7002a01841b3862d197e184c30a8a5081af14e427980c50aa50356066822c8167033400a401d9c96005200bca7f20ea2aec068836b01aa12ac4b988ad11562ae418184e1002e02cc1e8801d1c35035655d83f51a5625c2069c0450aa5034600d89c280d701b40e1806a802b006c00a40c98386115a008c0c90021033e06780108123024400840cd81de0042038c071002101be0378010819711fc00840c588fa0042061c0c3002103062438010817f0314008406980d2004205ec20d002101960328010815302a400840b9817e004200dc01b0021003e0078010816f04d465c40b386d60412058c37b028102be0898392815b070419040ab87e60f6a053c3f30bc501ae211806a81471074035409d881e01aa04ac41100d5024623c806a811b1024035407180e201aa044c5cb00d5) (ReplayFast.packedGroup 5 0xd60138002800f001c83a83aa800f006c00382fb07da00e41a2400785f6001c018c035002a02440004017a0220152003c05d007e009c00a804300062ca41028155178a01a40028cc9006210fc21e843519ba0164028804f0b1e01140308017009a001c16280bd00fd01a603c807319b9017629c80c500b9019e0628002806b00d4051403f8772006c4ea836301fe019c034807d1e8a1b4403a873f101a00fc5348a6b01ae2bf2034c06701062c0a033c06713aa01dc536406780ce2bfc7e4898280cf275470d87b900ce29b2032c0150001008e00480230b01010e001805b003602fc098800902aa010c034806501ba0e0c7d5815b0a5e0eac17d889f0791022603c9069049a0024101801b20e1020e29c806e800f020c00340818102001a02fc05f000d0216045800680ff01fc003407b824a001a01dc03b000d01e603c800680ef3874003407585e6001a039c075000d019e0e7800680c71d9c003405d80ce001a02bc063000d014e400800680a30174003404f80ae001a025c545000d011e0b8800680833b5c003403f9e1a001a01ec053000d00be8398006805b17f4003402b88ca001a013c46f000d00962388006803f16f4003401d8c2e001a00cc283000d005601f800680231934003400d800e12ac8b04007800e03b40698011001a0062008c00d0022001c0698009032a0cc412d804b0ed500460698011002a006600c804e802b00440aa80d3001204c400d8007032a35a4074801504b60c6400f804b004a00cc234401982aa034c00481951ad203a400a8019063100461c980d3002228b200ac0d304b600240178065008e010402880c68023034c00a4007802241d400d80070465004600d8543003a0042011c02704c9005665c8c91044608f463e906919b9004600883be800f0d1400383b8801b034c04c4007801a001c0aa400d81a602cc005c03d0011001e06e800701a604c400d800b0d5641d400685330e4e11b47bf87b91d8e005419281a5004500560ae83aa801b0214194400b81a6005407980d3001600540048065009e02a424f400b802a002c003801b01a600ac1f783f1070e00342368002801b00b4201912d0f7201cc1a380bb001a27f40388097019d00ae00a80070792118c0014015800e0f24059807b00361c9c3dc879b07da06a47df80a10959002e00380770a66002c03d80b3080a128c04f8f9e8017001c1c98000800f006c2a18015003a002c29c9075014600ac037800708a2111422a80ff0d2602c2003c6cd07e2001c20240858886001c03b40838c660bc2040c633212500560608014805700ac00a407f8c6602d201dc633007501e63198426802f))) (q (ReplayFast.packedGroup 4 0x34001802522de2c54026803f0fc2004400f8a1f017a321a006c003010a0032007c039000500360048003004a276c01a85ff0f7e1f8c009800f001a17ec02c89d6802700244ed8035000617fc3dd800b0056014c4f084ab007e2762006c0010012276c001800b000a41d44ac8007133e02f4006400f8012000c4ed907512b2001c4cf80bd0b0100360018c871922013400689d88013002400b8003004a019c031802f010600cc65f40098006009403389d7008a0f8c00e84490f3e202402080828007039402e80090062006400180c3017e001400a8bc518563324009804f0e3233743ab8051049a12dc63e87db19bd002602e80290042003c004402981c20022010c03100ae41a40148009004601c41c9806d0092008401e804680af096c01885ef00ae0024038808880bb0394013c0790056005466e40198032009c586400780be001a02cc07b000d00ee01d8006807f0d3401f40559efe00fa027c43f007d01361e7803e808b10a401f40358a6600fa016c359000d00ae016803e804f00ac01f4025804e00fa00cc025007d005e1b78006801700640034001806a01140728001009a002c0aa80db00da021c07c8016809b000401a80e5008a01ac1c94045801602e40a880c8806b00d401f400b807e00d4005404394ea227a01cc03f0102) (q (ReplayFast.packedGroup 2 0x1402d8042800b005401d8065000a002c01a8003004604f42fd804a8017000453b4009800229dc0058008801b00ac03c8cb5005a01ba005cfc90002000c0aa80dd00aa29ca004c9690003006c000807900563374004801480030024000800b002a33240278bc4801700dc0014001801600240078001000a) (ReplayFast.packedGroup 1 0xc00085390019000e07b80018002000c004800b000e001401380bd13e5001604c800b006a006c00480011356))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21943 : (runProg 6 (evenMask 217) (s21943,get4 s21943 0) p21943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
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
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s21943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,Z5373,Z1037,Z1037⟩,⟨Z1858,(R (R Z7002 u70 70) u94 94),Z1858,Z1858⟩,⟨Z2764,Z7837,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),(R Z4398 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1208,Z5663,Z1208,Z1208⟩,⟨Z2092,(R (R Z7333 u16 16) u80 80),Z2092,Z2092⟩,Z2946⟩,⟨⟨(R u43 Z522 43),(R Z4779 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,(R Z5828 u102 102),Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R Z7425 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5027 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R Z6847 u64 64),Z1589,Z1589⟩,⟨(R u49 Z2524 49),(R Z7653 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R (R Z5413 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1887,(R (R Z7056 u16 16) u80 80),Z1887,Z1887⟩,Z2810⟩,⟨⟨Z320,(R (R Z4506 u62 62) u126 126),Z320,Z320⟩,⟨Z1245,(R (R Z5703 u62 62) u126 126),Z1245,Z1245⟩,⟨Z2177,(R (R Z7355 u16 16) u80 80),Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z586 u16 16),(R Z4854 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1446,(R (R Z6236 u16 16) u80 80),Z1446,Z1446⟩,⟨(R u109 Z2321 109),(R (R Z7460 u64 64) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3382⟩,⟨⟨Z936,Z5211,Z936,Z936⟩,⟨Z1627,(R Z6877 u64 64),Z1627,Z1627⟩,⟨(R u113 Z2558 113),(R Z7701 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4116 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,(R Z5521 u87 87),Z1112,Z1112⟩,⟨Z1964,(R Z7151 u64 64),Z1964,Z1964⟩,Z2852⟩,⟨⟨Z386,Z4596,Z386,Z386⟩,⟨Z1306,Z5757,Z1306,Z1306⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3100⟩,⟨⟨(R u45 Z634 45),(R Z4885 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1471,(R (R Z6766 u16 16) u80 80),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7530 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3488⟩,⟨⟨Z993,Z5262,Z993,Z993⟩,⟨Z1678,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1678,Z1678⟩,⟨Z2650,Z7764,Z2650,Z2650⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4280,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1151,(R (R Z5551 u87 87) u102 102),Z1151,Z1151⟩,⟨Z2050,(R (R Z7310 u16 16) u80 80),Z2050,Z2050⟩,Z2879⟩,⟨⟨Z474,(R (R Z4688 u62 62) u126 126),Z474,Z474⟩,⟨Z1383,(R Z5789 u102 102),Z1383,Z1383⟩,⟨(R u43 Z2249 43),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨Z724,Z4949,Z724,Z724⟩,⟨Z1573,(R Z6792 u64 64),Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z7584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩,⟨⟨Z1009,(R (R Z5310 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1784,(R Z6961 u70 70),Z1784,Z1784⟩,⟨Z2678,(R (R Z7795 u64 64) u94 94),Z2678,Z2678⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z5377,Z1044,Z1044⟩,⟨Z1864,(R (R Z7006 u70 70) u94 94),Z1864,Z1864⟩,⟨(R Z2783 u102 102),(R Z7845 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4410 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,Z5667,Z1219,Z1219⟩,⟨(R Z2096 u102 102),(R (R Z7337 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u107 Z545 107),(R Z4787 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1422,(R (R Z5841 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2307 45),Z7431,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3335⟩,⟨⟨Z883,Z5044,Z883,Z883⟩,⟨Z1599,(R Z6853 u94 94),Z1599,Z1599⟩,⟨(R u49 Z2529 49),(R Z7666 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4044 u8 8) u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R (R Z5462 u62 62) u126 126),Z1100,Z1100⟩,⟨(R u45 Z1892 45),(R (R Z7065 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z330,Z4536,Z330,Z330⟩,⟨(R Z1249 u87 87),Z5711,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2203,(R (R Z7359 u16 16) u80 80),Z2203,Z2203⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z590 u16 16),(R (R Z4868 u8 8) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1450 90),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2326 109),(R Z7467 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3412⟩,⟨⟨Z970,(R Z5225 u87 87),Z970,Z970⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6889 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7729 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4208,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1121,(R Z5525 u87 87),Z1121,Z1121⟩,⟨(R Z2017 u47 47),(R Z7286 u64 64),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4614 u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1353 90),(R Z5764 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2234 107),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3104⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4894 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R (R Z6772 u16 16) u80 80),Z1503,Z1503⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7536 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3495⟩,⟨⟨Z997,Z5271,Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6933 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,(R Z7773 u94 94),Z2663,Z2663⟩,Z3771⟩⟩,⟨⟨⟨Z179,(R (R Z4305 u62 62) u126 126),Z179,Z179⟩,⟨Z1155,(R (R Z5561 u87 87) u102 102),Z1155,Z1155⟩,⟨Z2055,(R (R Z7315 u16 16) u80 80),Z2055,Z2055⟩,Z2883⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4703 u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1394,Z5797,Z1394,Z1394⟩,⟨(R u107 Z2269 107),Z7403,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3310⟩,⟨⟨(R Z750 u47 47),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1577,Z6798,Z1577,Z1577⟩,⟨(R u113 Z2511 113),(R Z7601 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3560⟩,⟨⟨Z1021,(R Z5330 u87 87),Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R Z6967 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),Z7803,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3918 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R (R Z5388 u62 62) u126 126),Z1078,Z1078⟩,⟨Z1876,(R (R Z7015 u64 64) u70 70),Z1876,Z1876⟩,⟨Z2787,(R Z7852 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),Z4472,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1227 u8 8),Z5677,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z554 107),(R Z4794 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R (R Z5850 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u45 Z2311 45),Z7446,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3352⟩,⟨⟨(R Z907 u26 26),(R (R Z5052 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1619 u87 87),Z6860,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2550 113),Z7675,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1104,(R (R Z5479 u62 62) u126 126),Z1104,Z1104⟩,⟨(R Z1939 u102 102),Z7078,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z341,Z4556,Z341,Z341⟩,⟨(R Z1275 u26 26),(R (R Z5723 u62 62) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z612 u80 80),(R Z4873 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1454 90),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2330 45),(R Z7482 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3437⟩,⟨⟨(R Z984 u87 87),Z5249,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1660,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1660,Z1660⟩,⟨(R u113 Z2616 113),Z7742,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R Z5535 u87 87),Z1134,Z1134⟩,⟨(R Z2022 u47 47),(R (R Z7297 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2869⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4632 u102 102),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5771,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z7386 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1514 u94 94),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2482,(R Z7545 u64 64),Z2482,Z2482⟩,Z3501⟩,⟨⟨Z1001,(R (R Z5283 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1743,(R Z6938 u70 70),Z1743,Z1743⟩,⟨Z2669,(R (R Z7781 u64 64) u94 94),Z2669,Z2669⟩,Z3794⟩⟩,⟨⟨⟨Z186,(R (R Z4364 u62 62) u126 126),Z186,Z186⟩,⟨Z1161,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1161,Z1161⟩,⟨Z2063,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2063,Z2063⟩,Z2887⟩,⟨⟨(R u90 Z499 90),(R (R Z4716 u62 62) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1403,Z5807,Z1403,Z1403⟩,⟨(R u107 Z2273 107),(R Z7410 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R Z774 u80 80),Z5009,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 Z1581 63),Z6811,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2515 113),Z7609,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3578⟩,⟨⟨Z1026,(R Z5335 u87 87),Z1026,Z1026⟩,⟨Z1833,(R Z6977 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R Z7816 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4004 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),Z5400,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,(R (R Z7033 u64 64) u70 70),Z1882,Z1882⟩,(R u63 Z2801 63)⟩,⟨⟨Z314,Z4480,Z314,Z314⟩,⟨Z1241,(R (R Z5691 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7350 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z559,(R (R (R Z4811 u8 8) u62 62) u126 126),Z559,Z559⟩,⟨(R u90 Z1442 90),(R (R Z5860 u62 62) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2315 109),(R Z7453 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩,⟨⟨(R u90 Z924 90),Z5198,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6868 u64 64),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2554 113),(R Z7681 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5501 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1956,(R Z7140 u94 94),Z1956,Z1956⟩,Z2844⟩,⟨⟨(R Z350 u87 87),Z4576,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1283 90),(R (R Z5741 u62 62) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2218 43),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3089⟩,⟨⟨(R Z617 u80 80),(R (R Z4879 u8 8) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1464,(R (R Z6730 u64 64) u70 70),Z1464,Z1464⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7502,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3463⟩,⟨⟨Z989,(R (R Z5256 u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z6922 u16 16) u70 70) u80 80),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2645,(R Z7747 u64 64),Z2645,Z2645⟩,Z3758⟩⟩,⟨⟨⟨Z139,(R (R Z4246 u62 62) u126 126),Z139,Z139⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5544 u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2046,(R (R Z7303 u16 16) u80 80),Z2046,Z2046⟩,Z2875⟩,⟨⟨(R u65 Z440 65),(R (R Z4668 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,Z5780,Z1365,Z1365⟩,⟨(R u43 Z2245 43),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4935 u62 62) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1521,(R Z6784 u94 94),Z1521,Z1521⟩,⟨(R Z2486 u80 80),(R Z7563 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3524⟩,⟨⟨Z1005,(R (R Z5301 u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z1778 u102 102),(R (R Z6945 u64 64) u70 70),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2674,(R Z7787 u94 94),Z2674,Z2674⟩,Z3813⟩⟩,⟨⟨⟨Z191,(R Z4384 u87 87),Z191,Z191⟩,⟨Z1167,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1167,Z1167⟩,⟨Z2082,(R (R Z7328 u16 16) u80 80),Z2082,Z2082⟩,(R u49 Z2911 49)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4740 u8 8),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1409,(R Z5818 u102 102),Z1409,Z1409⟩,⟨(R u107 Z2277 107),Z7415,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5018,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1585 63),Z6824,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2520 113),(R Z7643 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3601⟩,⟨⟨Z1031,(R (R Z5361 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1849,(R (R Z6992 u70 70) u94 94),Z1849,Z1849⟩,⟨Z2731,(R Z7829 u64 64),Z2731,Z2731⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z5374 u102 102),Z1038,Z1038⟩,⟨Z1859,(R (R Z7003 u70 70) u94 94),Z1859,Z1859⟩,⟨Z2773,(R Z7839 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),(R Z4400 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1210,(R Z5664 u102 102),Z1210,Z1210⟩,⟨Z2093,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2093,Z2093⟩,Z2949⟩,⟨⟨(R u43 Z525 43),(R Z4781 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1419,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z7427,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1590 63),(R Z6849 u94 94),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2525 49),(R Z7655 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4036 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,(R (R Z5415 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1888,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1888,Z1888⟩,Z2816⟩,⟨⟨(R Z321 u8 8),(R (R Z4508 u62 62) u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1246,(R (R Z5705 u62 62) u126 126),Z1246,Z1246⟩,⟨Z2178,(R (R Z7356 u16 16) u80 80),Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z587 u16 16),(R Z4856 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1447,(R (R Z6253 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u109 Z2323 109),Z7463,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z941,(R (R Z5220 u62 62) u126 126),Z941,Z941⟩,⟨Z1630,(R Z6880 u64 64),Z1630,Z1630⟩,⟨(R u49 Z2576 49),Z7708,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4196,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R Z5522 u87 87),Z1113,Z1113⟩,⟨Z2006,Z7163,Z2006,Z2006⟩,Z2853⟩,⟨⟨Z389,Z4600,Z389,Z389⟩,⟨(R u90 Z1336 90),(R (R Z5759 u62 62) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2228 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3101⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4886 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1472,(R (R Z6767 u16 16) u80 80),Z1472,Z1472⟩,⟨Z2435,(R Z7532 u94 94),Z2435,Z2435⟩,Z3489⟩,⟨⟨Z994,(R (R Z5266 u62 62) u126 126),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,(R Z7765 u64 64),Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨Z172,(R Z4284 u102 102),Z172,Z172⟩,⟨Z1152,(R Z5552 u87 87),Z1152,Z1152⟩,⟨Z2051,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2051,Z2051⟩,Z2880⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4696,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1385,(R Z5791 u102 102),Z1385,Z1385⟩,⟨(R u43 Z2250 43),Z7399,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3307⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4950 u62 62) u126 126),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1574,Z6794,Z1574,Z1574⟩,⟨(R u113 Z2508 113),(R Z7588 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3553⟩,⟨⟨Z1016,Z5324,Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R (R Z6962 u70 70) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2679,Z7797,Z2679,Z2679⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z5378,Z1065,Z1065⟩,⟨Z1870,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1870,Z1870⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7847 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4412 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1223,Z5669,Z1223,Z1223⟩,⟨(R Z2097 u102 102),(R (R Z7338 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z547 107),(R Z4788 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,Z5843,Z1423,Z1423⟩,⟨(R u45 Z2308 45),(R Z7433 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3337⟩,⟨⟨(R Z904 u26 26),(R (R Z5045 u62 62) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1601,(R (R Z6855 u64 64) u94 94),Z1601,Z1601⟩,⟨(R u49 Z2531 49),(R Z7672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5471 u62 62) u126 126),Z1101,Z1101⟩,⟨(R u45 Z1898 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2836 u87 87)⟩,⟨⟨Z331,(R (R Z4545 u62 62) u126 126),Z331,Z331⟩,⟨(R Z1251 u87 87),Z5714,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2204,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2204,Z2204⟩,Z3052⟩,⟨⟨(R Z591 u16 16),(R Z4869 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1451 90),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2327 109),Z7474,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3418⟩,⟨⟨Z971,(R (R (R Z5233 u62 62) u87 87) u126 126),Z971,Z971⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6892 u70 70) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7736 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,(R Z5527 u87 87),Z1122,Z1122⟩,⟨(R Z2018 u47 47),(R (R Z7293 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z402 u70 70),(R (R Z4616 u62 62) u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5765 u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z7383 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),(R Z4895 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R (R Z6773 u16 16) u80 80),Z1507,Z1507⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7538 u64 64) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3496⟩,⟨⟨Z998,Z5272,Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6934 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2664,(R Z7776 u94 94),Z2664,Z2664⟩,Z3773⟩⟩,⟨⟨⟨Z181,(R (R Z4307 u62 62) u126 126),Z181,Z181⟩,⟨Z1158,(R (R Z5563 u87 87) u102 102),Z1158,Z1158⟩,⟨Z2057,(R (R Z7317 u16 16) u80 80),Z2057,Z2057⟩,Z2884⟩,⟨⟨(R u78 Z496 78),(R (R Z4704 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,Z5798,Z1395,Z1395⟩,⟨(R u107 Z2270 107),Z7405,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z767,Z4992,Z767,Z767⟩,⟨Z1578,Z6801,Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R Z7602 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3561⟩,⟨⟨Z1022,(R Z5331 u87 87),Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R (R Z6970 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),Z7809,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3919 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z5390 u102 102),Z1088,Z1088⟩,⟨Z1879,(R Z7023 u70 70),Z1879,Z1879⟩,(R u63 Z2795 63)⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4474,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1238,(R (R Z5678 u62 62) u126 126),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7343 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u107 Z556 107),(R Z4795 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,Z5854,Z1433,Z1433⟩,⟨(R (R u45 Z2312 45) u47 47),Z7448,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3353⟩,⟨⟨(R Z908 u26 26),(R (R Z5054 u62 62) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6862 u64 64),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2551 113),(R Z7677 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1105,Z1105⟩,⟨Z1944,(R Z7086 u94 94),Z1944,Z1944⟩,Z2840⟩,⟨⟨Z344,(R Z4560 u102 102),Z344,Z344⟩,⟨(R Z1276 u26 26),(R (R (R Z5730 u62 62) u102 102) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2213 43),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4874 u8 8) u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1455 90),(R Z6716 u70 70),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2331 45),(R Z7485 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3439⟩,⟨⟨(R Z985 u87 87),(R Z5250 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1669,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1669,Z1669⟩,⟨(R u113 Z2617 113),Z7743,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4236,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z5536 u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2032,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2032,Z2032⟩,Z2870⟩,⟨⟨(R u1 Z414 1),(R Z4636 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5772 u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2241 107),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4901 u8 8) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1515 u94 94),Z6779,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2483 u80 80),Z7552,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3505⟩,⟨⟨Z1002,(R Z5289 u102 102),Z1002,Z1002⟩,⟨Z1748,(R Z6940 u70 70),Z1748,Z1748⟩,⟨Z2671,(R Z7782 u94 94),Z2671,Z2671⟩,Z3799⟩⟩,⟨⟨⟨Z187,(R Z4376 u87 87),Z187,Z187⟩,⟨Z1162,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1162,Z1162⟩,⟨Z2066,(R (R Z7324 u16 16) u80 80),Z2066,Z2066⟩,Z2889⟩,⟨⟨(R u90 Z501 90),(R (R Z4722 u62 62) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1404,(R (R Z5809 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2274 107),Z7411,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z775 u80 80),(R (R Z5010 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 Z1582 63),(R Z6817 u64 64),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2516 113),(R Z7611 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3579⟩,⟨⟨Z1027,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1027,Z1027⟩,⟨Z1837,(R Z6978 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7822 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4012 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R (R Z5406 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1884,(R (R Z7035 u64 64) u70 70),Z1884,Z1884⟩,(R u63 Z2804 63)⟩,⟨⟨Z315,(R Z4484 u102 102),Z315,Z315⟩,⟨Z1242,Z5695,Z1242,Z1242⟩,⟨Z2155,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2155,Z2155⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z565,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z565,Z565⟩,⟨(R u90 Z1443 90),(R (R Z5864 u62 62) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2316 109),(R Z7455 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩,⟨⟨(R u90 Z926 90),Z5201,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6869,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2555 113),Z7682,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4113 u62 62) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1109,Z5503,Z1109,Z1109⟩,⟨Z1959,(R Z7141 u94 94),Z1959,Z1959⟩,Z2846⟩,⟨⟨(R Z351 u87 87),Z4580,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1284 90),(R (R Z5745 u62 62) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2222 43),(R (R Z7370 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3093⟩,⟨⟨Z618,(R (R Z4880 u8 8) u102 102),Z618,Z618⟩,⟨Z1466,(R Z6739 u94 94),Z1466,Z1466⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7507,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3464⟩,⟨⟨Z990,Z5258,Z990,Z990⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2646,Z7749,Z2646,Z2646⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4248 u62 62) u126 126),Z141,Z141⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z5546 u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2047,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2047,Z2047⟩,Z2876⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1371,(R (R Z5781 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u43 Z2246 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z4938 u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6785,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2495 49),(R Z7569 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3528⟩,⟨⟨Z1006,(R (R Z5305 u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1779 u102 102),(R Z6947 u70 70),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2675,(R Z7788 u94 94),Z2675,Z2675⟩,Z3823⟩⟩,⟨⟨⟨Z192,(R Z4388 u87 87),Z192,Z192⟩,⟨Z1201,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1201,Z1201⟩,⟨Z2083,(R (R Z7329 u16 16) u80 80),Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨(R u90 Z505 90),(R Z4748 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1410,(R Z5819 u102 102),Z1410,Z1410⟩,⟨(R u107 Z2278 107),Z7419,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5019 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1586,(R Z6828 u64 64),Z1586,Z1586⟩,⟨(R u113 Z2521 113),Z7644,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3602⟩,⟨⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z1850,(R Z6997 u70 70),Z1850,Z1850⟩,⟨Z2734,Z7833,Z2734,Z2734⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1040,Z5375,Z1040,Z1040⟩,⟨Z1862,(R (R Z7004 u70 70) u94 94),Z1862,Z1862⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7841 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4404 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,Z5665,Z1212,Z1212⟩,⟨Z2094,(R (R Z7335 u16 16) u80 80),Z2094,Z2094⟩,Z2960⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1420,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1420,Z1420⟩,⟨(R u45 Z2301 45),Z7429,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5040 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 Z1591 63),(R Z6850 u94 94),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2526 49),(R Z7656 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1098,Z1098⟩,⟨Z1889,(R (R Z7060 u16 16) u80 80),Z1889,Z1889⟩,Z2819⟩,⟨⟨(R Z323 u8 8),Z4520,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1247,Z5708,Z1247,Z1247⟩,⟨Z2201,(R (R Z7357 u16 16) u80 80),Z2201,Z2201⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4857 u8 8) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1448,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1448,Z1448⟩,⟨(R u109 Z2324 109),Z7464,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3388⟩,⟨⟨Z945,(R Z5223 u87 87),Z945,Z945⟩,⟨Z1636,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1636,Z1636⟩,⟨(R u49 Z2578 49),Z7709,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4200 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5523 u87 87),Z1114,Z1114⟩,⟨Z2012,(R Z7166 u64 64),Z2012,Z2012⟩,Z2856⟩,⟨⟨Z398,Z4604,Z398,Z398⟩,⟨(R u90 Z1341 90),(R Z5761 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2229 107),(R (R Z7378 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3102⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1477,(R (R Z6769 u16 16) u80 80),Z1477,Z1477⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7533 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3491⟩,⟨⟨Z995,(R Z5269 u102 102),Z995,Z995⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2659,(R Z7767 u64 64),Z2659,Z2659⟩,Z3764⟩⟩,⟨⟨⟨Z173,Z4296,Z173,Z173⟩,⟨Z1153,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1153,Z1153⟩,⟨Z2052,(R (R Z7312 u16 16) u80 80),Z2052,Z2052⟩,Z2881⟩,⟨⟨(R u78 Z486 78),Z4700,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R Z5792 u102 102),Z1391,Z1391⟩,⟨(R u43 Z2251 43),Z7401,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3308⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4964 u62 62) u126 126),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1575,Z6796,Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z7593,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3555⟩,⟨⟨Z1018,(R (R Z5325 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u43 Z1801 43),(R Z6963 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2680,Z7798,Z2680,Z2680⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5379,Z1076,Z1076⟩,⟨Z1874,(R Z7012 u70 70),Z1874,Z1874⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7848 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1224 u8 8),(R (R Z5670 u62 62) u126 126),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2099 u102 102),(R (R Z7339 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z548 107),(R Z4790 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,(R (R Z5845 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2309 45),(R Z7443 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3339⟩,⟨⟨(R Z905 u26 26),Z5048,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1604,Z6856,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z7673,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4066 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z5477,Z1102,Z1102⟩,⟨(R u109 Z1930 109),Z7070,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨Z333,(R (R Z4547 u62 62) u126 126),Z333,Z333⟩,⟨Z1254,(R (R Z5715 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2205,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2205,Z2205⟩,Z3067⟩,⟨⟨Z593,(R Z4871 u8 8),Z593,Z593⟩,⟨(R u90 Z1452 90),(R Z6626 u64 64),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2328 109),Z7475,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨Z982,Z5247,Z982,Z982⟩,⟨Z1656,(R Z6897 u70 70),Z1656,Z1656⟩,⟨(R u113 Z2605 113),(R Z7737 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1125,Z1125⟩,⟨(R Z2020 u47 47),(R (R Z7294 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4624 u102 102),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5766 u62 62) u102 102) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z7384 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,(R (R Z6775 u16 16) u80 80),Z1509,Z1509⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7541,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3498⟩,⟨⟨Z999,(R (R Z5275 u62 62) u126 126),Z999,Z999⟩,⟨Z1731,(R Z6936 u70 70),Z1731,Z1731⟩,⟨Z2667,(R Z7777 u94 94),Z2667,Z2667⟩,Z3774⟩⟩,⟨⟨⟨Z184,Z4352,Z184,Z184⟩,⟨Z1159,(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),Z1159,Z1159⟩,⟨Z2060,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2060,Z2060⟩,Z2885⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4712,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1397,(R (R Z5800 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z7406,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨(R Z772 u80 80),Z4999,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 Z1579 63),Z6802,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2513 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩,⟨⟨Z1023,(R (R Z5332 u87 87) u102 102),Z1023,Z1023⟩,⟨(R u107 Z1827 107),(R Z6972 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),(R Z7811 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1089 u87 87),(R Z5393 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1880,(R Z7027 u70 70),Z1880,Z1880⟩,(R u63 Z2796 63)⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4476,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1239,(R Z5684 u102 102),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7345 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z557 107),(R Z4796 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1440 90),(R (R Z5855 u62 62) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2313 109),Z7449,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R u90 Z920 90),(R Z5194 u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1621 u127 127),Z6864,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2552 113),Z7678,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R Z5492 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1950,(R Z7098 u94 94),Z1950,Z1950⟩,Z2841⟩,⟨⟨(R Z347 u87 87),Z4568,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1279 u26 26),(R (R Z5736 u62 62) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2214 43),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3083⟩,⟨⟨Z615,(R (R Z4876 u8 8) u102 102),Z615,Z615⟩,⟨Z1457,(R (R Z6722 u70 70) u94 94),Z1457,Z1457⟩,⟨(R u45 Z2334 45),(R Z7487 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨Z986,Z5252,Z986,Z986⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R (R Z6919 u16 16) u70 70) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2626,Z7744,Z2626,Z2626⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4240,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u94 94),(R Z5537 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2043,(R (R Z7301 u16 16) u80 80),Z2043,Z2043⟩,Z2871⟩,⟨⟨(R u1 Z420 1),(R Z4640 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,Z5775,Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4927,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1516 u94 94),Z6781,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2484 u80 80),Z7557,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3506⟩,⟨⟨Z1003,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1003,Z1003⟩,⟨Z1751,(R Z6941 u70 70),Z1751,Z1751⟩,⟨Z2672,(R Z7783 u94 94),Z2672,Z2672⟩,Z3800⟩⟩,⟨⟨⟨Z188,(R Z4378 u87 87),Z188,Z188⟩,⟨Z1163,(R Z5577 u87 87),Z1163,Z1163⟩,⟨Z2080,(R (R Z7326 u16 16) u80 80),Z2080,Z2080⟩,Z2891⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4724 u62 62) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1407,(R (R Z5812 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2275 107),Z7413,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3316 u126 126)⟩,⟨⟨Z776,(R Z5013 u102 102),Z776,Z776⟩,⟨Z1583,Z6819,Z1583,Z1583⟩,⟨(R u113 Z2517 113),(R Z7622 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3598⟩,⟨⟨Z1028,Z5353,Z1028,Z1028⟩,⟨Z1843,(R Z6979 u70 70),Z1843,Z1843⟩,⟨(R u113 Z2725 113),Z7823,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),Z5408,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1885,(R (R Z7036 u64 64) u70 70),Z1885,Z1885⟩,(R u63 Z2805 63)⟩,⟨⟨Z317,Z4496,Z317,Z317⟩,⟨Z1243,(R (R Z5696 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2175,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2175,Z2175⟩,(R u43 Z3019 43)⟩,⟨⟨Z573,(R Z4846 u8 8),Z573,Z573⟩,⟨Z1444,(R (R Z5866 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R Z7456 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩,⟨⟨(R u90 Z927 90),Z5204,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1625,(R Z6873 u64 64),Z1625,Z1625⟩,⟨(R u113 Z2556 113),(R Z7684 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3683⟩⟩,⟨⟨⟨Z88,(R (R Z4114 u62 62) u126 126),Z88,Z88⟩,⟨Z1110,(R (R Z5504 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1961,(R Z7142 u94 94),Z1961,Z1961⟩,Z2847⟩,⟨⟨(R Z352 u87 87),(R (R Z4584 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1286 90),(R (R Z5748 u62 62) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2223 43),(R (R Z7371 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3096⟩,⟨⟨(R u45 Z631 45),(R (R (R (R Z4881 u8 8) u62 62) u102 102) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1467,(R Z6747 u64 64),Z1467,Z1467⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7511 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3465⟩,⟨⟨Z991,(R Z5260 u102 102),Z991,Z991⟩,⟨(R Z1676 u80 80),(R (R (R Z6926 u16 16) u70 70) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2647,Z7759,Z2647,Z2647⟩,Z3760⟩⟩,⟨⟨⟨Z156,(R Z4258 u87 87),Z156,Z156⟩,⟨Z1149,(R Z5548 u87 87),Z1149,Z1149⟩,⟨Z2048,(R (R Z7307 u16 16) u80 80),Z2048,Z2048⟩,Z2877⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨Z1381,(R (R Z5784 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u43 Z2247 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4940,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z6788,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u49 Z2505 49),Z7574,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩,⟨⟨Z1007,Z5307,Z1007,Z1007⟩,⟨(R Z1780 u102 102),(R (R Z6950 u70 70) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2676,(R (R Z7790 u64 64) u94 94),Z2676,Z2676⟩,Z3825⟩⟩,⟨⟨⟨Z193,(R (R Z4390 u87 87) u102 102),Z193,Z193⟩,⟨Z1203,Z5653,Z1203,Z1203⟩,⟨Z2084,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2084,Z2084⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R (R (R Z4749 u8 8) u62 62) u126 126),Z512,Z512⟩,⟨Z1411,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1411,Z1411⟩,⟨Z2294,(R Z7422 u64 64),Z2294,Z2294⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1587 63),(R Z6839 u94 94),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2522,Z7647,Z2522,Z2522⟩,Z3613⟩,⟨⟨Z1033,Z5368,Z1033,Z1033⟩,⟨Z1853,(R (R Z7000 u64 64) u70 70),Z1853,Z1853⟩,⟨Z2750,Z7834,Z2750,Z2750⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,Z5376,Z1041,Z1041⟩,⟨Z1863,(R (R Z7005 u70 70) u94 94),Z1863,Z1863⟩,⟨(R Z2782 u126 126),Z7843,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4408 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,Z5666,Z1216,Z1216⟩,⟨Z2095,(R (R Z7336 u16 16) u80 80),Z2095,Z2095⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u107 Z542 107),(R (R Z4785 u8 8) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2306 45),Z7430,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1592 63),(R Z6851 u94 94),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2528 49),(R (R Z7659 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R (R Z5452 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1890,(R (R Z7062 u16 16) u80 80),Z1890,Z1890⟩,(R Z2834 u127 127)⟩,⟨⟨Z328,(R Z4524 u102 102),Z328,Z328⟩,⟨(R Z1248 u87 87),(R Z5709 u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2202,(R (R Z7358 u16 16) u80 80),Z2202,Z2202⟩,(R u107 Z3045 107)⟩,⟨⟨Z589,(R (R (R Z4866 u8 8) u62 62) u126 126),Z589,Z589⟩,⟨Z1449,(R (R Z6280 u16 16) u80 80),Z1449,Z1449⟩,⟨(R u109 Z2325 109),Z7465,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3390⟩,⟨⟨Z959,(R Z5224 u87 87),Z959,Z959⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6886 u70 70),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7722 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,(R (R Z5524 u87 87) u102 102),Z1115,Z1115⟩,⟨Z2015,(R Z7171 u64 64),Z2015,Z2015⟩,Z2859⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4612,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u90 Z1347 90),(R Z5763 u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2230 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3103⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1483,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1483,Z1483⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7534 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3493⟩,⟨⟨Z996,Z5270,Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6932 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,(R Z7772 u94 94),Z2660,Z2660⟩,Z3767⟩⟩,⟨⟨⟨Z174,Z4300,Z174,Z174⟩,⟨Z1154,(R (R Z5559 u87 87) u102 102),Z1154,Z1154⟩,⟨Z2054,(R (R Z7314 u16 16) u80 80),Z2054,Z2054⟩,Z2882⟩,⟨⟨(R u90 Z488 90),(R (R Z4701 u62 62) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1393,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1393,Z1393⟩,⟨(R u43 Z2252 43),(R Z7402 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3309⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4969 u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),(R Z6797 u94 94),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2510 113),(R Z7597 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3559⟩,⟨⟨Z1019,(R Z5329 u87 87),Z1019,Z1019⟩,⟨Z1807,(R Z6966 u70 70),Z1807,Z1807⟩,⟨(R u49 Z2682 49),(R Z7802 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5380 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1875,(R Z7013 u70 70),Z1875,Z1875⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7851 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4416 u62 62) u87 87) u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1225 u8 8),(R Z5672 u102 102),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2101 u102 102),(R (R Z7340 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z551 107),(R (R Z4791 u8 8) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,(R (R Z5848 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u45 Z2310 45),(R Z7444 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351⟩,⟨⟨Z906,(R (R Z5049 u62 62) u126 126),Z906,Z906⟩,⟨Z1610,Z6858,Z1610,Z1610⟩,⟨(R u113 Z2549 113),Z7674,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4068 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5478,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z7073 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨Z335,(R (R Z4548 u62 62) u126 126),Z335,Z335⟩,⟨Z1267,Z5722,Z1267,Z1267⟩,⟨Z2206,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2206,Z2206⟩,(R Z3075 u64 64)⟩,⟨⟨Z605,(R Z4872 u8 8),Z605,Z605⟩,⟨(R u90 Z1453 90),(R Z6628 u64 64),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2329,Z7479,Z2329,Z2329⟩,Z3434⟩,⟨⟨(R Z983 u87 87),Z5248,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1658,(R (R Z6900 u64 64) u70 70),Z1658,Z1658⟩,⟨(R u113 Z2614 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4224 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,(R Z5532 u87 87),Z1128,Z1128⟩,⟨(R Z2021 u47 47),(R (R Z7295 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2868⟩,⟨⟨(R Z404 u80 80),(R Z4628 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5769,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7385 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u109 Z660 109),(R Z4898 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),(R (R Z6776 u16 16) u80 80),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2478,Z7543,Z2478,Z2478⟩,Z3500⟩,⟨⟨Z1000,(R Z5277 u102 102),Z1000,Z1000⟩,⟨Z1742,(R (R Z6937 u70 70) u94 94),Z1742,Z1742⟩,⟨Z2668,(R Z7779 u94 94),Z2668,Z2668⟩,Z3793⟩⟩,⟨⟨⟨Z185,(R (R Z4362 u62 62) u126 126),Z185,Z185⟩,⟨Z1160,(R Z5568 u87 87),Z1160,Z1160⟩,⟨Z2061,(R (R Z7320 u16 16) u80 80),Z2061,Z2061⟩,Z2886⟩,⟨⟨(R u78 Z498 78),(R (R Z4714 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1400,(R (R Z5805 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u107 Z2272 107),Z7407,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z5000 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1580,(R Z6805 u64 64),Z1580,Z1580⟩,⟨(R u113 Z2514 113),Z7608,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨Z1024,(R Z5333 u87 87),Z1024,Z1024⟩,⟨(R u107 Z1828 107),(R (R Z6973 u70 70) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R Z7814 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3996 u8 8) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1090 u87 87),(R (R (R Z5395 u62 62) u102 102) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1881,(R (R Z7030 u64 64) u70 70),Z1881,Z1881⟩,Z2797⟩,⟨⟨Z300,Z4478,Z300,Z300⟩,⟨Z1240,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7347 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1441 90),(R (R Z5858 u62 62) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2314 109),(R Z7452 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R u90 Z923 90),Z5197,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6865,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2553 113),Z7679,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4092 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5497 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1955,(R Z7138 u94 94),Z1955,Z1955⟩,Z2843⟩,⟨⟨(R Z349 u87 87),Z4572,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1281 90),Z5740,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2217 43),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3085⟩,⟨⟨(R Z616 u80 80),(R (R Z4878 u8 8) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1458,(R Z6724 u70 70),Z1458,Z1458⟩,⟨(R u109 Z2356 109),(R Z7500 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩,⟨⟨(R Z988 u87 87),Z5253,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1673 u94 94),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2628,Z7745,Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R (R Z5540 u62 62) u87 87) u126 126),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2044,(R (R Z7302 u16 16) u80 80),Z2044,Z2044⟩,Z2874⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4644 u62 62) u102 102) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5779,Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4934,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R Z1517 u94 94),Z6783,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2485 u80 80),(R Z7560 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3517⟩,⟨⟨Z1004,(R (R Z5296 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1754,(R Z6942 u70 70),Z1754,Z1754⟩,⟨Z2673,(R (R Z7786 u64 64) u94 94),Z2673,Z2673⟩,Z3811⟩⟩,⟨⟨⟨Z189,(R Z4380 u87 87),Z189,Z189⟩,⟨Z1164,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1164,Z1164⟩,⟨Z2081,(R (R Z7327 u16 16) u80 80),Z2081,Z2081⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z503 78),(R Z4735 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1408,(R (R Z5814 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2276 107),(R Z7414 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3317⟩,⟨⟨Z830,Z5014,Z830,Z830⟩,⟨Z1584,(R Z6820 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2518 113),Z7623,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3599⟩,⟨⟨Z1029,Z5360,Z1029,Z1029⟩,⟨Z1847,(R (R Z6981 u64 64) u70 70),Z1847,Z1847⟩,⟨(R u113 Z2726 113),(R Z7826 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4020 u8 8) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5410 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1886,(R (R Z7054 u16 16) u80 80),Z1886,Z1886⟩,(R u63 Z2807 63)⟩,⟨⟨Z318,Z4504,Z318,Z318⟩,⟨Z1244,(R (R Z5700 u62 62) u126 126),Z1244,Z1244⟩,⟨Z2176,(R (R Z7354 u16 16) u80 80),Z2176,Z2176⟩,(R u107 Z3028 107)⟩,⟨⟨Z579,(R (R (R Z4847 u8 8) u62 62) u126 126),Z579,Z579⟩,⟨Z1445,(R (R Z5869 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R Z7457 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3378⟩,⟨⟨Z932,(R (R Z5206 u62 62) u126 126),Z932,Z932⟩,⟨Z1626,Z6874,Z1626,Z1626⟩,⟨(R u113 Z2557 113),(R Z7686 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4115 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R (R Z5506 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1962,Z7149,Z1962,Z1962⟩,Z2850⟩,⟨⟨Z385,(R Z4592 u102 102),Z385,Z385⟩,⟨(R u90 Z1287 90),(R (R Z5750 u62 62) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2224 43),(R (R Z7374 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3098⟩,⟨⟨(R u45 Z633 45),(R Z4884 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1468,(R (R Z6765 u16 16) u80 80),Z1468,Z1468⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7526,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩,⟨⟨Z992,Z5261,Z992,Z992⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R Z6927 u16 16) u70 70) u80 80),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2648,(R Z7762 u64 64),Z2648,Z2648⟩,Z3761⟩⟩,⟨⟨⟨Z161,(R Z4260 u87 87),Z161,Z161⟩,⟨Z1150,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1150,Z1150⟩,⟨Z2049,(R (R Z7308 u16 16) u80 80),Z2049,Z2049⟩,Z2878⟩,⟨⟨Z463,Z4684,Z463,Z463⟩,⟨Z1382,(R (R Z5786 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u43 Z2248 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4942,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1572,Z6789,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z7577 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩,⟨⟨Z1008,(R (R Z5308 u62 62) u126 126),Z1008,Z1008⟩,⟨(R Z1782 u102 102),(R Z6959 u70 70),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2677,(R (R Z7793 u64 64) u94 94),Z2677,Z2677⟩,Z3826⟩⟩,⟨⟨⟨Z194,(R (R Z4392 u87 87) u102 102),Z194,Z194⟩,⟨Z1206,(R (R Z5661 u62 62) u126 126),Z1206,Z1206⟩,⟨Z2085,(R (R Z7332 u16 16) u80 80),Z2085,Z2085⟩,Z2942⟩,⟨⟨(R u43 Z519 43),(R Z4768 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z7424,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5024,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 Z1588 63),Z6843,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2523 49),(R Z7651 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨Z1036,(R (R Z5371 u62 62) u126 126),Z1036,Z1036⟩,⟨Z1856,(R (R Z7001 u70 70) u94 94),Z1856,Z1856⟩,⟨Z2757,(R Z7836 u64 64),Z2757,Z2757⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21943 ok21943)
