import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s10403 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 15101272265) (lf 14227767324) (lf 77978150488493595035746308)) (node (lf 29139004497941) (lf 128108541542600) (lf 138552290541646) (lf 29139004497941)) (node (lf 59926403915789) (lf 3227925) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 3383707) (lf 99135164195684672269221896) (lf 99135164195684672269221896))) (node (node (lf 13221601413) (lf 6510321693) (lf 11274813480) (lf 13221601413)) (node (lf 1253527) (lf 2007157) (lf 134149814779916) (lf 1253527)) (node (lf 64325255864371) (lf 3326251) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306960629957) (lf 138546787074083) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 24740957921293) (lf 1843423) (lf 954862082686713908) (lf 24740957921293)) (node (lf 1279072873654468628) (lf 7852597305) (lf 93469494558756) (lf 1279072873654468628)) (node (lf 12416622761) (lf 3457353) (lf 12416622761) (lf 12416622761)) (node (lf 123709085556937) (lf 123151745286160) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 9346855575561) (lf 16443580645) (lf 1135023662652096570) (lf 9346855575561)) (node (lf 125906229502117) (lf 141304224768237) (lf 129756331606096) (lf 125906229502117)) (node (lf 1613893) (lf 3309923) (lf 1613893) (lf 1613893)) (node (lf 581655) (lf 83567179153432) (lf 581655) (lf 581655)))) (node (node (node (lf 1335429) (lf 1007709) (lf 11543085086) (lf 1335429)) (node (lf 46732801187861) (lf 15906726091) (lf 16912466044) (lf 46732801187861)) (node (lf 1450033) (lf 3473689) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 3539327) (lf 1663051) (lf 1663051))) (node (node (lf 1122313) (lf 6241755165) (lf 11543199788) (lf 1122313)) (node (lf 10330573028832560988180) (lf 7852564565) (lf 90169885884436) (lf 10330573028832560988180)) (node (lf 64325255864357) (lf 3506491) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 13826023502) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 112711552835723) (lf 1585320401457348688) (lf 900818889976905780) (lf 112711552835723)) (node (lf 1288081172555055126) (lf 1693418338057388088) (lf 134151425392676) (lf 1288081172555055126)) (node (lf 1414197357163462682) (lf 3440975) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1744981) (lf 13825064976) (lf 1744981) (lf 1744981))) (node (node (lf 26939175837705) (lf 16443547845) (lf 13690830912) (lf 26939175837705)) (node (lf 6789194545579406164104) (lf 1720444884832075870) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125907840344261) (lf 3252619) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076798002143725928598) (lf 1134990677303099416) (lf 9076798002143725928598) (lf 9076798002143725928598)))) (node (node (node (lf 1335443) (lf 614427) (lf 524318) (lf 1335443)) (node (lf 117110136316053) (lf 139104127639757) (lf 720654015100207116) (lf 117110136316053)) (node (lf 11879686313) (lf 3440925) (lf 11879686313) (lf 11879686313)) (node (lf 13893214411) (lf 1597456) (lf 13893214411) (lf 13893214411))) (node (node (lf 1006739467) (lf 16980386013) (lf 116559775957036) (lf 1006739467)) (node (lf 101715631349909) (lf 139104664330421) (lf 134150351650836) (lf 101715631349909)) (node (lf 1107986675349635222) (lf 3440961) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191291231262545068174) (lf 229392) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 112161729912964) (lf 9445746397716005191840) (lf 12080627764) (lf 112161729912964)) (node (lf 1835169) (lf 8523833451) (lf 7674728336952530599984) (lf 1835169)) (node (lf 21475369016) (lf 3424599) (lf 21475369016) (lf 21475369016)) (node (lf 134704470204565) (lf 10200776728) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 10035389073414974177288) (lf 16577798375) (lf 15033172032) (lf 10035389073414974177288)) (node (lf 15772000427) (lf 2105568) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 3449251) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 794713) (lf 11274616860) (lf 794713) (lf 794713)))) (node (node (node (lf 4630618117) (lf 2056395) (lf 1032222) (lf 4630618117)) (node (lf 1237015) (lf 1648386740300103782) (lf 90169349013516) (lf 1237015)) (node (lf 16308936883) (lf 3440927) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 475171) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 13624254603) (lf 794719) (lf 12080070708) (lf 13624254603)) (node (lf 3959660571) (lf 1135041811574325428) (lf 11946688562) (lf 3959660571)) (node (lf 3825639465) (lf 3227973) (lf 3825639465) (lf 3825639465)) (node (lf 44535388905489) (lf 12080021520) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 43432789794823) (lf 1990887) (lf 13690830906) (lf 43432789794823)) (node (lf 1351843) (lf 2072701) (lf 134152364916786) (lf 1351843)) (node (lf 565315) (lf 3408225) (lf 565315) (lf 565315)) (node (lf 974937) (lf 94568200896536) (lf 974937) (lf 974937))) (node (node (lf 10403094675) (lf 1908841) (lf 13422805064) (lf 10403094675)) (node (lf 24741897609229) (lf 3244301) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 3391869) (lf 13893165191) (lf 13893165191)) (node (lf 729113) (lf 524316) (lf 729113) (lf 729113))))) (node (node (node (node (lf 1106053) (lf 15101272217) (lf 15033171996) (lf 1106053)) (node (lf 46731190542357) (lf 7449960491) (lf 13825458254) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 3375385) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 3408255) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 11074183301) (lf 6241820749) (lf 116559507521576) (lf 11074183301)) (node (lf 1237139) (lf 7852679253) (lf 17181016076) (lf 1237139)) (node (lf 29140480991253) (lf 3309873) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 138546787147834) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 42333143965709) (lf 1827023) (lf 1008905279020466228) (lf 42333143965709)) (node (lf 1279072873654468620) (lf 1693418338862825560) (lf 97867541135396) (lf 1279072873654468620)) (node (lf 12416622745) (lf 3342667) (lf 12416622745) (lf 12416622745)) (node (lf 696403) (lf 524304) (lf 696403) (lf 696403))) (node (node (lf 26939175854093) (lf 15638241477) (lf 16912449594) (lf 26939175854093)) (node (lf 8412526040113556504708) (lf 141304224719085) (lf 17181802604) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 3244397) (lf 46734412161093) (lf 46734412161093)) (node (lf 974871) (lf 10201022488) (lf 974871) (lf 974871)))) (node (node (node (lf 1597573) (lf 761883) (lf 900818886352863262) (lf 1597573)) (node (lf 83418980840614172431630340) (lf 15906726059) (lf 720652915320127496) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 3490073) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302231115) (lf 286736) (lf 5302231115) (lf 5302231115))) (node (node (lf 40133852274697) (lf 8389369885) (lf 11543248940) (lf 40133852274697)) (node (lf 10330573028832560988168) (lf 7852433461) (lf 1153018271562596372) (lf 10330573028832560988168)) (node (lf 64324987297813) (lf 3350935) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 1335422) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 112711552835717) (lf 141302345375905) (lf 112162266251316) (lf 112711552835717)) (node (lf 1288081172555055118) (lf 1693417238545760312) (lf 17181212708) (lf 1288081172555055118)) (node (lf 1414197357163397146) (lf 3457359) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 64327135043605) (lf 14227767312) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 44531361882121) (lf 16443547813) (lf 13825065024) (lf 44531361882121)) (node (lf 8560118009301034123428) (lf 1720444884563640414) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377247941) (lf 3375481) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510288981) (lf 138548666662936) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 1597587) (lf 1007643) (lf 13690830878) (lf 1597587)) (node (lf 810731505810817156) (lf 139104127590605) (lf 81373255860236) (lf 810731505810817156)) (node (lf 1466419) (lf 3490077) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 138546786885648) (lf 1679437) (lf 1679437))) (node (node (lf 5033287691) (lf 14832804045) (lf 138550008840236) (lf 5033287691)) (node (lf 7969822190145161576596) (lf 134705544077493) (lf 17181081620) (lf 7969822190145161576596)) (node (lf 1515577) (lf 3506497) (lf 1515577) (lf 1515577)) (node (lf 1712209) (lf 245776) (lf 1712209) (lf 1712209))) (node (node (lf 1171471) (lf 942187) (lf 524346) (lf 1171471)) (node (lf 15033704600) (lf 8523833403) (lf 1153029268558086192) (lf 15033704600)) (node (lf 21475369008) (lf 3391835) (lf 21475369008) (lf 21475369008)) (node (lf 9003002018649834406084) (lf 810731499300306968) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 10035389090457605750796) (lf 15638257863) (lf 16912449600) (lf 10035389090457605750796)) (node (lf 1053936882281627786) (lf 3227907) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302198343) (lf 3506553) (lf 5302198343) (lf 5302198343)) (node (lf 6510288921) (lf 11543085084) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 10000343173) (lf 9224371956932425629850) (lf 98967321215016) (lf 10000343173)) (node (lf 2080579607) (lf 16040943823) (lf 93467883945996) (lf 2080579607)) (node (lf 1089970077883973778) (lf 3473695) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 130305886871749) (lf 1335354) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 13624500363) (lf 778319) (lf 1135006070465839156) (lf 13624500363)) (node (lf 3959676955) (lf 1040503) (lf 15839002732) (lf 3959676955)) (node (lf 3825639449) (lf 3375433) (lf 3825639449) (lf 3825639449)) (node (lf 114912858317001) (lf 4295442448) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 9961593089371192508422) (lf 8929278100447367282850) (lf 1135019264605519930) (lf 9961593089371192508422)) (node (lf 1400995) (lf 1711436586065756252) (lf 17181327410) (lf 1400995)) (node (lf 614467) (lf 3440993) (lf 614467) (lf 614467)) (node (lf 729111) (lf 810731500105793560) (lf 729111) (lf 729111))) (node (node (lf 12013707411) (lf 7047028777) (lf 116561923440716) (lf 12013707411)) (node (lf 59926403964965) (lf 3293455) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 3416479) (lf 1646665) (lf 1646665)) (node (lf 15101272277) (lf 13422362652) (lf 15101272277) (lf 15101272277))))) (node (node (node (node (lf 1138821) (lf 14564270233) (lf 16912449564) (lf 1138821)) (node (lf 46732801155093) (lf 7181262891) (lf 123159530176596) (lf 46732801155093)) (node (lf 1062946280693907596) (lf 3408153) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912455598217) (lf 3441023) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 13221666949) (lf 8389369941) (lf 11275321384) (lf 13221666949)) (node (lf 1253401) (lf 8389566549) (lf 792721504877281294) (lf 1253401)) (node (lf 64324987412517) (lf 3309875) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 524323) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 42334217805837) (lf 1843297) (lf 12080119860) (lf 42334217805837)) (node (lf 1279072873654419468) (lf 1693418338862825528) (lf 101166076067876) (lf 1279072873654419468)) (node (lf 12416524441) (lf 3359055) (lf 12416524441) (lf 12416524441)) (node (lf 1745107) (lf 138546787123216) (lf 1745107) (lf 1745107))) (node (node (lf 26939175854089) (lf 16443613413) (lf 1032250) (lf 26939175854089)) (node (lf 1384615) (lf 1139548161054703836) (lf 17181868148) (lf 1384615)) (node (lf 97926681115943859833552900) (lf 3342703) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 103367511432038938879508502) (lf 1134990677303050264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)))) (node (node (node (lf 1204359) (lf 1007699) (lf 12080021534) (lf 1204359)) (node (lf 117108257235091) (lf 15772246187) (lf 720654014831771656) (lf 117108257235091)) (node (lf 35737416572945) (lf 3375389) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302214667) (lf 1335312) (lf 5302214667) (lf 5302214667))) (node (node (lf 110512261243017) (lf 15101305045) (lf 109962706092076) (lf 110512261243017)) (node (lf 10330573028832560971784) (lf 139104664576181) (lf 97866467393556) (lf 10330573028832560971784)) (node (lf 134702322458773) (lf 3375425) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929432590) (lf 1597566) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 94567463469188) (lf 9445746397716005191888) (lf 113261777895476) (lf 94567463469188)) (node (lf 1288081172555022350) (lf 8523849851) (lf 129753781469226) (lf 1288081172555022350)) (node (lf 11585104749883086422042) (lf 3391829) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 102762974726248130400632900) (lf 16912449552) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 44533509398541) (lf 15369543845) (lf 14227767360) (lf 44533509398541)) (node (lf 1400875) (lf 2105596) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 3408249) (lf 117111747289221) (lf 117111747289221)) (node (lf 729173) (lf 10201579544) (lf 729173) (lf 729173)))) (node (node (node (lf 7158066364012550996100) (lf 104576584825608356753915930) (lf 14227767326) (lf 7158066364012550996100)) (node (lf 954862087250813074) (lf 139104127393965) (lf 792721504743063564) (lf 954862087250813074)) (node (lf 11289920812058490978322) (lf 3359007) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 59928551710733) (lf 138546787147792) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 10403029131) (lf 16980353237) (lf 11543756844) (lf 10403029131)) (node (lf 7969822186296669536392) (lf 1135041812513980628) (lf 11007164452) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 3522881) (lf 35737953542169) (lf 35737953542169)) (node (lf 44535523155985) (lf 11543085072) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 17043571204107) (lf 106994141370981130044981282) (lf 13422362682) (lf 17043571204107)) (node (lf 352291) (lf 16980599027) (lf 1153055656837546032) (lf 352291)) (node (lf 175926222979120) (lf 3318163) (lf 175926222979120) (lf 175926222979120)) (node (lf 8117540287063797563540) (lf 10200793112) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1543675923) (lf 16577781927) (lf 1032256) (lf 1543675923)) (node (lf 1417261) (lf 3293443) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 3539321) (lf 13893181639) (lf 13893181639)) (node (lf 729161) (lf 12080021532) (lf 729161) (lf 729161)))) (node (node (node (lf 13221568645) (lf 6510321749) (lf 11274764328) (lf 13221568645)) (node (lf 2080563219) (lf 16040911055) (lf 101164465455116) (lf 2080563219)) (node (lf 1482805) (lf 3490079) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 548922) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 1155085) (lf 1040479) (lf 918833285130879028) (lf 1155085)) (node (lf 1279038238836817932) (lf 2023667) (lf 16375873652) (lf 1279038238836817932)) (node (lf 4362543145) (lf 3408201) (lf 4362543145) (lf 4362543145)) (node (lf 123709085573325) (lf 475152) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 13892706439) (lf 7047258181) (lf 13825065018) (lf 13892706439)) (node (lf 1466531) (lf 1711436586065690716) (lf 134152767569976) (lf 1466531)) (node (lf 1614019) (lf 3490145) (lf 1614019) (lf 1614019)) (node (lf 679959) (lf 98966247473176) (lf 679959) (lf 679959))) (node (node (lf 1220629) (lf 128108608430249) (lf 13691240524) (lf 1220629)) (node (lf 59926403964941) (lf 3375377) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 3506557) (lf 57729259986953) (lf 57729259986953)) (node (lf 14564368585) (lf 13690830876) (lf 14564368585) (lf 14564368585))))) (node (node (node (node (lf 1204357) (lf 761931) (lf 1032220) (lf 1204357)) (node (lf 46731190509573) (lf 16846266603) (lf 14228111444) (lf 46731190509573)) (node (lf 1062946280693858444) (lf 3424537) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128106595131529) (lf 3506559) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 13221798021) (lf 6241820701) (lf 98967589650476) (lf 13221798021)) (node (lf 10330428896601853558792) (lf 8389566517) (lf 10738630676) (lf 10330428896601853558792)) (node (lf 64324987412501) (lf 3391803) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 548928) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 81000834017446539126980612) (lf 1585320401457348696) (lf 1135006070465888308) (lf 81000834017446539126980612)) (node (lf 10551960965571011592206) (lf 1693418338862694456) (lf 129753378816036) (lf 10551960965571011592206)) (node (lf 101716906541208) (lf 3408207) (lf 101716906541208) (lf 101716906541208)) (node (lf 1990867) (lf 13690830864) (lf 1990867) (lf 1990867))) (node (node (lf 44533509398543) (lf 15906676933) (lf 13422362688) (lf 44533509398543)) (node (lf 101716705222821) (lf 1720444884832141406) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747322053) (lf 3482023) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023623) (lf 10201071640) (lf 2023623) (lf 2023623)))) (node (node (node (lf 1204363) (lf 1007691) (lf 475166) (lf 1204363)) (node (lf 117108257235077) (lf 13429788191944442740780) (lf 792721504474628104) (lf 117108257235077)) (node (lf 1369121227708629008) (lf 3391773) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 99740291179273090748661770) (lf 548880) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 900803497552822404) (lf 15101305037) (lf 112161729380396) (lf 900803497552822404)) (node (lf 88520954912905) (lf 139104664461493) (lf 129752305074196) (lf 88520954912905)) (node (lf 1098979476296319140) (lf 3408193) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8781650092566125297862) (lf 10200743952) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 112161729912970) (lf 8302034753247350751392) (lf 138550545711156) (lf 112161729912970)) (node (lf 1319064) (lf 8389615675) (lf 17181261866) (lf 1319064)) (node (lf 175926222979120) (lf 3424597) (lf 175926222979120) (lf 175926222979120)) (node (lf 102762974726248130400632852) (lf 1032208) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 44533509398537) (lf 7449944167) (lf 1135023662652096576) (lf 44533509398537)) (node (lf 10994736873683535806474) (lf 17249042656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412634141899923931268) (lf 3424633) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 5973385241) (lf 245788) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 1409392645) (lf 1810635) (lf 16912449566) (lf 1409392645)) (node (lf 954862087250813060) (lf 1067481769849749676) (lf 10738565132) (lf 954862087250813060)) (node (lf 12148170899) (lf 3408159) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 1597470) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 11476770955) (lf 16980353229) (lf 98960341942324) (lf 11476770955)) (node (lf 2080612379) (lf 1135041812513849524) (lf 882802294725836848) (lf 2080612379)) (node (lf 4362543157) (lf 3547567) (lf 4362543157) (lf 4362543157)) (node (lf 44535523123217) (lf 98960341893136) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 43432789811215) (lf 1990885) (lf 1135017065582231610) (lf 43432789811215)) (node (lf 417827) (lf 16980599019) (lf 101167015591986) (lf 417827)) (node (lf 175926222979120) (lf 3375457) (lf 175926222979120) (lf 175926222979120)) (node (lf 9003002018649834406036) (lf 92369177608216) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10134659219) (lf 15503777959) (lf 138551887888456) (lf 10134659219)) (node (lf 26941055131661) (lf 3326211) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 3375485) (lf 15503843527) (lf 15503843527)) (node (lf 5973286937) (lf 475164) (lf 5973286937) (lf 5973286937)))) (node (node (node (lf 10000375941) (lf 8389402717) (lf 1134999473396072488) (lf 10000375941)) (node (lf 2080563207) (lf 9224480056519836713138) (lf 129751768203276) (lf 2080563207)) (node (lf 31339638579237) (lf 3309867) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 1597498) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 15944059559941) (lf 778271) (lf 927840484519837748) (lf 15944059559941)) (node (lf 10478164980977407000588) (lf 2023655) (lf 2097312) (lf 10478164980977407000588)) (node (lf 4362543129) (lf 3424585) (lf 4362543129) (lf 4362543129)) (node (lf 123709085573321) (lf 138546787074064) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 113259295359110) (lf 7315693637) (lf 14227767354) (lf 113259295359110)) (node (lf 99517413531813) (lf 141304224768245) (lf 17181376568) (lf 99517413531813)) (node (lf 1663171) (lf 3514795) (lf 1663171) (lf 1663171)) (node (lf 974919) (lf 810731504266543128) (lf 974919) (lf 974919))) (node (node (lf 46731190509587) (lf 128108474212521) (lf 116562057658446) (lf 46731190509587)) (node (lf 59926672416781) (lf 3408145) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 3359103) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14564368537) (lf 13825064988) (lf 14564368537) (lf 14564368537))))))
set_option maxRecDepth 524288 in
private def p10403 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8b4290449f81760b9e173849b83c603221abc0df025d0a1e116816e849309241ab80ca84c70394098424d85060352075c14101d5086e15d84ea830f080c1264171846e086a00ec18704c600740b840fd893e03f424d80fb093103f607e8286893f127c26380f9099912960de81ae850f040426041fd8172022201cc039003e0132062c22d03f6093205ec0bd04160312013c1f1048d008e011802702dd009629080250a4501ee291852100f600960128092804307f4143401f803e00840b7424f83da093a248c33b030112360218229018509ae01180d984d603621bdc09b09da13f2139c209048d09c6139827103d10dc625e84b9024a12d21b7c491091a01a42524369844214e20f9c0b90185073e166832b0a120b9a04bc4f5039d025604b8007012904ee040813b03e509fe15d82c681d70394075427d84fa09fc12d41cb89a6072c25542e5816e032212bc25709c905e618684fb015a031e17280c680bb05e402e81b086cb0dcc28f824686c30bec163411b82ea046a102c02d028a08121aac05701950b960f081aa8433086417242d780ae13aa12fc30704bd00be017800d801a024a10dc2d7043502a609d80a906a7078c163434d834600840b84349803e0132127c1cf05560d3208cc2bd0232093a185c21305cd0ad60fd830a84c3003c049425984c2139c12c82b484bf0c641a4825e86a30b4c1a1c2bb05cd087e15d821e82cf074c0b3853c8573144c12342b7857609a616682e681e709a407942578572095c15b4211842206aa12ac2f504a9045e08b8014865708ac28b426d804e09b406c42f984f205fa175c04705d60be218ac01b003a05ba185c22d035d097e11d8540847304d429a4089844e02220f9c23903e5056611f830a822b08e418a40ef84be0562065c23f0195035e06b811481ab035407741ab847606aa0e6c1c30399092611c824885cf08f417340c7847e031a066c23f01990ba611e82e8835b08ec0d642eb86d20baa0f2c37103c90bee1b8836e842b0dec10a418f8656063a17bc32b06c90bce1aa82fa84ab0d8412a421586a608520f2c35103c9063e1a1818e80030bdc00042eb85e6000214fc2bb04a30b4c05d84e8819308fc06441d383fa08cc0e940e3847a0baa06cc0d901c505c60ae8170849f071c14f424d848209420eac241049d06be120824c82df07140ea40f382ba05ba06dc0db01e5046e12181ae81bb037408d433984020ce201dc0db007513be10084ee8a83031c10881aa8a7f06440d3453d85c6069219cc241045e070412742058142081210bc217067114ee115851c8a7302dc06042478472091a29bc22f037a068a27ec23f013603220a7c4fd029d0b5e16b82d504b50cfe1b8833e8a5308f4169852887030b241b5837f870208f41bf82e689bf090426f451584420b4c05c851503b60764274435d83fe0d7229ac0810a5e055a293c23f0a4d14ce187832e8a0705cc0c140898112140a17ac00106aa0bd21aec2b106b90d1604d80a883af071411a81d6815b0e041a240a7815a076c053453184260824060452f815214b61838330839f070c0f680890556089c0e741d3838a074a143c1c5050d0d760e2823506b9140611f85008a1b07141ae44ff8136054427f850a8a0b0de419744e9847a13a21a6c34d058d0df611e850c866f0b341538336843f08e410f82cd0a090d7e031830d01850c4e189835f06f914ae15382da89d313a406440b3814207fc059452985761432293c0c90a4b13fc0aa450f89fa054a1a6c34d06d913ce15582c686cf0aec1b14337847207c410f84f2864f0dec19341d783fe075a19ac33706690d2e1b3834a815700ac055450585ce144c12344df846209421aec09103ad0c0606083010a090c56196833307020d7c18a835d09be03220b2c1c502c907ce11081f30a1e02a41ad830786e20c1a280c501019113f627e837e86af0d5c18a4523838a075a0e9c16703a514860e281d28a3f0d7c1ae451d8172030228dc0c1061e0c12185c0b701360c2c06444ed89da02a228cc31507020cb40a944df83b6091a26dc4db099612cc08f80b109bd140e0e185028a2f0b3c16d4515847a14521abc38106ad141611e85048a2b091c1ab83810a0b0c541bf85048a0f08ac283451386ae14461c0837e8a1f07cc123450d85ce0dfc1c0832d02a10de61bd83788a1708fc05d80c8869f0dc41a74363847a0b341b182e70a130de41bd83828a0f08f4166836306f20dec18b83830a0b03240f182e68a07073c1a7837106220302279c2db048e13cc1bc431d86be0c72187c37b061d14060a884ff862a13f61c0832c86c70b3416d430b81820c54180c38106190a3612084fc851305cc0c042878466059c0ea4277827e07e4055427584ee09d40f4405186be0c2a027c04f000a01420b2c22d03ad05660ac819702c9085e1b4836283430c041b482f8833706840cd821a83530a1c144821a834b06a410b81a480770a3401d80f289fb08b40fd824e89f70e0418a44f985760b2427bc15506de0dc4198434186ce0d020d8c241037a06440d84205840a02d227ac359069b0dec1a644f386f60d62278c175048206fc0d844ef84820704117824c89db0c541c0830289d708fc05d82d3019613a6173831d06be0e1a273c26105010a4e09b815085230a44149825a83d708e40f5821d048d00e601a80390435) (ReplayFast.packedGroup 6 0x5d412d829102d101b6036848480e30bf403840d983a20362036c06d0801045606f82ce81ab0104085835480db117c2368415079602e4110811502a60354061806d00c604b206ac30d061e13ec1ac80d4846b010405e41a784d6067415a405b80b60bcc1914023847613e2007c23504da008c0bd4007801e001c026418b852a14fa091c237034d009605c822b03160caa006c1fb0049000e001800c800b0014130411f8246047a12bc44704ad093603e84da824702c40914249837a06441a6853e848f050c05a421784960bba097c283049a09bc19082f705310386070812e8413119c0dc83c2832f07c410440f383f603ca0afc15f002505be11a816e803309740cb8019042e0a3a0b6c23302d9072e0e584d4825b0884124405980620164175403f844e00fc04380be802704b41cf400b82ba002c009826b09560ac4049412d87520eb41a88387063a0e5c1858390824309ac09684aa823f048408f42118a360d120d7c3cf0832015c241417b846a1482093c22f035d0366186848c818f018c24540ab886a10cc21580ab01b2049a055c17b0156031c06741cd827e0aec18141798102040a017c285005d049e1ec80c787e6102405b842b076a0aec063835d085210c40e8828b09d6089c1af40c787e610ac2048427026e022408181cd018e10c208cc2ad0231040e15d81370605036620483f3085a02dc08140d5848e076c28540ab885a0fcc19c842f009e0ed402184968137015c0db81730136097c055402380460362056c13f015900be09380d48037006c01740ad816e07bc108408b845205e2039c057016e0104085807305fa0bfc056830f01150b3e01e810684d30e0c18b82d3093d03361a383170199004603e801082b3089c0418158835b05cc0db81ac82330b5408c4157813602dc274406f84de0952035c081026a01ac05e8311061e0c1c19780a700de055a035c06d00d6055c29680a680a30db41b98375061e014419a8081026a02f416780a6836b02dc061830d09f6144417281e304d1041614a810482f302dc02181b502f10b3e0348156844b089416742cb80fa0592030c49500c2123a092c2bb0595048609281210252130a092c4c5024a135a0eac22f03a90bc61698328843f07c410f42b983e20ae41a841f7857604fc1be40fb81f6133a095c13f0a51049e17a831e81e708b418a80f28247048c25484c9024e130a091c123095a049425841238256048c26c40ab83ee02aa124c0b70491060e0ed81e1030506ee0ff850c823f1364264811f09b9032616680b70192054c0f181ba85d307e409f82c685cf08ac18783790a76031c28b4219861a0ddc29d832b018f01f417840ad815a13ec063421181060dea09dc09b027507ae110824683d302ec0654039838a00e2054c1f90151074605d851109f60b4c17341bb86fe0cb2071c4fb0a220ba407182130935069605684fb00ae033606680cb03c208420d1c0a1028a098a0b7c1a5034e074410c416d82da05ba08dc1910376046a063c057018d05a60b481a282ef05dc0f44097812e07aa008c03d01790026004801101250116022846886330a8413f430386fa0e140a8427780fa1472104c2bb041a0b241048364841b0aec1c04103827e026c0fa823f05761304274836b060613f410682c904ee040c18c41a183e20cb419985110a3e06821c2c32f061e14c21b4c0b70a010d9e158816485e30a840b2426785e212fa132c26704ca14821b0c07d06d109ee13d842086ab054c29980c28517143c1a8427388ae0a2c22d41a184e60d0a045c2070185011e04581a1008d0ca605d832886a70894152851682fb05f40a8431385f60a8415e430b81760d5216dc10b02a50b3e15283668193146406442c1859e139416d41d5837a07520b5c16b0955082e153813702a20cc417d82bd09ce082c28042bd83b60d4a0bec17d0a01062e18980c282f3015c0c58179018505f619881db02f902260f682ab016e0222111c13d021a055209cc445027210820f2c375066a05420e3c2bb098e076c0f24175848605d40e382bd03d1073615d84cd02a2076c1b0833082ff07d41118163039a0b040bf42c3826e02ec16181db0a010b0e05d8137052614040be833082930aec05d82d306160d0c1c18385064e0bec1618121029109f609b85288403149406541bf840206fc0d741e589ee0b1a0bec2fb06a505960fd8164820705f40f240f181be0444075810301e209f2145c16308c1050609f81f905760a2a074c0e5028203a2276c11109d9129608884a489f3062c16244a581ca1292140c13f09fd09c6138828086170aec169838085170b1c1b584fb0a220c2c27e40f383f60594079826a81b70a2c06d44f58a220d0a0d5c057035513ce16782cd08c9094615d825089db037c075425181360942273c1510a020cbc10983790a551396282815289c3131c0ed84f8898313ec28884c0899b1404109837c897b12f425d44c785760554293832d04260dfa260c343042613f20a7c14f06a112f6271824b09c111be27d85110196084c1a14447888e0a9c1528440888f111c155846e894b050406f80e8859707b427942c58386088c10a418f858a0764165415b82b6063a143c0b70a0d03be11784a480330064077426b83f60a1a096c12d04d50ca60a48329064e0c741c1849e89731464065415f82ba057c29b44ab83f6)) (q (ReplayFast.packedGroup 6 0x4f4024841d08ba037c078811101d2015c0838455005211bc01e81b700e1009600b801b000601b4113801d001210e200ec0250515006e1e78017016e002c16c800300da089c06a801700361194001806d044e056405b801d08fa010c246812d061a0c44187810d09f60cfc1a7832f084a07a41728151094a019c0f0802d02fe11e200ec01b002e02dc0058465000601b40ac81430142080c11383ad07560a5402481af03d212e418b8109021a0c3c21281150185006e0048450802f106420780b905a60d441c18327029603b4187800300da089c00583b3002e123414581f308260424082401780160b6405580d505b6084c27a832c802b00b4252400b802a006c00b80b7057608f400581c3044e00741c98395077e0b4c134829f051613ac10a830f064e027404f80330a3a07cc0a5808701ee00ba00ec0150036002c1138017003a118c012c2bb0055007600a801b016e002c113801701aa02b4004800305160f941d183a10876009409e841f09da0444252801d005a00d411782ed04b2061c05781ca806b115c22d8273037212dc269821709a100ae13484eb061e018c0f94025816e131c0e384e102aa027404f82a305520cb4197851101c611bc187834304de015401f82d104a900860f680b705760c0c280817d06fa0544043807f013e0a8c15482d1065a0cc4071846f05f6015403782c88037105c00a8003044a01b200cc083039900561e784890832002c23282a5044e0d4c160802506ee018c0ba4013811201b2005c00300d9002609b800300120aec127806c8013000c03681ed055607f423240038042000c004800b06ba0ee2005c013001602dc004802100060d7400a843904d20c3c246844a802b004c00582bb00120084001835d0872014416b829f09d604cc226809900a605a40a940138042000c1ae800908a1002e004802100060d742064009801202d4004827d081d00260048419016e04dc232817d02420a8411481d308f90026004847d0452059c20c4009800602841168419016e04dc01082d903f607141208031001600241d5846508f2004c0de817d05260a84197852302d60c3c02e807d011a011c11a8015006a062a009c1f5016e04dc24181af036e05cc0f480cd04020694039831b061e0c9c19d834b035606b41078207031a052c061812f00d2140a005c1fb02ba004c0af817b05c603ba004c02100060d7400c83b88007002c09f8003011604ac207400380160084001836700fa002401080030562074c23c800b03f204fc11681fb0a4205841b3807d05b20f3c01580a7060a0c241878341046a02f414a803d02de039c0d982890905002e010800306ce01f415883d507da0f8c05b82d903a20a2c13482d30a520bc41868327026604f408980bd02960f5c1ab80f70155000e00183dd081a114409f808a8007000c032808102f200260fc813f083211f405b80e080070024005800308a2022c2064003800600661d980b5079d002e03283d301e60f7a001c003019e0ce2001c003001304dc09f83dc800707ec06781d500d6000c004840b01161122004c40d01361132001c1fb019e075401084df051a002c11681c504820064290852302d6003403d8199033a0014001801b0012028c03c817100be0afc13a806100ee03941b8406b87ba01961ea80b507d9014622885290871011e0c8811702e10066028806b010207e409f802105b2072415082e301520ba413f818f057a12f4182830903be08e41878341017a11e40348019030100c60ff808e802f0b3411582b707060de416e8065047e02dc15d84e903ba08540ca80c9070e0c740658063061e030400b80ff0062055c03a820b044a011a032c22b0369006607f801880c30dbc0308065018d03ce15d84cd0606054403e833106260592045c1f9016e050415082cb06f500860fd802105da022c24483cd082e02d4227809101e6040e050824681e709ac0b082b5036607ec014818501e611dc07781f5090205cc0d28490816b04dc081829306d201f419881db02ca0bec18c408b85da0ad40d98021045a07ec098811b079e0284045847902da07d4048814304d602d40b0802901e603bc241817303020cf41738464811713bc0df847d0116120a0b6c0210262046c115845102cf04842324131845608b420c82bb026210340dd82a106c504c616682bb026e0df2010c13107d60fb41f1802106a104c609f8131091214a42314131826204ac1408418826313cc0fb846482430a4c161832f05420c3c13b8164812709b409040218a220862008c4ef0382004200fc01f034e001c0494011804200440b3411b845602dc14382cd0542059403e8300822f090c15f817681c308a41084077845a0594006807b00ee04c2047c08f02d9012e1be815103c60764297404984620a540de805d023614fc11d804b0092045c070425d852a039a12dc16305f1038615780e0846f040424b4153881a10e416981d106520cb4089815304c608da0acc3ed02b21062124c0b701a9041601e8104847708bc12440d581aa02aa11bc10d083508d611a80aa82eb13ec0f44147829603dc06140e7837a14fa072c0e7028d01b620a806d08da121c1e5845f057602dc14581d105a60a7c27582d70a52043418683290132014c23f81330846123408980e5026211ec0b4c1e7036104b605b83548237064408d829b053a) (ReplayFast.packedGroup 5 0x25400280f50692003c25180f50126132c08080f909c6036c267400d805a001c040801b014a00440078081014a003404a80a50031003604080a501ea024c01a8013001a029406784bb046e12d2006c1fb038a08c412082e105c60994255800d00f2066c01e401382ca0b8c009401b803a0bb4004c0070022000c22180a501ea000c1db801b008212cc2518083009e11041178008803b004400380a505da0204259801b81ea00140018349094601041e1400f81ea000c1e080d30082129c00784968033033c2534013895212bc0808492801f00141a44007800e006a004c1fb003d001e01080110032001c00180390785001e003800300261112003c003088a00bc00e8003078607ec12080f50082001c26f828d092e06740128008800f010407a809303f6090401880070012003c16a81a701ba0932018c4a30932092c01882e302ca12840588129093900c607a80fd0076048a017c0f5005e013c02282ed094500be00182ed04ae0124101812701ea024c018802f09960104251819f009a138c01b80fa805f000c1e2802f0775012600183db07d20aec15381cf07c1011e233816308d101160018044801f003c003800905aa0b7c06e811e807b06a414b403583f608c4120800700120b7c006402585be12aa008c0190022008412880248023006c00c803505b202ac010801d005608c405b80030022004c21b84410576074411382d7061a030c21f848d007a097421e4011800611140088039816e000c22980d908d100460018453053e074417882bb03b60c3408982d709d60524008846b00a6119c0d8827b03ce068a01ac0190006008417684730006046c12b403388a600be0e88218805b000c222402b80060f0a012c00308a500860018474803b000c1f3401b800611c200cc0030821005e03381828017051406880b28007000c068800304cd002602782330071000e00180190796089c00d801700160b6400480ab077a02dc169826905160c3c19381468013000c00c83cb044e070c00b801b057602dc11f80f500120ef41e382d304d20a7c27585290516008c10a809f006604f402d810e801303d400480170036000c00c83cb015a089c15d80b70016064c1c8838f07160e341d783bd040602840a18269053e13ac024830f013a0f2406080c3010e0162004c01900120ee200cc017003602dc00582d9000600ac012802d0492007422c806d07320e74021848d003200841aa830d06220f8c09e84fb08de0cfc1a7841d05ca019c00a81e102fe1152016c227045211ea015c0170036002c16c800300da089c124801d00320a540af802502320e641ce839b07c6008410180a10286))) (q (q (ReplayFast.packedGroup 4 0xfbc0e880190676043408583f100420054004800f07f609e4014829f002e086a010c00307ee004413e802c803b000c1fb82d303de004c010802c8033000c14583f6802b0054015400f894a00aa004c4ed00550006004800f001a007c1fc81930022047420880b70576089c1d383a5038608f422982d3053e0b5c0e8821b06a2027c04e830d00aa0e0c01f8327042a0bd4000832502b6094c14280d7029900260078007001a004411e801907f211a41138043003a0aec0f680090406104405b845305a60a7c16b81d104360d440f0846b06760c340298383017e0b1403e8189020613c401484670412011c0c040098012114c1288410803b0034003801f0033003c008801d003200b200ec011003a000c1fe800f047a07b41fb82d3017609a40e8829f0436008c162832d0676078402983ff03120b6c11184f100560fc41fd80df022203ac0dc825a802704fc00182d3029e0834012810d04f2004c0154011802211d2002c11d000900be1b081d6805b111400183f4805710ac00183f2804b000c012400980120f9a012c10b0761008609a80850095007e00283f8803b000c1f74019826e0794092401389da0fc2008c003080d003e0368400801b00ac1d8400980060f42003c4710006100a002c005001a0022002c00d000e004405280810966) (ReplayFast.packedGroup 3 0xbec163813906c2002a003c003000211141fc800704421044013809706b211b4187802e800f000c00f800180060fe4008800108221454229400180061044003800300020fe40088009006611ca004c35d07ce09442294003801a002400181370059000e004800f0022000c10f813f080a0f441ae8401043a0ae41fb4009801e00440108003032e068413c822302aa0fc40858008801f000c0088007001e004c202822d03f6071412082ed002a0fbc15b820b07120fd419a81bb01220b6c11182b307e2028410282710011005606780c48027000c1fb800304fa0fd41ae83d103f2004a007c003080200441fb801d07a2)) (q (ReplayFast.packedGroup 1 0xc000844507f2001c1f3800502761042003c003000211141fc80050022000c15d80070542000422283f9048a07c420881eb012e0d641ad846d061e) (ReplayFast.packedGroup 0 0x600041fc80050036000c0008445000a11cc19b8010800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10403 : (runProg 5 (evenMask 217) (s10403,get4 s10403 0) p10403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h87 h91 h94 h95 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10403 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z2273 107),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u1 Z18 1)⟩,⟨Z471,(R (R Z2675 u120 120) u124 124),(R (R Z5848 u56 56) u120 120),Z471⟩,⟨Z1114,Z3415,Z1114,Z1114⟩,⟨Z1859,Z3881,Z1859,Z1859⟩⟩,⟨⟨(R u65 Z68 65),(R u45 Z2333 45),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u65 Z68 65)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2946,(R (R Z7007 u30 30) u94 94),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1311,Z3525,Z1311,Z1311⟩,⟨Z1986,(R Z4545 u93 93),Z1986,Z1986⟩⟩,⟨⟨Z261,(R u109 (R u107 Z2409 107) 109),(R Z5611 u96 96),Z261⟩,⟨(R (R Z694 u16 16) u30 30),(R u60 Z3067 60),(R (R Z7414 u30 30) u94 94),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1441 91),Z3656,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2086,(R (R Z4863 u72 72) u96 96),Z2086,Z2086⟩⟩,⟨⟨Z354,(R u113 Z2550 113),(R Z5741 u93 93),Z354⟩,⟨Z927,Z3186,(R (R Z7783 u30 30) u94 94),Z927⟩,⟨Z1731,Z3773,Z1731,Z1731⟩,⟨(R u43 Z2223 43),(R (R Z5002 u93 93) u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u45 Z2300 45),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u65 Z22 65)⟩,⟨Z478,(R u113 Z2713 113),(R (R (R Z5871 u56 56) u120 120) u127 127),Z478⟩,⟨Z1201,Z3436,Z1201,Z1201⟩,⟨Z1890,Z3886,Z1890,Z1890⟩⟩,⟨⟨Z141,(R u45 Z2338 45),(R (R (R Z5460 u56 56) u93 93) u120 120),Z141⟩,⟨(R Z588 u16 16),(R u60 Z2960 60),(R (R Z7193 u30 30) u94 94),(R Z588 u16 16)⟩,⟨Z1322,Z3595,Z1322,Z1322⟩,⟨Z1995,(R (R Z4660 u56 56) u120 120),Z1995,Z1995⟩⟩,⟨⟨Z283,(R (R Z2459 u16 16) u64 64),(R Z5624 u127 127),Z283⟩,⟨(R (R Z747 u16 16) u31 31),(R (R u60 Z3077 60) u64 64),(R (R Z7459 u30 30) u94 94),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1489 u30 30) u31 31),Z3683,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨Z2155,(R (R (R Z4885 u56 56) u72 72) u120 120),Z2155,Z2155⟩⟩,⟨⟨Z365,(R u113 Z2556 113),(R (R (R Z5764 u56 56) u96 96) u120 120),Z365⟩,⟨Z1036,(R (R Z3235 u31 31) u64 64),Z1036,Z1036⟩,⟨Z1769,Z3854,Z1769,Z1769⟩,⟨(R u107 Z2241 107),(R Z5019 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z2310 45),(R (R (R (R Z5273 u56 56) u79 79) u96 96) u120 120),(R u65 Z31 65)⟩,⟨Z501,Z2768,(R Z6885 u16 16),Z501⟩,⟨(R u87 Z1228 87),Z3454,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 Z1918 109),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨(R u1 Z195 1),(R u109 Z2358 109),(R (R Z5495 u56 56) u120 120),(R u1 Z195 1)⟩,⟨Z603,Z2991,(R (R Z7263 u30 30) u94 94),Z603⟩,⟨(R u91 Z1410 91),Z3616,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2044,(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),Z2044,Z2044⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z2484,(R (R (R Z5649 u56 56) u120 120) u127 127),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96),(R u45 Z3119 45),Z7667,(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z3719,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2201,(R (R (R Z4917 u56 56) u78 78) u120 120),Z2201,Z2201⟩⟩,⟨⟨(R Z375 u16 16),(R u113 Z2603 113),(R (R (R Z5779 u56 56) u96 96) u120 120),(R Z375 u16 16)⟩,⟨(R u87 Z1072 87),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1781,Z3861,Z1781,Z1781⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z2325 109),(R (R (R (R Z5309 u56 56) u79 79) u120 120) u127 127),(R u1 Z42 1)⟩,⟨Z512,(R (R Z2809 u23 23) u56 56),(R (R Z6937 u30 30) u94 94),Z512⟩,⟨(R u91 Z1284 91),Z3463,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z1970,(R (R (R Z4537 u56 56) u93 93) u120 120),Z1970,Z1970⟩⟩,⟨⟨(R u65 Z227 65),(R u45 (R u43 Z2383 43) 45),(R (R (R Z5604 u56 56) u93 93) u120 120),(R u65 Z227 65)⟩,⟨(R u45 Z628 45),(R Z2998 u124 124),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u45 Z628 45)⟩,⟨(R u60 Z1428 60),Z3635,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2062,(R (R (R Z4834 u56 56) u72 72) u120 120),Z2062,Z2062⟩⟩,⟨⟨Z318,(R u113 Z2512 113),(R (R (R Z5728 u56 56) u93 93) u120 120),Z318⟩,⟨(R u113 (R u65 Z866 65) 113),Z3158,(R (R Z7703 u30 30) u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3759,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u43 Z2213 43),(R (R Z4962 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z437 65),Z2628,(R (R (R Z5813 u56 56) u120 120) u127 127),(R u65 Z437 65)⟩,⟨Z1101,Z3375,Z1101,Z1101⟩,⟨(R u107 Z1828 107),Z3874,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z2275 107),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u65 Z19 65)⟩,⟨Z472,(R u49 Z2694 49),(R (R (R Z5849 u56 56) u120 120) u127 127),Z472⟩,⟨(R Z1143 u94 94),Z3432,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1862,Z3882,Z1862,Z1862⟩⟩,⟨⟨(R u65 Z69 65),(R u45 Z2334 45),(R (R Z5404 u56 56) u120 120),(R u65 Z69 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u60 Z2949 60),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1315,Z3550,Z1315,Z1315⟩,⟨Z1990,(R Z4547 u93 93),Z1990,Z1990⟩⟩,⟨⟨Z262,(R u109 (R u107 Z2419 107) 109),(R Z5612 u96 96),Z262⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u60 Z3073 60) u64 64),(R (R Z7435 u30 30) u94 94),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1442 91),Z3670,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z4864 u56 56) u72 72) u96 96) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z356,(R u113 Z2551 113),(R (R (R Z5748 u56 56) u93 93) u120 120),Z356⟩,⟨Z934,Z3195,(R (R (R Z7793 u30 30) u64 64) u94 94),Z934⟩,⟨Z1742,Z3813,Z1742,Z1742⟩,⟨(R u43 Z2224 43),(R (R (R Z5008 u56 56) u93 93) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u45 Z2301 45),(R Z5238 u79 79),(R u65 Z23 65)⟩,⟨Z483,(R u113 Z2714 113),(R Z6715 u16 16),Z483⟩,⟨Z1215,Z3437,Z1215,Z1215⟩,⟨(R u45 Z1892 45),(R (R (R Z4033 u56 56) u72 72) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z159,(R u45 Z2339 45),(R (R (R Z5469 u56 56) u96 96) u120 120),Z159⟩,⟨(R Z590 u16 16),(R u60 Z2962 60),(R Z7237 u64 64),(R Z590 u16 16)⟩,⟨Z1327,Z3613,Z1327,Z1327⟩,⟨Z2018,(R (R (R Z4718 u56 56) u120 120) u127 127),Z2018,Z2018⟩⟩,⟨⟨Z292,Z2481,(R (R Z5628 u56 56) u120 120),Z292⟩,⟨(R (R Z748 u16 16) u31 31),(R (R u60 Z3078 60) u64 64),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1490 u30 30) u31 31),Z3684,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨Z2175,(R (R (R Z4890 u56 56) u72 72) u120 120),Z2175,Z2175⟩⟩,⟨⟨Z366,(R u113 Z2557 113),(R (R (R Z5770 u56 56) u96 96) u120 120),Z366⟩,⟨Z1037,(R (R Z3236 u31 31) u64 64),Z1037,Z1037⟩,⟨Z1774,Z3858,Z1774,Z1774⟩,⟨(R u43 Z2243 43),(R (R Z5052 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z2311 45),(R (R (R Z5288 u56 56) u79 79) u120 120),(R u65 Z32 65)⟩,⟨(R Z506 u78 78),Z2777,(R (R Z6908 u30 30) u94 94),(R Z506 u78 78)⟩,⟨Z1254,Z3456,Z1254,Z1254⟩,⟨Z1943,(R Z4041 u72 72),Z1943,Z1943⟩⟩,⟨⟨(R u1 Z207 1),(R u109 Z2360 109),(R (R Z5504 u56 56) u120 120),(R u1 Z207 1)⟩,⟨Z614,Z2992,(R (R (R Z7264 u30 30) u64 64) u94 94),Z614⟩,⟨Z1413,Z3618,Z1413,Z1413⟩,⟨Z2049,(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),Z2049,Z2049⟩⟩,⟨⟨Z300,(R u49 Z2499 49),(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z300⟩,⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R u45 Z3121 45),(R Z7672 u64 64),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z3735,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2202,(R Z4924 u79 79),Z2202,Z2202⟩⟩,⟨⟨(R Z377 u16 16),(R u113 Z2604 113),(R (R (R Z5784 u56 56) u96 96) u120 120),(R Z377 u16 16)⟩,⟨(R Z1093 u93 93),Z3321,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z1789 43),Z3863,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2249 43),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z2328 109),(R (R Z5348 u56 56) u120 120),(R u65 Z63 65)⟩,⟨(R u43 Z519 43),(R u87 Z2829 87),(R (R Z6962 u30 30) u94 94),(R u43 Z519 43)⟩,⟨(R Z1305 u93 93),Z3464,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1975,(R (R (R Z4538 u56 56) u93 93) u120 120),Z1975,Z1975⟩⟩,⟨⟨(R u65 Z239 65),(R u45 (R u43 Z2393 43) 45),(R Z5606 u93 93),(R u65 Z239 65)⟩,⟨(R u45 Z634 45),(R u60 (R u43 Z3005 43) 60),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u45 Z634 45)⟩,⟨(R u60 Z1429 60),Z3652,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2076,(R (R (R Z4849 u72 72) u93 93) u96 96),Z2076,Z2076⟩⟩,⟨⟨(R Z323 u23 23),(R u113 Z2521 113),(R Z5730 u93 93),(R Z323 u23 23)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z3181 u30 30) u64 64),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3760,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u43 Z2214 43),(R Z4981 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z440 65),(R u60 Z2648 60),(R (R Z5824 u56 56) u120 120),(R u65 Z440 65)⟩,⟨Z1102,Z3388,Z1102,Z1102⟩,⟨Z1837,Z3875,Z1837,Z1837⟩,⟨(R u107 Z2269 107),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z2277 107),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u65 Z20 65)⟩,⟨Z475,(R u49 Z2700 49),(R (R Z5853 u56 56) u120 120),Z475⟩,⟨(R Z1145 u94 94),Z3433,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1876,Z3883,Z1876,Z1876⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z2335 45),(R (R (R Z5414 u56 56) u120 120) u127 127),(R u65 Z70 65)⟩,⟨Z565,(R u60 Z2958 60),(R Z7056 u16 16),Z565⟩,⟨Z1316,Z3560,Z1316,Z1316⟩,⟨Z1992,(R (R (R Z4573 u56 56) u96 96) u120 120),Z1992,Z1992⟩⟩,⟨⟨Z267,Z2435,(R (R (R Z5613 u56 56) u96 96) u120 120),Z267⟩,⟨(R (R Z697 u16 16) u30 30),(R (R u60 Z3074 60) u64 64),(R (R Z7444 u30 30) u94 94),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1447 91),Z3680,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z4866 u72 72) u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z359,(R u113 Z2553 113),(R (R (R (R Z5749 u56 56) u93 93) u120 120) u127 127),Z359⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z3209 u94 94),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1756,Z3825,Z1756,Z1756⟩,⟨(R u43 Z2225 43),(R Z5010 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 Z2307 45),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u65 Z25 65)⟩,⟨Z489,(R u113 Z2726 113),(R Z6732 u16 16),Z489⟩,⟨Z1218,Z3451,Z1218,Z1218⟩,⟨(R u45 Z1905 45),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩⟩,⟨⟨Z187,(R u109 Z2356 109),(R (R Z5477 u56 56) u120 120),Z187⟩,⟨(R Z591 u16 16),Z2979,(R (R Z7239 u30 30) u94 94),(R Z591 u16 16)⟩,⟨Z1353,Z3614,Z1353,Z1353⟩,⟨Z2021,(R (R (R Z4720 u56 56) u120 120) u127 127),Z2021,Z2021⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2482,(R (R Z5634 u56 56) u120 120),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z749 u16 16) u31 31),(R u45 Z3108 45),(R (R Z7601 u30 30) u94 94),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1492 u31 31),Z3708,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨Z2176,(R (R (R Z4899 u56 56) u72 72) u120 120),Z2176,Z2176⟩⟩,⟨⟨Z369,(R u113 Z2558 113),(R (R (R Z5775 u56 56) u96 96) u120 120),Z369⟩,⟨Z1042,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z1042,Z1042⟩,⟨Z1775,Z3859,Z1775,Z1775⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z5053 u56 56) u120 120) u127 127),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z2312 45),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u65 Z34 65)⟩,⟨(R Z508 u78 78),Z2780,(R Z6920 u16 16),(R Z508 u78 78)⟩,⟨(R Z1278 u27 27),Z3460,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z1953,(R Z4043 u72 72),Z1953,Z1953⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z2361 109),(R (R (R Z5505 u56 56) u120 120) u127 127),(R u65 Z225 65)⟩,⟨Z615,(R Z2993 u124 124),(R (R (R Z7298 u16 16) u30 30) u94 94),Z615⟩,⟨Z1425,Z3619,Z1425,Z1425⟩,⟨Z2053,(R (R (R Z4809 u56 56) u72 72) u120 120),Z2053,Z2053⟩⟩,⟨⟨Z302,(R u49 Z2505 49),(R (R (R Z5721 u56 56) u93 93) u120 120),Z302⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z3137 109),(R Z7687 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z3756,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2203,(R (R (R Z4933 u56 56) u79 79) u120 120),Z2203,Z2203⟩⟩,⟨⟨(R u1 Z408 1),(R u113 Z2616 113),(R (R (R (R Z5785 u56 56) u96 96) u120 120) u127 127),(R u1 Z408 1)⟩,⟨Z1095,Z3325,Z1095,Z1095⟩,⟨(R u107 Z1815 107),Z3864,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z2330 45),(R (R (R Z5369 u56 56) u93 93) u120 120),(R u65 Z65 65)⟩,⟨(R u43 Z525 43),(R u87 Z2832 87),(R (R Z6992 u30 30) u94 94),(R u43 Z525 43)⟩,⟨Z1307,Z3465,Z1307,Z1307⟩,⟨Z1982,(R (R (R Z4539 u56 56) u93 93) u120 120),Z1982,Z1982⟩⟩,⟨⟨Z247,(R u45 (R u43 Z2394 43) 45),(R Z5609 u96 96),Z247⟩,⟨(R (R Z692 u16 16) u30 30),(R u107 (R u91 Z3041 91) 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z692 u16 16) u30 30)⟩,⟨(R u60 Z1431 60),Z3653,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2077,(R (R (R (R Z4855 u56 56) u72 72) u93 93) u120 120),Z2077,Z2077⟩⟩,⟨⟨(R u87 Z345 87),(R u49 Z2525 49),(R (R (R Z5734 u56 56) u93 93) u120 120),(R u87 Z345 87)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z3182 u30 30) u64 64),(R (R Z7739 u30 30) u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3762,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u43 Z2218 43),(R (R Z4987 u56 56) u120 120),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z459,Z2664,(R (R (R Z5834 u56 56) u120 120) u127 127),Z459⟩,⟨Z1105,Z3392,Z1105,Z1105⟩,⟨Z1847,Z3878,Z1847,Z1847⟩,⟨(R u107 Z2270 107),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z2299 45),(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127),(R u65 Z21 65)⟩,⟨Z477,(R u113 Z2712 113),(R (R (R Z5859 u56 56) u120 120) u127 127),Z477⟩,⟨(R Z1147 u94 94),Z3434,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1879,Z3885,Z1879,Z1879⟩⟩,⟨⟨(R u65 Z71 65),(R u45 Z2336 45),(R (R Z5439 u56 56) u120 120),(R u65 Z71 65)⟩,⟨(R Z586 u16 16),(R u60 Z2959 60),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z586 u16 16)⟩,⟨Z1317,Z3591,Z1317,Z1317⟩,⟨Z1993,(R (R (R Z4575 u56 56) u96 96) u120 120),Z1993,Z1993⟩⟩,⟨⟨Z270,(R (R Z2458 u16 16) u64 64),(R Z5615 u96 96),Z270⟩,⟨(R Z746 u16 16),(R (R u60 Z3075 60) u64 64),(R (R Z7457 u30 30) u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1465 u96 96) u124 124),Z3682,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z4879 u56 56) u72 72) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z363,(R u113 Z2554 113),(R (R (R Z5757 u56 56) u96 96) u120 120),Z363⟩,⟨Z1026,(R (R Z3234 u31 31) u64 64),Z1026,Z1026⟩,⟨Z1768,Z3830,Z1768,Z1768⟩,⟨(R u107 Z2238 107),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z2309 45),(R (R (R (R Z5264 u56 56) u79 79) u93 93) u120 120),(R u65 Z28 65)⟩,⟨Z500,(R Z2760 u56 56),(R Z6767 u16 16),Z500⟩,⟨(R (R Z1224 u23 23) u56 56),Z3452,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1913,(R (R (R Z4035 u56 56) u72 72) u120 120),Z1913,Z1913⟩⟩,⟨⟨(R Z189 u72 72),(R u109 Z2357 109),(R (R Z5484 u56 56) u120 120),(R Z189 u72 72)⟩,⟨Z602,Z2990,(R (R Z7261 u30 30) u94 94),Z602⟩,⟨(R Z1355 u94 94),Z3615,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2043,(R (R (R Z4747 u56 56) u72 72) u120 120),Z2043,Z2043⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z2483,(R (R Z5648 u56 56) u120 120),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96),(R u45 Z3115 45),(R (R (R Z7604 u30 30) u64 64) u94 94),(R (R (R (R Z824 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z3710,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨Z2178,(R (R (R (R Z4900 u56 56) u72 72) u120 120) u127 127),Z2178,Z2178⟩⟩,⟨⟨Z372,(R u49 Z2576 49),(R Z5777 u96 96),Z372⟩,⟨(R Z1065 u23 23),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1780,Z3860,Z1780,Z1780⟩,⟨(R u43 Z2246 43),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z2315 109),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u1 Z40 1)⟩,⟨(R Z511 u78 78),(R Z2783 u120 120),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z511 u78 78)⟩,⟨(R u91 Z1283 91),Z3462,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z1962,(R (R (R Z4240 u56 56) u79 79) u120 120),Z1962,Z1962⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z2363 109),(R (R Z5598 u93 93) u96 96),(R u65 Z226 65)⟩,⟨(R u45 Z622 45),(R Z2995 u124 124),(R Z7336 u16 16),(R u45 Z622 45)⟩,⟨(R u60 Z1426 60),Z3620,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2056,(R (R Z4828 u72 72) u96 96),Z2056,Z2056⟩⟩,⟨⟨Z309,(R u113 Z2508 113),(R Z5723 u93 93),Z309⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z3139 109),(R (R Z7688 u30 30) u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z3758,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2204,(R (R Z4948 u56 56) u120 120),Z2204,Z2204⟩⟩,⟨⟨(R u65 Z434 65),(R u113 Z2617 113),(R (R Z5812 u56 56) u120 120),(R u65 Z434 65)⟩,⟨Z1098,Z3327,Z1098,Z1098⟩,⟨(R u107 Z1827 107),Z3873,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u43 Z2251 43),(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z2332 45),(R Z5371 u93 93),(R u65 Z66 65)⟩,⟨(R u43 Z530 43),Z2942,(R (R Z7005 u30 30) u94 94),(R u43 Z530 43)⟩,⟨Z1309,Z3524,Z1309,Z1309⟩,⟨Z1985,(R (R (R Z4540 u56 56) u93 93) u120 120),Z1985,Z1985⟩⟩,⟨⟨Z258,(R u45 (R u43 Z2395 43) 45),(R Z5610 u96 96),Z258⟩,⟨(R Z693 u16 16),(R u107 (R u91 Z3045 91) 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R Z693 u16 16)⟩,⟨(R u60 Z1432 60),Z3654,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2080,(R (R Z4857 u72 72) u93 93),Z2080,Z2080⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u49 Z2528 49),(R (R (R Z5739 u56 56) u93 93) u120 120),(R (R Z348 u72 72) u79 79)⟩,⟨Z920,Z3185,(R (R (R Z7740 u30 30) u64 64) u94 94),Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3763,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u43 Z2222 43),(R Z4990 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z466,Z2670,(R (R Z5839 u56 56) u120 120),Z466⟩,⟨Z1111,Z3393,Z1111,Z1111⟩,⟨Z1858,Z3880,Z1858,Z1858⟩,⟨(R u107 Z2272 107),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10403 ok10403)
