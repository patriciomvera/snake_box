import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s29320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536031588368) (lf 57349) (lf 57349)) (node (lf 855771350710796430) (lf 1008893184392282140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912455614601) (lf 90169483231246) (lf 114912455614601) (lf 114912455614601)) (lf 16040943787)) (node (node (lf 110510650499207) (lf 12482797626) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 7379517371482252951582) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1605700) (lf 113813078204559) (lf 113813078204559)) (lf 17114783987)) (node (node (lf 113810124955787) (lf 83572547584016) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152566636692) (lf 112163608428616) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023641) (lf 127557308317776) (lf 2023641) (lf 2023641)) (lf 3391763)) (node (node (lf 954862087250813060) (lf 864774695634042904) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911309471) (lf 7822338327135587500096) (lf 105015911309471) (lf 105015911309471)) (lf 1892581) (lf 3359055))) (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 819754091852234780) (lf 11611185285) (lf 11611185285)) (node (lf 5167996939) (lf 114358739402766) (lf 5167996939) (lf 5167996939)) (lf 8523735147)) (node (node (lf 2885787659) (lf 15033983072) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907596) (lf 9371864810638310735902) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412305) (lf 130857453863016) (lf 53331750412305) (lf 53331750412305)) (lf 2056379)) (node (node (lf 44531361882121) (lf 1008885487810871312) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 7527091336166825705524) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 729113) (lf 3490079)) (node (node (lf 12282224791) (lf 94568200896536) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 9371954912317672259668) (lf 581699) (lf 581699)) (lf 7047258149) (lf 3408225))) (node (node (node (lf 11074117765) (lf 123158389325852) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 918839882200645660) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939109294114897932) (lf 93469494558756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449747505)) (node (node (lf 15944059559941) (lf 1008913531129298998) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 9371900847131911159852) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 96768432144426) (lf 114912858284177) (lf 114912858284177)) (lf 1720444884563640382)) (node (node (lf 936828446616682632) (lf 116557896908816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104751532957843482) (lf 8265069185507607035956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056413) (lf 3162419)) (node (node (lf 2080612379) (lf 7084360455804573614104) (lf 2080612379) (lf 2080612379)) (node (lf 117111747289221) (lf 114358336749576) (lf 117111747289221) (lf 117111747289221)) (lf 9003074085041038983332) (lf 3457393))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 10994736873683535806474) (lf 102265185058846) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707800064226900869260) (lf 97867943788586) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852679253)) (node (node (lf 918813498284261508) (lf 1144021520621748288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187605) (lf 116560447045686) (lf 3557187605) (lf 3557187605)) (node (lf 134704738771093) (lf 130853695766576) (lf 134704738771093) (lf 134704738771093)) (lf 3293443)) (node (node (lf 46731190542357) (lf 7600896307069098344464) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244535) (lf 8265096208204882935862) (lf 35738356244535) (lf 35738356244535)) (lf 14832804045) (lf 3195205)) (node (node (lf 10478164980977407000588) (lf 7527136356769936703512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503777927) (lf 129751768203276) (lf 15503777927) (lf 15503777927)) (lf 860263) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 1144021517400522768) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 900814488306286620) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 107761669537806) (lf 128107668906181) (lf 128107668906181)) (lf 1941613)) (node (node (lf 84122371432581) (lf 13423108168) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068262641749675245580) (lf 7379535385880762466334) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936862535504150670) (lf 1949806) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577781943)) (node (node (lf 927820697673220230) (lf 7084234350616960499728) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691307031) (lf 139651399532616) (lf 3691307031) (lf 3691307031)) (node (lf 2023575) (lf 130857453863016) (lf 2023575) (lf 2023575)) (lf 3375385)) (node (node (lf 2080563219) (lf 954846689523630104) (lf 2080563219) (lf 2080563219)) (node (lf 864796144299327646) (lf 8265069192104676802624) (lf 864796144299327646) (lf 864796144299327646)) (lf 1876131) (lf 3539279))) (node (node (node (lf 2483101701) (lf 1335324) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 927840484519739420) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 8560226076996030562318) (lf 13758980235) (lf 13758980235)) (lf 140203773485263)) (node (node (lf 10403029131) (lf 17047249022) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 102266124582956) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 96768029491236) (lf 44535388905489) (lf 44535388905489)) (lf 16846315707)) (node (node (lf 10035389090457605750796) (lf 6715326490739862650896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 450613) (lf 7084387492795500675124) (lf 450613) (lf 450613)) (lf 15101272265) (lf 3309861)) (node (node (lf 1677910025) (lf 9371720692151699734552) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 90169080578056) (lf 1663171) (lf 1663171)) (lf 7852564517) (lf 3514795))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1144019866924613660) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871693) (lf 104464611000356) (lf 130305886871693) (lf 130305886871693)) (lf 7047094321)) (node (node (lf 42333143932933) (lf 918841538850160698) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816485367955) (lf 105565196386356) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556881) (lf 107763548586026) (lf 123709085556881) (lf 123709085556881)) (lf 17114783935)) (node (node (lf 936845489248239752) (lf 6862999522521609830416) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015911276699) (lf 7379535399074901999670) (lf 105015911276699) (lf 105015911276699)) (lf 2056347) (lf 3277113)) (node (node (lf 2080595987) (lf 7084369463003828371480) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 78074720927756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108203214782563847118569510) (lf 3375481))) (node (node (node (lf 1122313) (lf 878301994438541356) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 113260301500446) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028331806735) (lf 129753781469226) (lf 61028331806735) (lf 61028331806735)) (lf 16443662517)) (node (node (lf 918828891648401540) (lf 1008916280780783688) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557072917) (lf 109963645616186) (lf 3557072917) (lf 3557072917)) (node (lf 990910679573102740) (lf 8560226095687728234544) (lf 990910679573102740) (lf 990910679573102740)) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 7527136352371890192400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823350956087) (lf 7527136375461634375738) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401323098192) (lf 3375433)) (node (node (lf 1288063580369010710) (lf 9371810764144247308312) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 57729796874309) (lf 7674584201973245181964) (lf 57729796874309) (lf 57729796874309)) (lf 15638241481) (lf 107212047613968)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 12482723868) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 90169483231246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061)) (node (node (lf 110511187370117) (lf 13825761358) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 9371783745845017919518) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 127556100358206) (lf 1712209) (lf 1712209)) (lf 1693418338862825560)) (node (node (lf 1187857) (lf 711647907975233552) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 139651667968076) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 8707908152260916215888) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 3691175943) (lf 86871619387416) (lf 3691175943) (lf 3691175943)) (node (lf 1144019871287656606) (lf 7600977402648716738632) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1892515) (lf 3473749))) (node (node (node (lf 4630618117) (lf 107214597963804) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140578) (lf 918834384642424860) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8634004080183119200394) (lf 129752305074196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407344877774)) (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 12953460909) (lf 113261241024556) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 104464611000356) (lf 6510223433) (lf 6510223433)) (lf 2007277)) (node (node (lf 97316511015053) (lf 6862963493724590800912) (lf 97316511015053) (lf 97316511015053)) (node (lf 532533) (lf 8264979113515059462196) (lf 532533) (lf 532533)) (lf 761931) (lf 3260711)) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 114358336749576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241477) (lf 3260771))) (node (node (node (lf 2617319431) (lf 878300893987373086) (lf 2617319431) (lf 2617319431)) (node (lf 96768164659336) (lf 927853678659469340) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306960662733) (lf 130852890460196) (lf 130306960662733) (lf 130306960662733)) (lf 1657384043480219696)) (node (node (lf 95117487743115) (lf 1144021520219095098) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213631667) (lf 116560312827956) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322190992) (lf 130853293113386) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089153)) (node (node (lf 10134659219) (lf 8264952072126085890064) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 7527136373262611120182) (lf 102816351084699) (lf 102816351084699)) (lf 6510321741) (lf 3244351)) (node (node (lf 12550660251) (lf 8264961083723387158552) (lf 12550660251) (lf 12550660251)) (node (lf 6912811079) (lf 81373255860236) (lf 6912811079) (lf 6912811079)) (lf 15638257831) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 6715425577628246376478) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920481182758551566) (lf 127555160834096) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16443416757)) (node (node (lf 17043571204103) (lf 1008918479804039244) (lf 17043571204103) (lf 17043571204103)) (node (lf 99517816152213) (lf 123157785346106) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 8781695110963702595632) (lf 729159) (lf 729159)) (lf 3326217)) (node (node (lf 99516071190661) (lf 8265042144118633463824) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823216705567) (lf 9371810782835944980538) (lf 69823216705567) (lf 69823216705567)) (lf 193520556769360) (lf 3490121)) (node (node (lf 87421577519247) (lf 8265096191712208519192) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135754527527676485877828) (lf 104463000387596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491) (lf 878300893047848976)))) (node (node (node (node (lf 1204363) (lf 878301993096364056) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 13825064988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443753096) (lf 96766553096206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307497500845)) (node (node (lf 13490069641) (lf 14228676692) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577741) (lf 7822284265248361283614) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 127557308317776) (lf 53331750412361) (lf 53331750412361)) (lf 8255266875)) (node (node (lf 26939175854089) (lf 837748699420655632) (lf 26939175854089) (lf 26939175854089)) (node (lf 855784546461073558) (lf 123159530176596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794713) (lf 8781713156148537688168) (lf 794713) (lf 794713)) (lf 3359007)) (node (node (lf 12282175639) (lf 7084261376612771282968) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 8265096218100487585864) (lf 175926223028272) (lf 175926223028272)) (lf 1990851) (lf 3359067))) (node (node (node (lf 10000343173) (lf 112163272884252) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 1144014369366392860) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947140) (lf 96766955749396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976913)) (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995944592) (lf 8264952087519248678956) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 129753378816036) (lf 114912858317001) (lf 114912858317001)) (lf 2089087)) (node (node (lf 97316510998665) (lf 105562780467216) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 7822284277342989189172) (lf 1531963) (lf 1531963)) (lf 614427) (lf 3244331)) (node (node (lf 972861642219094152) (lf 116558433779736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 112713432342661) (lf 90169080578056) (lf 112713432342661) (lf 112713432342661)) (lf 15906676901) (lf 3285391))) (node (node (node (lf 11208302727) (lf 954870333990141982) (lf 11208302727) (lf 11208302727)) (node (lf 127555161342088) (lf 1008919572671741980) (lf 127555161342088) (lf 127555161342088)) (node (lf 130305886822541) (lf 104464745218086) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 954868685058244672) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 105565330604086) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 107763951239216) (lf 64327135043605) (lf 64327135043605)) (lf 3195139)) (node (node (lf 801725406134829203) (lf 9371765723749927010320) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1126004372998078618) (lf 9371810780636921724982) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6241755165) (lf 3440961)) (node (node (lf 1279038238836817932) (lf 7600896311467144855576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503794375) (lf 1146892) (lf 15503794375) (lf 15503794375)) (lf 16577781927) (lf 3359103))) (node (node (node (lf 9740205143287027277830) (lf 12214362166) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416811) (lf 7600869293167915466782) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967751) (lf 104465550524466) (lf 131405666967751) (lf 131405666967751)) (lf 1040503)) (node (node (lf 113809185431691) (lf 1144030866671910996) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517749035156) (lf 113262583201856) (lf 99517749035156) (lf 99517749035156)) (node (lf 581655) (lf 129755123646526) (lf 581655) (lf 581655)) (lf 3375377)) (node (node (lf 810731505810817156) (lf 711652306021744664) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115691405471) (lf 7600959383852160712768) (lf 106115691405471) (lf 106115691405471)) (lf 843877) (lf 3375437)) (node (node (lf 87421510402190) (lf 837756396002066460) (lf 87421510402190) (lf 87421510402190)) (node (lf 99135754527527676485861384) (lf 129751768203276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 878304191582781456))))) (node (node (node (node (node (lf 90119) (lf 1008895936393117712) (lf 90119) (lf 90119)) (node (lf 303139) (lf 11543085084) (lf 303139) (lf 303139)) (node (lf 119311039013061) (lf 96766553096206) (lf 119311039013061) (lf 119311039013061)) (lf 16846250155)) (node (node (lf 10268778631) (lf 13087752250) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 7822239229252087496734) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717199) (lf 1704016) (lf 131405532717199) (lf 131405532717199)) (lf 16577880247)) (node (node (lf 113810124955783) (lf 6641512492847125954576) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 113263120072776) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 129756331606096) (lf 1777815) (lf 1777815)) (lf 3178773)) (node (node (lf 1237015) (lf 900803493189877784) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 8265060184905422045248) (lf 140200551866551) (lf 140200551866551)) (lf 1925349) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 1008913529116033048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 864790088797028380) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 127552879132686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523735143)) (node (node (lf 2885804043) (lf 17046683683) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 9371873817837565493278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465169) (lf 134155988795496) (lf 5436465169) (lf 5436465169)) (lf 17114816755)) (node (node (lf 44533509398541) (lf 1143993478645252112) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 7600878312461798129716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101272277) (lf 3522847)) (node (node (lf 12282159239) (lf 6715389545532692463640) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 76974940848136) (lf 614467) (lf 614467)) (lf 7315693637) (lf 3440993))) (node (node (node (lf 13221601413) (lf 139648916504604) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 927847081589604380) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082829) (lf 96768029491236) (lf 114912724082829) (lf 114912724082829)) (lf 7315726417)) (node (node (lf 24740957921293) (lf 1144014369366392867) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 9371954890327439704108) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573265) (lf 8560081977201117233194) (lf 123709085573265) (lf 123709085573265)) (lf 14093884496544902529086)) (node (node (lf 7674638247921714299016) (lf 123154966773776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11585104749883086422042) (lf 9371900851529957670964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1810587) (lf 3277107)) (node (node (lf 1946378259) (lf 8264952076524132401176) (lf 1946378259) (lf 1946378259)) (node (lf 8412670172896167502018) (lf 127552476479496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3482023))) (node (node (node (lf 11208417415) (lf 11543085091) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 105563719991326) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132620) (lf 1392682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852564565)) (node (node (lf 7527046280383705464964) (lf 918844288233209928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852171315) (lf 123157516910646) (lf 7852171315) (lf 7852171315)) (node (lf 121510330671253) (lf 134152230699056) (lf 121510330671253) (lf 121510330671253)) (lf 3326211)) (node (node (lf 46732801155093) (lf 8264979093723850162192) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244511) (lf 9371900852629469298742) (lf 35738356244511) (lf 35738356244511)) (lf 1810645) (lf 3293509)) (node (node (lf 1279072873654419468) (lf 7600923333064909127704) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8486430125394151096454) (lf 130851279847436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 860261) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 107212584484888) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1008900880973791260) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 114358739402766) (lf 119310502109321) (lf 119310502109321)) (lf 7315497005)) (node (node (lf 9731907717) (lf 13423370312) (lf 9731907717) (lf 9731907717)) (node (lf 11068532859376786243596) (lf 7527109338470707314718) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071971074416656526) (lf 1998964) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1144050111280365750)) (node (node (lf 927828394321764490) (lf 7526956208386795044880) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841255) (lf 113263388508236) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254427353238) (lf 130857722298476) (lf 135254427353238) (lf 135254427353238)) (lf 3424537)) (node (node (lf 3691175955) (lf 1008889885857382424) (lf 3691175955) (lf 3691175955)) (node (lf 1144019871287689398) (lf 9371873836529263165504) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1925351) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1597468) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 1144013269854748700) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 90169885884436) (lf 15772278987) (lf 15772278987)) (lf 140203773452495)) (node (node (lf 11476770955) (lf 878301994975412276) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 7231916400593078714404) (lf 6510223437) (lf 6510223437)) (lf 16846250171)) (node (node (lf 10035389090457605750792) (lf 8264852992934283558928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532535) (lf 7379535397975390371892) (lf 532535) (lf 532535)) (lf 15101272217) (lf 3326245)) (node (node (lf 1677893641) (lf 98966247473176) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 93467615510536) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 10603749406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815461) (lf 918844280247222300) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301381) (lf 107763145932836) (lf 121510062301381) (lf 121510062301381)) (lf 1657385143260479568)) (node (node (lf 42334217805837) (lf 954870335869190202) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213615283) (lf 109963242962996) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085524113) (lf 114360618450986) (lf 123709085524113) (lf 123709085524113)) (lf 17114718399)) (node (node (lf 3422724115) (lf 7084360451406527102992) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610995) (lf 8264979114614571089974) (lf 138001528610995) (lf 138001528610995)) (lf 137453719077018) (lf 3359035)) (node (node (lf 3959676955) (lf 7527091320773662916632) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172895966150788) (lf 78074720927756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040927463) (lf 3408249))) (node (node (node (lf 40133315338247) (lf 1008913530458210348) (lf 40133315338247) (lf 40133315338247)) (node (lf 1053944578930204834) (lf 116558836432926) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028197556239) (lf 130853293113386) (lf 61028197556239) (lf 61028197556239)) (lf 134706483601589)) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 7852171301) (lf 112162668904506) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269854716052) (lf 8707800048277673082928) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3178761)) (node (node (lf 99516071190675) (lf 7600923328666862616592) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 7600923351756606799930) (lf 69823350956063) (lf 69823350956063)) (lf 1585320401323098192) (lf 3408201)) (node (node (lf 1288063580369010702) (lf 9371846792941266337816) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 44535120437257) (lf 91268860657676) (lf 44535120437257) (lf 44535120437257)) (lf 128108541542600) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 878300893584719896) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 12885426204) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 7674584203072756809742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307900154029)) (node (node (lf 13490004101) (lf 13826023502) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 7379562407478526738462) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 130854635290686) (lf 53331750412365) (lf 53331750412365)) (lf 2056315)) (node (node (lf 9346855575561) (lf 9663905808) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 116562057658446) (lf 135801968418983) (lf 135801968418983)) (node (lf 729173) (lf 8781695128555888640080) (lf 729173) (lf 729173)) (lf 3440925)) (node (node (lf 10268893331) (lf 6641539518842936737816) (lf 10268893331) (lf 10268893331)) (node (lf 1144019321196298398) (lf 8265060189303468556360) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1990891) (lf 3539285))) (node (node (node (lf 2483200005) (lf 107214866432028) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368157466630) (lf 927841584031383580) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 130851816718356) (lf 1679437) (lf 1679437)) (lf 139654017663182)) (node (node (lf 13624270987) (lf 1008913530995081268) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 116559775957036) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 107763145932836) (lf 53331750363153) (lf 53331750363153)) (lf 2007261)) (node (node (lf 114908697059469) (lf 98965710602256) (lf 114908697059469) (lf 114908697059469)) (node (lf 434201) (lf 7379562419573154644020) (lf 434201) (lf 434201)) (lf 1007709) (lf 3309863)) (node (node (lf 84122707067016) (lf 109961363914776) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681115941660810297348) (lf 127552476479496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241445) (lf 3309923))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 127555161342116) (lf 954875276826345500) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301325) (lf 134151425392676) (lf 121510062301325) (lf 121510062301325)) (lf 8255332403)) (node (node (lf 112709673787531) (lf 900825483422728227) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 123157382692916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322158224) (lf 134151828045866) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1843393)) (node (node (lf 10403094675) (lf 7084369458605781860368) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 7600923349557583544374) (lf 138001260109995) (lf 138001260109995)) (lf 6510321693) (lf 3350935)) (node (node (lf 12550627475) (lf 9371765728147973521432) (lf 12550627475) (lf 12550627475)) (node (lf 4899528711) (lf 7674512144379207122956) (lf 4899528711) (lf 4899528711)) (lf 16577847527) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 13087703092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 7084360459103108497438) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758518798) (lf 129754184122416) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 134705544077493)) (node (node (lf 43432789811215) (lf 1008919579315667022) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 139650460008506) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 8781713125362212110384) (lf 974937) (lf 974937)) (lf 3178765)) (node (node (lf 117108257235077) (lf 9371846788543219826704) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672799) (lf 9371873833230728282170) (lf 69823216672799) (lf 69823216672799)) (lf 15101305041) (lf 3244363)) (node (node (lf 105014032031895) (lf 9371900836136794882072) (lf 105014032031895) (lf 105014032031895)) (node (lf 99135754491495030974873608) (lf 107761535320076) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7181262891) (lf 819744752043212816)))) (node (node (node (node (lf 1335435) (lf 878304192119652376) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 14227767324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8560081961807954444302) (lf 1663051) (lf 1663051)) (lf 15906480301)) (node (node (lf 13490135177) (lf 15033172003) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 129756331606096) (lf 5436465225) (lf 5436465225)) (lf 2089211)) (node (node (lf 44531361898505) (lf 900799095143366672) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161190) (lf 139652204838996) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6510288921) (lf 3408159)) (node (node (lf 10671546515) (lf 7822131139562495524888) (lf 10671546515) (lf 10671546515)) (node (lf 12953575601) (lf 9371900862525073948744) (lf 12953575601) (lf 12953575601)) (lf 1990819) (lf 3391835))) (node (node (node (lf 11074084997) (lf 116559171977244) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 900822184887795740) (lf 15503515783) (lf 15503515783)) (node (lf 100344237589254090412032012) (lf 104463537258516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449976881)) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 130852890460196) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884832141422)) (node (node (lf 114908697043081) (lf 109960827043856) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 8265006135112823734324) (lf 34638576115755) (lf 34638576115755)) (lf 1007643) (lf 3309867)) (node (node (lf 118757524684936) (lf 123155503644696) (lf 118757524684936) (lf 118757524684936)) (node (lf 125908377215173) (lf 93467615510536) (lf 125908377215173) (lf 125908377215173)) (lf 16443547845) (lf 3375473))) (node (node (node (lf 13355786375) (lf 1008895937332641822) (lf 13355786375) (lf 13355786375)) (node (lf 127555161325704) (lf 94568603549726) (lf 127555161325704) (lf 127555161325704)) (node (lf 130306960629901) (lf 114360350015526) (lf 130306960629901) (lf 130306960629901)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 954870336271843392) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273685835922) (lf 109963377180726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262711230532) (lf 114361021104176) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3227907)) (node (node (lf 1220629) (lf 7084387473004291375120) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 7600959378354602573878) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305045) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 8264979098121896673304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 107761535320076) (lf 13490512007) (lf 13490512007)) (lf 15503777959) (lf 3383707))) (node (node (node (lf 9740205143287027277828) (lf 13087719478) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 24741897609229) (lf 9371756724247253647390) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 114361155321906) (lf 114912858267791) (lf 114912858267791)) (lf 974951)) (node (node (lf 87420906365063) (lf 1144037463741677664) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152566751396) (lf 116561118134336) (lf 134152566751396) (lf 134152566751396)) (node (lf 974871) (lf 134153170223166) (lf 974871) (lf 974871)) (lf 3408145)) (node (node (lf 954846693886673028) (lf 10200776728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117051) (lf 7822320312737077985344) (lf 140200686117051) (lf 140200686117051)) (lf 876645) (lf 3391821)) (node (node (lf 104464276209814) (lf 900806791724777500) (lf 104464276209814) (lf 104464276209814)) (node (lf 114912455614661) (lf 130851279847436) (lf 114912455614661) (lf 114912455614661)) (lf 15906726059) (lf 864780748316999696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 819749693805658140) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 1163278) (lf 128107132035269) (lf 128107132035269)) (lf 15772246187)) (node (node (lf 110511187370119) (lf 12886237248) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 9371765731446508404766) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532684431) (lf 1900648) (lf 131405532684431) (lf 131405532684431)) (lf 17114783975)) (node (node (lf 711647915559436422) (lf 6715299469142098378768) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691405351) (lf 116561655005256) (lf 3691405351) (lf 3691405351)) (node (lf 2023623) (lf 130855843250256) (lf 2023623) (lf 2023623)) (lf 3195157)) (node (node (lf 2080579607) (lf 918817891967795224) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866527) (lf 9371864829330008408128) (lf 140200551866527) (lf 140200551866527)) (lf 1990885) (lf 3457359))) (node (node (node (lf 1089541) (lf 107212987154460) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 900818886352863260) (lf 12148056197) (lf 12148056197)) (node (lf 13893214411) (lf 8781505941087655018510) (lf 13893214411) (lf 13893214411)) (lf 8523735119)) (node (node (lf 5033517067) (lf 17046986878) (lf 5033517067) (lf 5033517067)) (node (lf 1062946280693858444) (lf 98967589650476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 130857722298476) (lf 53331750395977) (lf 53331750395977)) (lf 17114816747)) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362526773) (lf 8264961099116549947444) (lf 4362526773) (lf 4362526773)) (lf 14564368585) (lf 3178789)) (node (node (lf 6715326495144419672198) (lf 6862963498122637312024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1614019) (lf 76974940848136) (lf 1614019) (lf 1614019)) (lf 7315693605) (lf 3473761))) (node (node (node (lf 11074183301) (lf 139651063988252) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 954868679756480540) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871749) (lf 97867541135396) (lf 130305886871749) (lf 130305886871749)) (lf 7315726385)) (node (node (lf 42333143965709) (lf 1144014369366499382) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 100067638165556) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085556937) (lf 97867943788586) (lf 123709085556937) (lf 123709085556937)) (lf 17114816751)) (node (node (lf 936845489248256140) (lf 139647641436176) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 94905178124557991190806554) (lf 9371954894725486215220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2056395) (lf 3178809)) (node (node (lf 1946378251) (lf 9371756720948718764056) (lf 1946378251) (lf 1946378251)) (node (lf 7822338331541218279556) (lf 129751499767816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274535) (lf 3506545))) (node (node (node (lf 13356032135) (lf 11543273516) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 109961766567966) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 104465013653546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852433461)) (node (node (lf 918828891648401546) (lf 927851487487967304) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 139650191573046) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 8707746005082144538672) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 46731190509573) (lf 9371783738148436525072) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956091) (lf 9371954895824997842998) (lf 69823350956091) (lf 69823350956091)) (lf 1810637) (lf 3342661)) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 134149814779916) (lf 1646665) (lf 1646665)) (lf 860233) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 734173610880778264) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 12080021532) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 127552879132686) (lf 128106595131529) (lf 128106595131529)) (lf 13429720636300764741676)) (node (node (lf 110510650499205) (lf 13691543628) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292621) (lf 7600896314765679738910) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416623758) (lf 107764890763326) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974965)) (node (node (lf 927828394321764486) (lf 8264825971336519286800) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642841239) (lf 116561923440716) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 134156257230956) (lf 1777753) (lf 1777753)) (lf 3522841)) (node (node (lf 2080563207) (lf 1143997876691763224) (lf 2080563207) (lf 2080563207)) (node (lf 9371810785588751548574) (lf 8265096213702441074752) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1990887) (lf 3391829))) (node (node (node (lf 1409392645) (lf 107214463729692) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 837769590141796380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 1212436) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758)) (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 109962706092076) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 8781442902787499622436) (lf 53331750395921) (lf 53331750395921)) (lf 2056437)) (node (node (lf 10035389090457605734408) (lf 9371657637358869921808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 450585) (lf 7527109350565335220276) (lf 450585) (lf 450585)) (lf 14564270233) (lf 3162407)) (node (node (lf 10330573011789929414664) (lf 100065759117336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 96766150443016) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3162467))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (node (lf 15637717129) (lf 927851479636181020) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 114360215797796) (lf 130306155323589) (lf 130306155323589)) (lf 1657385143260282928)) (node (node (lf 81000834017446539126980612) (lf 1008913531397734458) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133602810945683) (lf 112162266251316) (lf 133602810945683) (lf 133602810945683)) (node (lf 1008921229322191048) (lf 127554758180906) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1148555360443678910)) (node (node (lf 3422740499) (lf 7527082309176361648144) (lf 3422740499) (lf 3422740499)) (node (lf 105015911211163) (lf 9371783759039157452854) (lf 105015911211163) (lf 105015911211163)) (lf 1810525) (lf 3391803)) (node (node (lf 10671579283) (lf 7600878297068635340824) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 7674485122781442850828) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 12080021539) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053936882281627786) (lf 123155906297886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920481182758551622) (lf 1441840) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16443547861)) (node (node (lf 17043571204107) (lf 927853686511222860) (lf 17043571204107) (lf 17043571204107)) (node (lf 7852171285) (lf 113262180548666) (lf 7852171285) (lf 7852171285)) (node (lf 1098997070629994644) (lf 8781587024572645507120) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211529)) (node (node (lf 117108257235091) (lf 8265006115321614434320) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576148511) (lf 7822284280641524072506) (lf 34638576148511) (lf 34638576148511)) (lf 193520556802136) (lf 3424585)) (node (node (lf 1288063580368977934) (lf 8265060162915189489688) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57729259970569) (lf 93467883945996) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 819738698689306648) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 13422362652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262138234951729288) (lf 91268994875406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676941)) (node (node (lf 10268844169) (lf 14227767331) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125901) (lf 7527136360068471586846) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465229) (lf 114362363281476) (lf 5436465229) (lf 5436465229)) (lf 8523833403)) (node (node (lf 26939175854093) (lf 810727101253779472) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 123159127523406) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 8781713142954398154832) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 10671562903) (lf 6715326495137909162008) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 7822347338732888768584) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3359063))) (node (node (node (lf 4630814725) (lf 105564055535644) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 954863182198259740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 90169885884436) (lf 59928820162629) (lf 59928820162629)) (lf 139654017630414)) (node (node (lf 11476885643) (lf 1144021519816441908) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 114360215797796) (lf 5436416017) (lf 5436416017)) (lf 1941725)) (node (node (lf 114908697059465) (lf 100065222246416) (lf 114908697059465) (lf 114908697059465)) (node (lf 532505) (lf 7527136372163099492404) (lf 532505) (lf 532505)) (lf 761883) (lf 3162411)) (node (node (lf 972861642219094152) (lf 112160387203096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747322053) (lf 129751499767816) (lf 117111747322053) (lf 117111747322053)) (lf 16443613413) (lf 3457383))) (node (node (node (lf 9597689991) (lf 878301993499017246) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881714614408) (lf 1008918473160097820) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130306155323533) (lf 93469628776486) (lf 130306155323533) (lf 130306155323533)) (lf 16577896691)) (node (node (lf 112711552835723) (lf 918839888039215168) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273753084066) (lf 139650057355316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229187940496) (lf 8560090987698906873904) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17047486656)) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 7822284278442500816950) (lf 855786745484361882) (lf 855786745484361882)) (lf 6241820749) (lf 3375425)) (node (node (lf 12550627467) (lf 7379535382582227583000) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 93467883945996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 12214255651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 7379508364282998194206) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920480632667160590) (lf 130853695766576) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1103514964915290292)) (node (node (lf 9961593089371192508422) (lf 1008922877850550356) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573461) (lf 109964048269376) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 129754318340146) (lf 729111) (lf 729111)) (lf 3244301)) (node (node (lf 117110136316053) (lf 8265060158517142978576) (lf 117110136316053) (lf 117110136316053)) (node (lf 11732417495893935570974) (lf 9371954898024021098554) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15101272273) (lf 3293515)) (node (node (lf 105014032031887) (lf 9371954879332323426328) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527523827993837576) (lf 114358605185036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040960235) (lf 878301992559493136)))) (node (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 15033171996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 8781442890692871716878) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676)) (node (node (lf 7379382255801213173892) (lf 15033720928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 792728653582860428) (lf 9371810767442782191646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523123217) (lf 134154378182736) (lf 44535523123217) (lf 44535523123217)) (lf 2056435)) (node (node (lf 44533509398543) (lf 918813493921284112) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220161174) (lf 139653010145376) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 729161) (lf 3440927)) (node (node (lf 12282159251) (lf 8264852997332330070040) (lf 12282159251) (lf 12282159251)) (node (lf 12953567408) (lf 8265069198701746569292) (lf 12953567408) (lf 12953567408)) (lf 8929278100447367282850) (lf 3318163))) (node (node (node (lf 13221568645) (lf 116561319460892) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 918836583665713180) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827885064449117683724) (lf 134150351650836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449944145)) (node (node (lf 15944059559947) (lf 918841538581725238) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 7527109346167288709164) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858316945) (lf 134151425392676) (lf 114912858316945) (lf 114912858316945)) (lf 1720444884832141374)) (node (node (lf 114910844559501) (lf 112159850332176) (lf 114910844559501) (lf 114910844559501)) (node (lf 67623924949035) (lf 9371810779537410097204) (lf 67623924949035) (lf 67623924949035)) (lf 1558312547454107674) (lf 3391789)) (node (node (lf 118757524668552) (lf 139648178307096) (lf 118757524668552) (lf 118757524668552)) (node (lf 117111478853765) (lf 96766150443016) (lf 117111478853765) (lf 117111478853765)) (lf 16443547813) (lf 3408241))) (node (node (node (lf 10134610055) (lf 1008913529518686238) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 98966650126366) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 130853024677926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1126035163149394098)) (node (node (lf 112711552835717) (lf 1008911880586788928) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429617172) (lf 127555160834096) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3252619)) (node (node (lf 46731190509587) (lf 7379535378184181071888) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126002723126591642) (lf 9371846809433940754486) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305037) (lf 3522881)) (node (node (lf 1279072873654468628) (lf 9371783742546483036184) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503843527) (lf 114358605185036) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 6863008537417445982238) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 130853829984306) (lf 131405666967695) (lf 131405666967695)) (lf 974903)) (node (node (lf 113809185431687) (lf 684626310076760080) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152566751380) (lf 123158187999296) (lf 134152566751380) (lf 134152566751380)) (node (lf 1540295949652901910) (lf 114362363281476) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3457297)) (node (node (lf 954862087250813074) (lf 810731499300290584) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115691372703) (lf 8265042170506912530496) (lf 106115691372703) (lf 106115691372703)) (lf 876647) (lf 3457357)) (node (node (lf 104464276209806) (lf 918821190502694940) (lf 104464276209806) (lf 104464276209806)) (node (lf 128106595147973) (lf 134149814779916) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 878307490117713936))))) (node (node (node (node (node (lf 1106053) (lf 1144003925214478352) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 837764092583575580) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 104463134605326) (lf 114912455598217) (lf 114912455598217)) (lf 9224444023324234301610)) (node (node (lf 13490004103) (lf 13087801408) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 7084387480700872769566) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656582) (lf 1933420) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114783927)) (node (node (lf 7600770206283894702214) (lf 6862873421732043227152) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228309031) (lf 123158724870216) (lf 4228309031) (lf 4228309031)) (node (lf 1630359) (lf 129757942218856) (lf 1630359) (lf 1630359)) (lf 3227925)) (node (node (lf 1677910023) (lf 927825091356753944) (lf 1677910023) (lf 1677910023)) (node (lf 140200551833759) (lf 7822347334334842257472) (lf 140200551833759) (lf 140200551833759)) (lf 1876163) (lf 3490127))) (node (node (node (lf 872488965) (lf 107213926793244) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 918833285130780700) (lf 15369412773) (lf 15369412773)) (node (lf 15772262603) (lf 7674728318260832927758) (lf 15772262603) (lf 15772262603)) (lf 69826438291535)) (node (node (lf 9597722763) (lf 17046683715) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 93469494558756) (lf 5436448841) (lf 5436448841)) (lf 17114816699)) (node (node (lf 10035389073414974177288) (lf 6641539514444890226704) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691421721) (lf 9371765743541136310324) (lf 3691421721) (lf 3691421721)) (lf 14564368537) (lf 3227941)) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 78074452492296) (lf 1630403) (lf 1630403)) (lf 7852564549) (lf 3490145))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 1008911876090232860) (lf 15637815463) (lf 15637815463)) (node (lf 112713566560397) (lf 1343524) (lf 112713566560397) (lf 112713566560397)) (lf 7315529777)) (node (node (lf 42334217707533) (lf 900827140340645946) (lf 42334217707533) (lf 42334217707533)) (node (lf 133602945179827) (lf 102266661453876) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724066449) (lf 104465013653546) (lf 114912724066449) (lf 114912724066449)) (lf 17114783983)) (node (node (lf 936845489248256136) (lf 6715425569931664982032) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015911276715) (lf 7084387493895012302902) (lf 105015911276715) (lf 105015911276715)) (lf 1663131) (lf 3211577)) (node (node (lf 3959660571) (lf 6863008534118911098904) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 8560226073697495678984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 13087637548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 112160789856286) (lf 129205167022219) (lf 129205167022219)) (node (lf 8707854109071898083468) (lf 114360618450986) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662549)) (node (node (lf 918828891447050372) (lf 954873085252239432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 105565599039546) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716100) (lf 8781532981377116962864) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3514795)) (node (node (lf 46732801187861) (lf 7379562399781945344016) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 7379562422871689527354) (lf 35738356211743) (lf 35738356211743)) (lf 1843297) (lf 3211591)) (node (node (lf 1288046537603203086) (lf 8265006119719660945432) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (lf 15638257865) (lf 878285499884830736)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 130851414065166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093)) (node (node (lf 10268778629) (lf 13691805772) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577771) (lf 8264979101420431556638) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071970524325265550) (lf 114361960628286) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 958569)) (node (node (lf 927828394254614662) (lf 9371630615761105649680) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322675) (lf 123158993305676) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 8560226106682844512324) (lf 6510288981) (lf 6510288981)) (lf 3375389)) (node (node (lf 3691241495) (lf 6346391613663047041048) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287689374) (lf 9371900858127027437632) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1892547) (lf 3424597))) (node (node (node (lf 2483134469) (lf 100066497314844) (lf 2483134469) (lf 2483134469)) (node (lf 1324087979878400006) (lf 864791188308672540) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772246155) (lf 114359142055956) (lf 15772246155) (lf 15772246155)) (lf 139654017663206)) (node (node (lf 10403045515) (lf 878307492533633076) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 112161729380396) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 97867541135396) (lf 5436448785) (lf 5436448785)) (lf 2056429)) (node (node (lf 79724190736521) (lf 94567664025616) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362510361) (lf 7600896326860307644468) (lf 4362510361) (lf 4362510361)) (lf 1008925627771322520) (lf 3211559)) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042054213) (lf 1114120) (lf 55531042054213) (lf 55531042054213)) (lf 16443580645) (lf 3228003))) (node (node (node (lf 1006706695) (lf 810737553727979550) (lf 1006706695) (lf 1006706695)) (node (lf 15637815433) (lf 1008916274136809500) (lf 15637815433) (lf 15637815433)) (node (lf 114912724033677) (lf 129753378816036) (lf 114912724033677) (lf 114912724033677)) (lf 1657385142991847472)) (node (node (lf 81000834017453136196747268) (lf 1144016570873266234) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619585683) (lf 113261777895476) (lf 102816619585683) (lf 102816619585683)) (node (lf 941365585509941392) (lf 129753781469226) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089185)) (node (node (lf 10109040946669330530323) (lf 7600869285471334072336) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 138001528610987) (lf 7379562420672666271798) (lf 138001528610987) (lf 138001528610987)) (lf 6510321749) (lf 3506491)) (node (node (lf 10671579275) (lf 7822239225953552613400) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 81373255860236) (lf 5302198343) (lf 5302198343)) (lf 15638257863) (lf 3449251))) (node (node (node (lf 40133315338245) (lf 12080930868) (lf 40133315338245) (lf 40133315338245)) (node (lf 8633913990596238000266) (lf 139648580960286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322785372643846045710) (lf 107763951239216) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 16443547829)) (node (node (lf 43431850270731) (lf 954875284275494988) (lf 43431850270731) (lf 43431850270731)) (node (lf 64324987297813) (lf 116560715481146) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 8707908134668730171440) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293449)) (node (node (lf 117110136283283) (lf 7527172381168909221904) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (lf 193520556802128) (lf 3457353)) (node (node (lf 10551816850382935736334) (lf 9371864807339775852568) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874249) (lf 96766418878476) (lf 57729796874249) (lf 57729796874249)) (lf 7315742763) (lf 810737552788455440)))) (node (node (node (node (lf 1597575) (lf 819738699561877528) (lf 1597575) (lf 1597575)) (node (lf 10773348927599370608674) (lf 13690830876) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8560262142083443769480) (lf 93468018163726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676909)) (node (node (lf 110511187435657) (lf 14227767363) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 7600923336363444011038) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 129755526299716) (lf 44535523155985) (lf 44535523155985)) (lf 8255332411)) (node (node (lf 44531361898509) (lf 819734300642738192) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 139651802185806) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 9003083079038570184784) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 10268893319) (lf 6862900447727854010392) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 8265069196502723313736) (lf 4362592305) (lf 4362592305)) (lf 1925283) (lf 3424599))) (node (node (node (lf 9463472261) (lf 107215269134364) (lf 9463472261) (lf 9463472261)) (node (lf 12282290311) (lf 1008906378532012060) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 93468420816916) (lf 59928551661581) (lf 59928551661581)) (lf 7449976937)) (node (node (lf 13624500363) (lf 864791188308672547) (lf 13624500363) (lf 13624500363)) (node (lf 12953460881) (lf 139649520484396) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 127554355527716) (lf 6510223377) (lf 6510223377)) (lf 137455329968348)) (node (node (lf 114910844559503) (lf 102264245534736) (lf 114910844559503) (lf 114910844559503)) (node (lf 1405158271735988248) (lf 7600923348458071916596) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 1007691) (lf 3195179)) (node (node (lf 118757524684948) (lf 113259898847256) (lf 118757524684948) (lf 118757524684948)) (node (lf 125907840344261) (lf 130851011411976) (lf 125907840344261) (lf 125907840344261)) (lf 15906676933) (lf 3342701))) (node (node (node (lf 10134560903) (lf 918821190502735902) (lf 10134560903) (lf 10134560903)) (node (lf 127554490237064) (lf 954876376337989660) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306960629957) (lf 1359910) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 918841539252813888) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 102266795671606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 104465416306736) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 12013756563) (lf 8264961079325340647440) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 8265006136212335362102) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6241820701) (lf 3408193)) (node (node (lf 837756402512576650) (lf 7527109335172172431384) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 96766418878476) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 7527082316872943042590) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858300559) (lf 1458226) (lf 114912858300559) (lf 114912858300559)) (lf 2023543)) (node (node (lf 87420906365067) (lf 1144030864524427348) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 127556100358206) (lf 974919) (lf 974919)) (lf 3244303)) (node (node (lf 117110136283269) (lf 9371954874934276915216) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405495) (lf 7527172407557188288576) (lf 106115691405495) (lf 106115691405495)) (lf 123709823844560) (lf 3342667)) (node (node (lf 105014031999119) (lf 10603446300) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877768) (lf 127552744914956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603) (lf 837759150552727568)))) (node (node (node (node (lf 1335443) (lf 918841536568459288) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 17046683676) (lf 12148121765) (lf 12148121765)) (node (lf 7181279307) (lf 107761669537806) (lf 7181279307) (lf 7181279307)) (lf 1957999)) (node (node (lf 1006739467) (lf 15033172035) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 9371846796239801221150) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223439) (lf 129757942218856) (lf 6510223439) (lf 6510223439)) (lf 2056427)) (node (node (lf 26939175837705) (lf 927820693310242832) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 7084369478396991160372) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 5973286937) (lf 3473695)) (node (node (lf 10671546503) (lf 9371657641756916432920) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 9371900865823608832078) (lf 565315) (lf 565315)) (lf 7047258181) (lf 3375457))) (node (node (node (lf 10000375941) (lf 123156241842204) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1008908577555300380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 91270471270436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449944113)) (node (node (lf 42333143932939) (lf 954870335600754742) (lf 42333143932939) (lf 42333143932939)) (node (lf 92484965266054652776169490) (lf 8265042159511796252716) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 107763280150566) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884832075838)) (node (node (lf 792713258540826760) (lf 113259361976336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11585104751532957909018) (lf 9371846808334429126708) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810635) (lf 3457325)) (node (node (lf 1269787) (lf 6715425574329711493144) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 107761266884616) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3441009))) (node (node (node (lf 11208351879) (lf 1144003926154002462) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380184383522) (lf 100066161770526) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8117504253868195217548) (lf 96768432144426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 1008913531800387648) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187621) (lf 113261912113206) (lf 3557187621) (lf 3557187621)) (node (lf 12544308438262711230484) (lf 129754184122416) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3285391)) (node (node (lf 29139004497941) (lf 7527109330774125920272) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (lf 1843421) (lf 3547567)) (node (node (lf 1279072873654468620) (lf 7379562404179991855128) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893165191) (lf 127552744914956) (lf 13893165191) (lf 13893165191)) (lf 1908841) (lf 3441023))) (node (node (node (lf 9731907719) (lf 12483584058) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 7084369466302363254814) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 1556542) (lf 131405532717255) (lf 131405532717255)) (lf 8523800631)) (node (node (lf 113810124972175) (lf 5829855753602429288464) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098977826827436180) (lf 139650862661696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 127556503011396) (lf 1777863) (lf 1777863)) (lf 3522833)) (node (node (lf 954862087049461892) (lf 837753097467166744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117023) (lf 7600977398250670227520) (lf 140200686117023) (lf 140200686117023)) (lf 106994141370981130044981282) (lf 3490125)) (node (node (lf 104464276177038) (lf 954849988058529820) (lf 104464276177038) (lf 104464276177038)) (node (lf 110514274869385) (lf 8560226075896518934540) (lf 110514274869385) (lf 110514274869385)) (lf 16040943819) (lf 900827137522073616))))))
set_option maxRecDepth 524288 in
private def p29320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec0ed46ff8ebe1bfa74ac06102111e063ed87809c371a8470d4e93806e037a3a1c20f0e853a4629d853303b93a3e28981670cca155c26f4e8d818a125c09447c18f861f02745c2c31bb90eee1dd84e68e83158c33887409d13158c7244e87832a07e40dd81b701ee05ac7304e8582c20772741c3711a793a060bb816f004539fe0d08e7d83a2080273dc5e507ed1ec60e387b09cf3141c282831c9cef158c35b4e75818a076a739c4250a9539c62a384648637059c2ab86651bd50c6618c8509063539be3dc86909a7b34f40f44e6d833239ae29381b69cd317943274ddf9bbe0e6270ac5431c29399e1c18e069ccb025c6b04e639aba1f2a730c08900fa008a72fc1bb036e00e4721474d8fae1d3272ec03701c5396e1e787958fb61e5427e4e598d021a142ce4e018a76380272bc52709d51d763af875c9cab1f843c2c7c30f09394e28c8e518aa615b2727c67d0d2a0dbc35e8e4d9c1615b20dec2bd0379392e1c28d2e9c9305d427545698a2e12c42b44e479a42008a3dcc4f707ed1ec60af81dc8e931d242bf87b90f61391627c81ac9c870df470f805503fd387e1be8e171bae0734011435786ae34926fec3791a5d1e9e2a98dfc8e331d543ad87db0f521c643d38e1f03d139060b580229c7f37f40c28e3d8f5607a4391c75f0e4538ee6458e3985d6311a71bc55d099215da385c7cf0e150d5e1ab8e009c6b14d42b64ddf9bbe1f6270cce190e311a9623e86308d471a94351859c9c1f1a8c32e47218e42383c1cc4e338d4e0e143664e3181fe1222717c3b509cd38b625e842508bd38ae0ef80bb027d38a63d487a69c4f071c0ee4ddb838206146ed81e89c4b06146fb4e2387b6142a710c61f0c9d387e27a856c9c3b0b0c1aa4e1b85860d6270cc7db0f3d385e1be8e15834207ea709c56d0f3e1f6c38c87d91bd938460e780f703f1383e3d4875a9c1b056c17c4e0b8f3e38263ed87d89c0f0b0c18e4e058cfe0da435e4e0383a234bc1ac819b03420b5a700c67f06e61af26ffc381034234ba6fec51b0ad937ee1eb84169bf3357c26f4df786c6072c0f44df58f42349a3c6c3f90ed71e343eb876a8f1f1f3c3c74df38a1e37c626f8def9abe349a6f6cd4d03d137ae26f878f0f9e1c4c0ee4de9833206da6f3c7a90e4137961af81e89bc735440ee47118fae1c426f0c7a70f521f426efc7db0ea937760cc86870639376e0ee87190fb61c3a6ecc1951a5d375e0e781fa843300d410c4dd58ac20ed4274472d815636322edc0750e5a1f4c37545d98bb617642854dd38c0218ba6e8c5930b2e055c16c4dcb807e039a6d8c0ab01bd1cde2e88db081d302d42a540e581ca0024074457d8bf609aa2bdc2111ba115e602982030af608cc2bc857d042e372c051457b84061cb439787d30faa1c9439b82170af6028a6e8c15505ea363a051c0a304c1373e2ad84ea9b9b02c41364dcb8e6a1c923b1c79d0ec537266d387249b8f039c6e2c44908b6152a6e1c1551b8300fc0bc4dbf8bde1832067c3db0045028605080ce9b7b08442c58593047e004c16d4dbb8422004400c823f0b1a0b6a6dcc4d902d136de292850a9b6b011c272817e8d93011c3644db383aa074c0114db180be08fa6d7c15502f11b5e36b80049b5b074c1ac46d98db200126d5c6030a950f2e1d2845907951d0629284ea888b115c222854a8e1b1f4c3a046e98dd21c326d4c54508c51ede1d283ca80cb019428546e58dca1eda6d3c7d30e5936961d38061090a17541f1425f8bde097a2fbc5f70bf2152a6d1c5f50c5d36862ce8023047a167401186891b3f068c1904d9d8032098c16c4d9b841616f432b822d00160b5a6ccc72f0faa1cda3a1c5fb04d91b7e36f87429b2f0e9402485bf078d365636586d49b270e9402485bf07911cd63e987349b2317ec30e44678a060c82230c4670a7e11826c7c65705b11c9e3e387268f5f181405b826e8dbb1b743d7857e9b1b18041364d8b8ab6148c2bb4d898df2361e3ed87189b0b172c69c4d838b9617aa086c5b10bd5042e08580110219360632b82f30ce9171602885c5046535fe12c82510b6617aa6bec0b70a9535ee05885fb04e11dbe3e1876e9af314a426585769aef148c2854d75897635ce21284889ae302ac14680de881310241fe850a9adf18043184d6d868e0b6c2c982709ad7180c1364d6986ba359e35586a90b39359669d82010833073c0114413883213fc20946c9874a13942dd83ca8bff1b2436a45fd8bfe17f42a54d638a5a06e26b0c52d0375357e3d08d5d8fae1e326adc1cf017135662ab84dd1aaf076c6aac78f0f9e1c4a6a9c55303b615ac6a8c7110fae1e826a7c41d08751e1e105820d04ad1b9e37387869a9314a425f83d71a8a352420b842b0b9618ba6a6c4fb0d79352e1eb8425097212226a4c4bf1a8f0f5c2464d4587ae12fc2444d438d421ada1bdc37b14dd18d630082708c6718d42c586329a831a1c1c74d3f83961a540f58d3d8d7a0d5e39087a90fc506f60e3833e836706f428181b286ab0d5c2a483549a77066c0e682009a7316bc2f54d378c1e18542ce4d35855e12bc699c0c5025134b60e08d2c9a63184430b859c9a5f07440fd4d2d86ce3492695c63d0c72341a694c0950369349e287854f0ad934960c781e89a4712dc28d85709a4302a4056854a9a3f055416b4d1d8406086268dc03f01c1) (ReplayFast.packedGroup 6 0x3ed605380de9f671a9c3664fb18a0a105a7d7c06903753eb62e78d389f5706640dd4fa989823e9e1eb84869f4b14dc21f4fa38eea1d7c6ce4fa1838207727cfc509036d3e762dd83c89f37153c28784a5075a3c127ccc0fd00453e5e1e485b708c53e5607f81469f273d3435b4f918842107c3704f8f87061b327c6ce190ad53e2e04a81b29f1302540dd4f87837e08027c2c4730232193a7c1c2d10cb93e0627f850703713dfe07581191c42123a7bec425091d3dee2df87b69ef314240dd4f778f0a1e927bac19503753dce27c846e9ee3124c6b64f6f86da072c6924f6d8c4a11cc23884f91ed714e40f34f6988220eac26e4f678bea18727b2c05904a53d8e1c381fa9ec3151435b4f5f875610ea7aec7850fc21b023c6c3ad0aaa1e3426e4f5b81e615f27acc65f09bd3d5e02183c69eab0f846bb4f5388da395435d4ee5879e03cc772875f07ed39161fc83f709b239127a8c1a10d0e0e1c18e4f4f8a3e197c27783ab0d1e0fe27a6c54508c93d2e11c86890bb93d2605d84649e8f1a1c1c386cc9def072c77b4f3f8cf23cfa7a2c01302f13d0e3c2871e9c4701747114f419d86152a74dc65f1d353cfe31286ba9e7b117402183c89e7700fc06f4f399a6e109c22e4f378d060b1c32e4f3588da3cce29b86ba9e633484071409381260ef42084f2f9b0e3824700ce011d391aae0e882c31c1e0d641aa86ab1b993cb633c86ba9e570d4c2a54f29803205e277fc19d1dfd3c9e0588d8c9dcb1c743c18ee49e4b13643484f238c121932790c6951e3f19e435e4f1d87ae122278dc69b0da93c66214845e9e2f0f3c2374f15807a0f12737c5e51cdd1ece0d187b29d5b38bc1da8eac9e2706140e081e69e23357c26d4f0f8aa615b40e0879f1b0e079a786c4dd1aba1e842b64f0b875a137421c8f098eee1e42783c54f0cca37e2782c4dd1aba1e842b5476b8aaa0eb43b584dc8dcf11b432586e70f893c0e0cd80229e0313f41f384dc9dff0b140ac4efd8b760f1a77dc0bb01d6050277cc425090d3bde34a836d1a7937e66fc856a9deb066c0ac4ef38bfa18c2778c35f04013b662778d9706011b8637087729d7716c41e34eab8b961b3273cc63708d9367e11b8d9e9c8739e42084d9d9b3a1a4270fc5e507f11c0e36b87029be701242df822c9b3b13dc1f84d6d883a11b269fc2f104860c7a3edc2c306311f5e27384eb02ee0f1a3eac047078d1d1636b87448fa7189423647cf8b620f0a3e6c6d90dd91f1e1eb840e8f8700e401e84e88f6b016c28547b3833a008a3d6c5271db11ea62ab8eaa8f3b068470f479b8342390a3ccc1cb1d751e5e2a78df28efb1464727477b842235b22bec3711a7d08662d5821886f7083c2be40a3840a028a12fc01b1b39081e103825e85830de41bd422f840a08ba104c20905810afe10482be846708141194231840a08c2130c20704c10ec61cf83b087670e7c1d942178406085a10ec2030439086e101821a842b080c10a47718f521dc236dc7c70db51c1e3e387068db31f5436c47618faa1d82382c7d50e0917263e185c88eef1f0c3be473f8f861cfa37ec7c30df913f63e784fc8eeb1f3c3e647678fae1d9a0a7c7d7029d1d4e3eb877a8e7b1f5c39e453d8fb614f23a5c7db0e951b8e3a986e28ecb1d4c3b244238f3a108a377c79d0ddd15fe3e9857e8daf1f4c36b45c98f6a17222bfc7ad0afd1dce3d9857e8a7b1e6429e47678f3614f227ec79709f9108e3ba84228e031dcc21146e38eee108a1eac76707a9053e380814e800b1b8c00246db8db60012777c6791d071a540e58e82846b081411a4eed868e09ac2c9826900320b62717c5250ac238ba775c19503f50eee2b183ba9d7f14b475f4737841a1cda6e6c20f1b991cb6107872c9af7083c6bd4d818b7a36026c7c2111b1d366e1798d9a9daf175c6b74d6b841e35aa31ac20f0c6908b6105822c87870e941e143c9874a0f2211fc20d047d09a6107826888630ea421843c5874a0f1268dc0a91a350f1e1d283c687c70e9c1f14271841e09c2135c20f04d509be107826e84db083c13642d984220b6216dc21105b50b5e10882d685a7084416942d584220b5268fc2111a3d39fe2948ed69c1f0e0473f46818d02383a3d7c20f0f5d3ba60c981b49dcf0f642854ee583ce3b8e29c846e9dc310942314edf870e385276ec4c708210eee33683ba9db70f5c2854ed9836e06ec0b68e609daf157426285768eff1ea43bf476b8ed60fc276ac0f701f6008a769c1951c953b462128ecf8aba12ec22e4ecd85860be2765c1751cd93b260c281e89d8f155c0b08e269d8b12c43274ec38d3e1a742ce4ec1897a11723b6c5430a921ada3afc7cf0ed91c5e3d58e270ebe1c5a75fc195012e06d23ecc7db0fb21af275ec69506de19fc35e4e138aa61a540e383711c2613d42798d3c837b1a541b781bc97bb03145ee4ebb8a321a541b88e129c630f5c2608e309d13149c7444eb981b2008a75bc0c503bd3ad638887569d671d541cc4eb1879e0fda73ac5591ce937ae2ab8dea9d5f082c17d4ead8d621182755c1671bd53aa61d683f09d4f01140bd4ea58a861ada370c0050f3a1b82745c3831d153a8e2a981c11c7d3a263388e889caf0d540ea8d8d841e36326f2c5631cad19de33b84fb1bca0c72750cd2d154d3a7e0ad81dc9d3b0dcc6924e9b82b6137a74cc15b1d2f)) (q (ReplayFast.packedGroup 6 0x1e0473c51218ab613a288fc4e5079144763d38e0b1d79446e2b78e1903d538fe299853b1c7d44661e4845c8797010c2db83caa22f01a409650138422083c1ae45c58156404a102c2050b89445600680e6a22709141905111815609a239cc7070e71443e1618390a21b01d4885c6ef0e5144262c5861c96e3244448b89232022248254ecb7115392d1e1b88b46a20f1d7c75851058c4a2862881c36b06e62b62880c37113ed43fe089804f00e53bde33f8ef6a1fb0f9426650fb9b92014a53ec36b06d20d9453e423d847a0c7a543c37306de2a1a87ccae714c60dc457f50f380a243ca5b8c36d16e143de2c18270846b014411a50f5872a1b52329c1110215072608880e080a7014c879414d8ca605340e48d3ca1e7171c11950f1814e041a877c0b10c6943b60e0855303b543ae28c85709fdf143c7f74cbd85d232f2874c1af2065439e17d84e505f11a962fa85d70d4943960178d1ca1c7101c6cb50e18a5638da86fc3cf093211ba86ec49f08e1420e01b812f21052e462558b90a1b7125424d8b929723127c2588b909ab704046ad4f418aca3d0286cc4df1aaa39d286bc153015e008a86ac5170ae1434e02f90749c7b13c427c8e3d0ad5434656f8ebd15d9433e0d0837d03fd433628e85e51f45432e3f087e30f0a38a423684f10ad54326293808902e606d2863c51709621f6266fcbef19520a1c66f50c584d609c405582a4881b00f42d8840d078d430e2fd85b905261872860cca5217f31d43228ca0a17b0a4402080e6a1771f043d250b98ac615943db50b787ca17aa85ac00d0036037a859c00b01c142c665a827b17e942be18090a582aa0b6a5f6d0af214a2fb413e8be6a14b09fc85250af97f232e413d8ccea15b04c409e8488957b002400c817a940f001c009817a926324c450380c5157942ae67c8cc704fe2fc2479c2270cde0bea474c8e9096212ac47148e991d2126c4794df98a1e37e2854c6ff0f55429e062812c92bf429c06580c312bd429e48c80c71479255606580c312a942961438ca6a1470db452e50a19a423cea84fcd5103bd378e6f1856ca13b18041354ff9811e020c01147b19ff21ec284dc2df1891426600c817ea12f348483180dea12b42541968329135542564d6833315890c6e289831aa12700fc0bf41e38ab2032c0f041d983b214d40f150918a3215b2847c5510ad54236356854aa1170dfc76a50898aa212ac2b550878206040401150858086420e05380e0a10302ac070507f841a082c12a507d808a13ba83dc045009213a283cc58f0b2a18c283bc5cb0bd6160c3185075847e1a142eb86cca023063c33e851906e640447facff50ad941ce29b846ca0df139c83784eaa0e313ac273815520df011c0bc506d8bb208fa835c69b0a9541a62698dd509a1419e21680229bab14946ea50658b1617aa831c03f008613a276ad0511daa106682881ff03fa067c20c5061811601fc011429b80820a6a82fc0a70211417634a87d8a0b7151422e505983a207f282bc5030a0e10527f6cfed1a4903f61ef80fd0911415604c8410a0a7164c33a42e598ee30b41728c46a0a307340cd81fa9be3153c6f8504f9faa0ec277ac1cd1de941360cd8dfca097186c2325049839a152a823c47d09a1411620e8470a08718943604f0b8cb60b5a781c19f1e051f4e253841d079e1f4a73cc4a7083a39e47855041818a2f3a0dec1bd0e9a1f7475e503f8cfa19e451c503d8442008a617c4c3185d40ee2c9861c8e4f1c9c37a4d7b853a35ec1525035a06a40f481d8cc0a07b09d41408beca07709ec5f75035995240d4653503984ea0a0c667503784fa337a81ac27717cd40ce0a881a4a06317ac2c68674a05f0114816c5bd045940ae8158a5f06e22b5a815c36f06e629824f8c51913e140a602387b6a04f1b04705856a93e3144c29089f0a04b155426f50238b9e173428550218a9e137a80fc4a70f193c262aa843f1e12137a173c2e719151f663ec856a853716e414d822ca03b0eb426e501b86e62b8280cc6790cfa2d8a80bc6790cfa2d9280ac3591ad60d52173cc7705ce311a809c2950e85404629a85331a79403e15882a4980709942ce4ba797922e9c08f8c02a01b12dc2b7500b8a32354a7d0c5531f4140262a98e531aa23e826fac09b033235823ecc7d90f3d357e6af8e8e83031c446fa417d8302002c0be5007895a03146a950058ba208fa801c0090139400602080de9fff02c40114ffd810e008a380c6230c421b7636e87008d570df43554ffb82c2155c0e08de30f4d3fe66a887a69fef02ac1364ff59e5e1e7a7f9c3a90a953fc63d586ff02553fbe2a7856a9fdb38646934feb8a1208027f4c605016e09b2703c5030a020ddc7034fe783a2386a753c2c31c360bf417d81531d4d3f962dc8fe3808208b27f0c5e70bd216723b1c7730ec60ec21dbc5e9076e103a7efc2c31fbb1a9c1ac4f6b81e63dac2384fdb8a7210fa7ecc0f303cd3f5e10e8fd58eca1caa7e9c62b0c5216727e8c5b7078d3f3e0118fcd839e04040fc4fcb8bca147433c841d079e18942368fc30f053a760e08e9c9f9307040f44fc787c6142a77bc18f1ded1dfe3bf87e29f8b136c731ce630d213cd63c187df1e693f0e3af84fd07ee060c7d74fc18e1e361c3c08f739ee6079a7dfce8d0c7610fa7dec42908c93eee7d08fb99aa215b27dbce290ad9) (ReplayFast.packedGroup 6 0x197c3048d42a47f14742aa83ad09b61a3c1f84fc58a263f1291ec67903960dc434a8f1f0fba1f7c3a687750d220b8c19f523b8c4a3d743e952398bbe197c3484ea9894e3aa2915d22f13c936763058aaa8f97365c91583c68edf136c3c88d5d0ede1f2c6ce523786d626f291ac6a7234e0d6c919c6050861353e24b8d4ea4630b0c892522f875a3252916c2a7027d373e2918dce819f0e9c067522b8b6e0a7a914c333065a2c7a913c5e5166548962f28650a44712bc06392218c1610fa6c4cd890251325664a87cf193135160758d44a43f130c6c5521d96523bbc59e521b84720c7a90cc5ad0bd5477e10f82b323bd20ee20e883a8bb7081402885daa42f0aac55a510f86ba443c1ad52158cda13aa909c36715c5484633686170d6d462e6c38e092315472e8e586eaa41f097414e520d95fa482e1b18af0a41308fc1ee85d7091d481e2c785990d164612902c5890b2217aa901c5870b1e17aa900d0230bd51cde128873704b5451e2c783a70b2a0ea48a351ff8b121644106820b0bd6094a29bc537087547f61af8f20a3f7066419051f986420c6434182d89ef701247bd51f7883a20ec3ee51f58c1619428f9c0451f3147c60ad91ef843e0c02857d0af05f547b60538104a3d7055416c51e98d121a0c6984f658b12165c30e4ef79eca021c12d4b3196622d1477b8b24a3cf148c6e78efd2241479620387c3078d478e3d9850aa3c302dc138503b8b0a40ea8efc07f046e09428eec20b041e0a72220c25b1fc2475221ec43d0a6211025b2c32916c9476e7048f1e96eb2dd41b8836d16c92dd65ba83731695476633891a4a3af1404281831ea3ab096c12885d11a71474e1a3829ea3a30dc458d51cf843e403a75dc4051d7547360aa8358a397369c11751c988ee152a8e3d1c7138a0cb459351c786660ca44e951c58a02140c18e51b78a06140418f917d236d470e2618430976b03cc237430f986206ac5da405984a6016412d430d861e0c3428551c18b6a16dc2774b998a2614745cc508f8926423a7ccc5b90459038e05580e281f303e47cc51bf84c60d6a8decb1d06e22bc28ddc3df091d465633c9194a3730f5c6db51b7846e008a8dac547091146ce1c9839c9ecb3d9412d51b18a3215443328f10a35f08a415244678a02119a7b2cf65013946b61b88f20a357160411f50298b6e40a2891c3d722453c4625283ad1e2215aa8d4c48b091e0f5c26a51a78d4e35f41ad51a589d6149476c405980b208fa829c58320a5468e10582f8a343199426f519f9c7e1af2113c22706014676304919b8cbe1ada8ccc7c30369465e15589a0a31f463c3285195830a3a0a86dc5e51f852d361b38363169929f653e90db1521464e29484bf1bf5464632f8300a31f1eec3de8e090ea61af47d2c5331f49463634483dd1aed3ff629484bf07ae103c20b803d1ff9462e78f853b1d9146266c38e0903d614ec78f516b883a0f3c8b551878cfa19e45ac4cf5843e0942667ccf9199e0cec67a5185874e142a83fc5890b2217ac83f51838ac61a6c690518181a2035c0114ee98a4e05b4774517f859205660c981589f3f14047cf517d8422083418f5151833245440dd517b99b2338c26c8c3887b70f6c03350db86c6436a8bcc417082245de2d887b6a2eb14b404d81b4a2e71f743a6833e907715543b3482f907620f4011407b906220bc011407982ea3e2a000c079000201ea3c6c4a70bca1e328b8c1991f11215618082f90cae0b6a429c85310aa008a8b7c197010a06d28b6c09b03653c762608f1ca2d719e434a86251ea545a629484bf0aed44ae27f8576a23f130c2bb84ff0a0612242a381f8a03b155480e50db86c20d94542495f8aa63fd2498c95f12613ade2ac8eb6a03f144480f4f078a323c1a3c6c5110f191dae288876aa06f17ec8954a8786d22a1a7efc49f21b537e62a78df88337066c0fc4cbd85da32f2371c275206d024e292809288470e0c7ef43a38746108a1eac3a30dc50e861d083d4a1d316ec88f50bd80ae43a26adc42d1ab53f9e05590bc9ec702c4134438183423d8a10cc3811fcd080e1018218a2cf19642c9858d0c62196c3664f058a1e153c7824dfd832a37f2890c523224140be17b902e877714941dd51658d2a0d9478f468185961a028aac62520e61afa89ec16722a91d3e19f874f0e9a379c3ee913ca2c71c840f55067891a122c1ef9066a2c315a4258915f8f4a1f0432851278586089c112912688db12641e7846c9ccf1a1c733515d83a21a848adc5650a9545660e881f8a2af06540dd8e111cc145562a7850f1f75437e20e90dea2a7221c1b0887aa0ab0e941d3852520a94546280831e9d9f0e941d48ecea29f148c2ad84e6a2930ea42ca83a70b1e130c8a4514d874a0e9c29484cb20a9452e2639132a27f026c89f4d119a2233a431d8d12a29318bc24351478c5e123a8a2c0eb00d204fa8a1c625115145062a787d8a27f0e941d3852d082942c68588ccaa27b072c6f6c3711bd944ee27d81e8a2730d342a55137a18a0a7a89ac3a7225f1a1c89748ed8d42152a472c8ed0926129447248ed91da12644715133874a0e9c04b852d082144c62a7909f1fdd44be0cc850aa25b0684190512b851e1872894c21f0562096a893c319046e08e46d98d6706b1449610f82faa24703e421684889cf30f3c2ac851f075a058426e876b0f16))) (q (q (ReplayFast.packedGroup 6 0x2aee1958730846305340398a0522e23e2c2958230902f45441288155008a05fa398c3311f16499459246dfa2e23e2c118c52702b6402496d414d829a281403980950656070411882a70daa14ac8b881bb03064b54390423183ca08c496392cc846345c429586d4829b26242f280730d9e28141958f8b02b63a240e0851d07ca40240a68b610aae37ac0ee865f0e1e1c4c3888d870f1e1d5c80e8b5f04620a9c90983988463159436782311a8631b430d92168463025490681eb25d603ac97a8aba829b1b3c7c5815b1d1202540e081990d0e3a2c9068c7f029a0a9c1cc87570e2207742ab8b18829b34fc11c830b190a23cc2f5407386620cd44d588170cf226241f280730bca0cac1988335246e388464289ad06720b0c63b88f3029a17ac36f85c304721cc41188c569c4301cc19a923703ca0e3c63f4db980d20fda40bc073102b0cd44de47059ca61e7c6c38d2d1359085e2d2821680e71b3c71089890bca28140e0851d02220cac198833516ba205440b85531ca612c43cf87a10f46361c38887750ebe4b1471e81e903d60fdc1f884fb031a0624015869100e61bac37686d70e0a027c6dc90ec9c431b3c34d8a0513120cd44dd86870bca070428e85531ca612c43cf87a10f461eac3d28d870e221d7c3ae87c11c4238f40f583f701d601a47154e2186be0e5c71086cc96bb0cac19a89d094730cd44d64a0593124b945028b5d1f1e157c870852b22e215dc24884c3065628e45188fcb14653e3e50286d516bb1b3c50e4a05a5ca26242b3832b06621b549778a04945b1a1c7c74a058a3a4b9c3d5875d0f3e361c7c5815b012a4bc45ae8a21145a3a240e592eb146a07ac5028f9b01d60acc51892f581b604fa978c51d25ce1eac3ae879f1b0e3e2c0cc868722fa4bc40e5836325d607ac0758095141a20ac501816b0566477c979d181027d4bc650892ef941e3a2c50650e9808e43a2976c23700cd4bae1558398a5d334c48c082a0a5c712c49714e578d0e395a973c4b10ae14b9619a897a96cb13fc2444b4596ca2d1269fc2591a7e0942971c79f21a94b862b386d49d8b179476252df82b6389a7dbc4e91dfa13aa7b8c3cf21aa1e7c3c08f708eb73edc3ad52c18aca036c30d928496bb0d8c1b38a2c96b73cdc69b86b693132624960852b0d9e157c6bc8577098602548b892df038206ec0c18b5d0cf20dac0f487230fca1b04195862516b52d761958b5ca5bf4b042af8d7914294b763e4853323b54b361c88c7e857f05ac15f52c1a59a26249608df525114b6e58c92d98f522b4a96bc13f0292130408752d586d62b92966c98925824b5404b92cca5ab26249608df5250d4b4e296817300953ece0cc868707060c8c7d986a10ac6149c89a850b1b6617541f1847f0a954b4621b864a86470844106832288df04fc0a480eb092211ba967c52d012e3eaa966d2b720114b2e1b38ad6a59334b470cce191ca52d361b58b4ca5832c1c4c48a152502402295dd2811c4d26264c4855f1af24aea7c1c6711b9d26264c48335137538363338f8293130cd496192c1066a4aec36a89890f3e361c1958e0d259226b2706c35f258a25ec4078811058640248938e0ca5930b0c1c18e1b0d0e0d540df85471f6607a40f5818301d60c8c78e8ed6a58f0e5c63652c586ce26b2960c33525764b04961c33113554b064c4879f0f421eac6c387110eba26bc0e5836303d603ac04c897b1c57154c7158398a57f1b2c64743db846e0f6a4c4c5191ca6349c2b689890aa219c47178984a57b084410783549cef19c473b51d98ac64762715c2a71c554aee19a89b2a57301a495bc15b03654ad68708afca5671c447d052b181fa36ca94ac21f25294abe2959170a55b3ba401145b58b6e16d42734f0182b63e82384d18b1d921c243c5871d1e0206b2955c03f02f51e263c4872303cd395e1c184230586395c7d952a9843e0acc15252a78856121a952c78b09b535ce25e8d72a5470f4437052a1865a2b6294fc2b3027d3d7e20e8f5ea53b19f456c4b958962127c5ca529b8fbe1dd43485299898e0ed422f5297856a0e7275ac3991d6a077a8bfc0c5075a356215fc1d322fd053615f814d04113e5e7cb845ea52b025415981bb04b609440cb9004a527023c948c17103654a3e2648d8aa51b156406581dea5170aec19f4d899b1207aa3a7c1cb0e9d4a261958ae2a50f0cac5075285884a12f423152838eba0e62940c15b1f1549fe1558c6ca4fb098c1ae527b85520e6293cc5ab043949de06181dea4eb187c926527386ce283a938c05f020949be83180e080970ef43e1906320f6012a390c72103d149b6161842306aa083c6d94e358f3e38d469e526b81b61182934c3b50a4a033c0408410a4cf036c0a4526582b64022895c55d097644ac77c5263855e03cc8b152618a4e45c292fc3351355497625d8576a4b7132c6c552598a5615da92bc3bf229d49560538148a4a7179464251c38992470a7e0c0f3083a3f040ef5251855e24022aac4a70aa9493e2f28aca8f53144c33281c10f5126fe1958331066a26fa5a3c373168d1dbe1d6924e8aab15541d685e50edd493e289855509b514de3c587911c121ddc29b86bc9dcf1a2477340e38522038a798c2731e61493634383831f651dbe28e876ea49706640dc524980d206ca923c19922e949160678414a48719bc334859ca483) (ReplayFast.packedGroup 6 0x12442618fcb166d0f361e6856708de1c740ce807316f636745c08a411abf357c6934d9d80e606742b3871d08de0f345bd91b115f52dee59a8b3925023e6a1e6c5670e3a01cc1e68b7b166a328e1948b5096f714642a8856708de12942b58b7b00e60f343d187750f421c4464a81c10bca4a743844c95865228ba5bdc0730ace1c7456443cd80e606742b3846f25c2149c0cc85190d0e142c1e685e5192a29042a9856d0f4612c45bd4c958a3212942a8856b0f462dee3af85271f5e0fda5afc6251eba35b2237cb5f00e60674237809715e911be237807315ed11be039819d0e3a2dec2a88519192a328c0ad814d038215b43cf87a11b0e1e0438890ed0176032c55582b3029204fc26080eb03ce13e40c78b53083a11ba651cf8b033932565998329169d2dee6fa91711f162ccc293815b13123c1c5bd4c2f9eee15aa5b6c5011ef11c765af871d033a3a240398f8b02b62bec7cd8af68e3b01cc57e8073029a1c7428c8b6d12be2bfa5b6c073033a1e4c04b852d1f562b6238ec14d00e61e4c57e819d0a5a025c34d81c11d1201cc28c85530ada1e7c3d087a51b0e1c443e0871d031e34940f3835f01d63e2c9498e6502b6141c28490ed22f21b3405d84910c3e04fc15382b30c9a367457b471d833a025c2968fab0e392d7e0398afc8fa7064c0b581b48e3b01cc56c47098d220bb40ee419d8e3a01cc7c787d3033a13246c586cf0aca35e40a681c100e62bd457d855702c22d7c65191030e112d7e0a6807303821f4c0ce86cf0992362c2b28d7915ea2db457d81610aae1a8471b85030a021484161917d063a0c7c1af82391d921c2438d88e11aba2d7c5ad4b6d80e61f4c367818515fe3bbc57347098cf214840c2870896ab058426f48d9817607623e9c6d5029a01cc46c87d3140a0ccc7fd8b3a8fa701cc57e8073029a23643e987a70f421c441968b2316a92d7e0b08f588fa723643e9814d033a01cc3438a2d1556395c5af8b8d0aae38f25afc69b0382154c3d38ea30f421e941af87110f821b3430f85e50962192c327828503bd2c8e0b08fa091b323640398f8e91b3236403992a091b301cc0ce814d0fa6236457e4a2d8c36036c95448d98d0e19c434d85650f4e3a8c3d2835f0f821b3430f85e50962192c30486b68fa706740a680730fa62bd4263809900e628b446c87a715f928b60398afa940b0ccc59c48d982c2155c0c281c10f3e1e846c3871103ce3bec0ed47d3833a01cc57a84c71baa38bc82a86711646003400f8178833b01cc0ce855f1af223644f089df094e179436789e90fa6278c2618d8b24551f4e33c851d0bca129c20e83cf0c4a1f4c3738f530f061824349877523361a4246cc07315ee01cc0a6819d0abe35e436788d915ea14840c28a05094e1794516867916420ccc5b68b5f185e130c64a83ad065a2d52617c32d16a52db60be8b39166e05846174b5f894e157c6bc82c311e62be4261857719321404281921b0bd528b62538b8f075a39e464a84c317152816039855f1af21b3c57a8185140a0eb425385e5192a39e42618b6c91b3067436781850abe35e4039852311b22e147778b69066637ac59a48d991b2067429186cf0abe35e45af8a2d1bd719c48a78d430b6e1f5a516c0731b16130c5168333166d28b603981850a420ccc5168b3c96bf362c26186cf030a01cc5af8b6c99470cb45ac4b6d97163bbc5b54b5f80e6061436785e50a420f3c5af833324392d7e6c584911f0619c40bb914f07563aec1f88ca30ed21a343ca4a2d8cf22c8246cc19d0abe35e43c9c07315e91c7603989b0833b01cc4d8819d0da91ba669080e6833b14840c2814d038201cc0ce871d11b22e0c5c68161075a40746ac878b0f2602ec0658d870dd22aac0f381ad0566451246cc0731c551c7603988d9242601cc46c88df0ac60f94338871d065a3b645ab81771e711c7603988d9170615646f586710ac614840e0815b09de0eac9068ec90e3a1d7c2f284a703560fe246cc7a70f421c4419980731f422b243d387a30ebe19c42b1852102b606ac27783ab0bca12c41fc419d829a01cc7108b6d11b2237c46e833316760cb40ce8b5691b31a6c2908185029a070403985530f4e3a8c199879f0f421e941af8d870e2235743e081e701d6454404c832d11b248a459c8b35145a058481284dd0956187c5af90ec91b3236487680bb027e0acc5558e5701962d4246cc15b02c2236c46c8b55224e3b328a8c7a70f423574751835f066614845bb8b7b16660584812832d0cbe3a9c5a74b6d9c4201cc5b68b7d22a2484e1998b3aa2a3237c3a08177065a2d5c79cc68707063ce27c7c33315913ce66cf926c9c4301cc7108e2b17062e342ac8e3d82c237aa715c7a70f421c447d0816115f53886039833316da2e0c5be8b3b0ab21d040ad8deba41a376a5b6c07306661e9c3d0871115ea2b242a981c11d3e1d025b0c1611f352d7e34792d09647159426380991c5e0ed433384130bce3ce47f04b218fa60f3c27e8782957713ac27785251b2d06763438e671cae06741c182b31d4e449c6cf86b123020a92502cb8f1dde2db24c4c4b109562dda398d2050f0d1b7e2db87b6846309f4631414d942601ce4c4814d00e6281419586df04622aec2af90e10a5615dc24884c30e620cc45908fcb16451cc61958331164d1b7e502832b029a01cc36786df0e61)) (q (ReplayFast.packedGroup 6 0xad403c8ee98416083412840798a5a3ba403c917110e60ca443d4ee9812e3ba49419181032e399294ec29f0d6e350c34f8270a237070488d5283812e0ad40a484c1027e158c9698d61036645141ce81970332043c36890d7016623b41c95281812e06ca936d11f215342a40944b278cf219f45934de18a3217942b48de10d2149960dd81b700aa00e486b52378b32003c16c817f1f3e0c728ccc52702e64662917c0d9029148ae0ca8e1103f2051c0e68e60a43b013c013811300e9486e2cf82050e5f0ec43b0872ea42f02c4138411f823e2eba5fcce811b9d2f9e5fc8be6a42713d427c83f6a1a741d4869819f040106a628f84f903520fda724c5271c91012e292804aa41b0cd455551f58d721b528f0c6d315560cd44d08e8906622a928ddc24f190946c61bb91a305860d5418c82f905f608e411b8e810ce619ac133859ca3470ddc7d151a1956a445e553911714b5466e301826ea31743ac705916499bf1e04704847098a7121c24583df02092fe66298cdf05022fe2629c28705062fba5f3ccb917ce337a615cc531856136462551898bb23f1a8c3c60304d545160ca8d6083df1e046c381ee8f8f12e43e3511f8aa212b42b74ddf9bbe45927dfc15302f1395604d91928f130e5403946c38d0e1b32238c47308e213dc799453181fe447c29f85430912141c0fc447589422d343cf91450a6107b60f681eb09f213ec29c853b08ea395436141e7883a125c0798559018a07040f387890e361c7c3a986fd1f7d45e60ca81fea2df0fb41d8429385263e628b5c16717a145561b3818f03821c828a5c5650a561b3c2bb84bb22962ada590c55f0d9e2adc5578d79155a129c2f2916f13422c8455884c322a92c8628e84a70cf245ac1e78b2115522d7c0c1818506be34bc52d516f9af22ab42958f850aee130c5585155955a2abc6c5922f15653a1e74381cd22ad452e55886330c4a31d2893ce13155137362fd8dcca22f40443cd50d98aa61df2771c1bb048a0e723cdc6d1156d02460cc8d6101221e6a5c5c15b03563d3a0e5c1cb06c607aa5bdc36b23112dce5b9837106c62e2a5b9cb6b06d62dca5a6c7811b0e2dea298c56f0ae214c48a545359dc61e7c29a4a7d969a29f2810c50f204105660e981589c8f143c7234b998a322e6280ec51120393f2e296916e833707340cd4dbd8c0a47826ddc30b068e36ec6de82709f8714747e14f85892a3f2a722c51f1c893dfe2518f848237046c7bf4fa38416449a7a1c55721b1380e28e8fa29bdb4af47014dd3839638246c386951bd92ed62eb8dd28a6b03cc25091170ae214d429884f103d63d0c5da5151816249c28a5c4f50f11451629a856e8f1303cc3c48470967703cc25091170ade0d7c3cf86cd1b0e1e0430f8b3aa2774a0c3d551238966435288bc4a10ade3b8c3cf46bf9b0e382435f86c10a7644ea5f3c28517cd440e3cf856ea1b716cc82bc0450459415681791f30d6d40961d483a508c93eee36084f722a93dde21291ba88df12c42374e3f8a3606141b9867f1fea38fc29a8d3c9dc71e046c380f303da07ac27c8ee29cdf146473749c981363dda4e0c9c1065227227dcc335138938d671f81850a3219e48c58e349f5f060c0dc4f798982448a70fc3ad1c3d038e02080e29eef14b482b81b89ee7087c17c4f6d843e2ada7b5c6151fa53d665ad86691eb13da625b89409ebb491c5824f598b3a19bc5ad4f39896e15c279ac0bb222d3c8e25884b712cd3c062328461084a134a686cd0d19a609e46714efb8106492a0acc2cf02b13b6610891a29d9b12f4764c425091539e630d86b69cdf153c8d04e63866a271a723c54f09b538f61b192ca9c570f042744deb81e63db264acd4b0bd52e3e282806696772cec2508f6a96f703cc5bd4b87855a47d25c2c0711cdd2e0621284b9106a118c30f8f2296f73dac59dc4f908e529261568650906b109425c8fa6876f10740f7c0f31ee5053674f8f8a80e7067404a819d03de01cc95a814d033a06cc0ad83b70a3a1f4e2a98fba8f273a2c36a471d8bca458226fc5531f7243b21e6ce6309bd0ede0ce81ef21c201cc1db871d079a2cec1948b56879b1c741db819d00e614641e685530ada1e843888f011f151c760ce8df50f250ede1db8073033a4ad40f743b7876e07040ce8793012e07bc26385190aa615b43cf87a11b0e1c447c5815b21da02ec0a080eb03ce060c73243b7833a1e4c04b852d0fa607bc263914b00e620d47c581711cca141c0cb8417076e008c2f3842901a63d0405781408a6f35747b4446f893e2de21e6cc95144507be0ce8073079a11bc28e81ef1706157c29586cf0aee2e1424884c30cf22dfc1e7862521b63cd20f7c19d0e3a14ac23786cf0abe15dc24884c3149215640e080731702461c28e8b7b0bca02545c78fcb170e2d4c7c583ad031e0dcc0ad901d0f1614dc6c380bb019607bc55580eb253d2e3e5c78b8b0ed71dac7c54b81833a4abc38e476b879e056c3b5471d88de2dec1e680730e3a2cec5c686650aa911be039846f0abe2e026cec1971c8d2dee1e6819d00e62dec6f58d9d194537ae930819c9b3b06742938d9d00e637ac36a8d8b0922130c57f8fcb15f129260ce807314923f2c5214e2187ba142a6f5c073079a1b3c57e4d9d80e6158c2378b819af22bd25bdc5270ac63a2459d8b350d9e35e46c58b3d1666) (ReplayFast.packedGroup 6 0x4d9624893650a6203fc44e88a1073648aa9b2c1951cca1b4c583849b16294b169b281951cca3844248837906fa0d7c3ec856b0d2a1e7c441887f15d2382496287ad0d8206cc577862502b63e6c86884bd15d54d960ca8e650a1a145c0dd888911164b129b1cc2d03562eba9b0d01504da164c16b500584a2401412d535f856e065404a8e651f164c6470881f9028e00fc07384550a86152435b902f23a941fe04a8e651f164a4c83f816b0046163c9aec23f1afd4d6e15b839c857b071c34a82bc9c0b38243888e911c094bc624f862525e14d6620b84130772033a839c3cf093618948398f2c9e6719a4799474f8d2a1d3a9abc5e519414d562a3845ca6870024116511fa686447a6a8c0c5223e35440ec53539dc61f6a9a8c56d09ea37da84dc4a326a13eee70487810c4a128c7dd4c79a13631e29a8c36b03d94d3e3b387dca69b0d946ef520d855e0e641af920c83db189423880f303d94d2e1b28398a69306140f3529983824a6473a502d81d636225e4c0c517913b9683d902c8a3f147c0388ee4a313155c742406580ca46229a1cd511d6d3a7674e93430e354a7e32b929ea68f163434482d90639167e015859ea68b131c23153438e223ada9a0c047078939be2268fd082c7058c7374fc18ab23f0299ecc53021508c6118933d188d32762278eba97bf2f7c3478be4993332643478c9ca67b4cf463182790c1209cc13f8c8118da092c64293410c86320a9a0c13d089e039299fc52709cd4cf663182790462311c6368249049609045d78c8518ae4cee1f6802b0c16486a99cc01101bd4cde09e82b8a66b1d94378807684ff09fc5ec53338462321a998c0e517b14cbe01e8fd0a6574cac996cc6304f6311a485c90b018e032c47e490b9216030c4c2532ba6561ac413f532ba64a092c994cc850d1e322a993c68f193d09fe643827f18c54c96990932398da2f6413b8c62a64309cc0724c5fa6420a1413f8c5ea64331a413b8c7297ab2f5c5f0827917a93f5694980229f9f06549498d61037606dc267808302d63f3a3f2c1751b9d1c8e1b586be8e3f154c0e380c3213e15ba238c7230fca1c7c3c280f30c4a11c26a6c7dd0e361a546a68df6876716ac1d98fd504054c7e02f810891b3056c46c507d809241f298ec3810a923d1a6edc55702c20d8c6ed531b9e06142a98cc2b7012a04fa978d2f11fdd4c5e33f905c9e6f0704390839909f61d543ab8e090e223a4435e4f338d3a3cda236cf3308d94c562a980c305524c1a989c16109b9061e027818703593cae1a88f2a96ab155c5aa4f098a723c22025c17700954c4601b809d002203823a8c55702c2076a1bac6db0ea20dd26a7c559018a353a7a7cf4f02b606b434781a8a61f158c2a5530d8aca39ca985c08f03714c2630d82a0a58b065470892c51cc14c1e854856e9f83070406284971f814a661db870e8e071c0c0b45269a3b61e2a78cd2f50a8e150c2638dd525323c640a98fbf01a649a474052f58a8e150c26383b901b2117a7c9c5650c363e4a825c565209542162279084a3271b3c8c98632a41b065497a516f8422083418c459f8b3e45ba2f8c1d10d4e0e141ad40038b8e17c40014fdb818a3f6c6a94d61813635828f0c2c306ee1f6c17d8241073947263d785fb01d209ba8a5c113035940e621c863707e138f60598108975b2f5c0898bac9c6f38f452f836114c13676343850a8803100402d83e286db2b9c531836d15b134ae0c98d9c9a1707d48e44ab596422ad2660c4b50bca33a2590cb2113421b4c9064b2196422a9c369832b15552c8629586d315562c8471b8cc096432c843698aab198337d45568395033214ac0db815b037601a449782b9055e4784559878d22962aba65cccb91a56340431b8d029973341468486431a151b8e65c90390dc6330265ccca9197209e4653530581fe433a981c1db1cea02f41d15301a32a2bc297fc1cf03f14a6e07285651a4146fe33c929b23593f5e01a8fd70761347e0aa8d1f06ee0b626e4c0231b6646fa5a6c4a3169908d601482351b92347297ec19522b135b63c08e091ada13dc35d52fb8cf2378292ec55d24b93bde01185df1ded4be6280926486df1a541b782bd857a45cc75e475b8eb60e6297bc4bb1d914bd62958edfa5ea45e274ac52b03421a1c1c38edf22f2375c2bb850b08f63a5297ad26503f54bc666f879e9c9b14647269164810b065c0428d60a5bb146433c85e51bc24b743484feb9fd61b32759c36b0d7e3aca977c0d501ba008a96dd2bd0d4e1a1c1ad8d9f1b651d8e1cf8762a58f4b1c63f51c1a38213bc27584590a4a3d5a96bc6cb0c6510be21786070a9202e296acc2d05da322a21ac43507d60ec287dc40507851876139861c8bdf31fc19d8c628b5343ec10d40a384fa028a10ec0df015207e2051c5a5043a1c9439a85ef014508ce2d482ef0066086a001c23300060982968c52d019e008c0428410a597011c22f52c5826a07340fc43b78f02361c0e083b68a63130c29852b5832e03ec0fc4f19812e14b42b083b51baa131c969841102da033c0698f18a3cb06cc8f28d8a9b7f09f46df529f85ea347a94ac42b091d2d7e24a8b5ea507054c0eb407980f2025c29691711ac206cc0c9928301ae4a540bf5283812e0ad403c8d61032e064c8a281b30a5a45c494a92d7001205fa529c54f0aa2154c5294079812e)))) (q (q (q (ReplayFast.packedGroup 6 0xea445e904b10d1126678884e684df224c443826f0ac60e9424c85271d12139c32f877d0a32127c3e8832b1026179445d8bc9231623aa409c32b0d220cc433c88b5179222aa3e8c00f0042007400b87c90fa2382471491651ca621144168bc9064a01ea3bec26f09323a244438eb1066222ca24cc8871d6209bc45088930a32127c2b887a10e220cf40ad8335101611ae2a98e26867b0cd42b183a509de19c4198881284df3ac413788e9099a480c44583a50bca343c44783ad113109be75886d5110e3ac42b2826f11ea239c2f283a5001e0ea4010801d002e1a6c7f9882f037e394c2a987a10e22077c7c68f4884df222c75888871732480c44990252072153c24c856b0f3e1e943e0906b0efa38248b288930aca0ce41d283a90b2a1664010801d0bca3e34232845d01b604f40998845104e09bc34d82ab113a3fcc7468cc318360b6c0df846b19aa0cf429e4f8d8c12186c7c691608efb15941d2800f07520074269877ca0d7221c7588893207212645cc856b0f3e38248b2856506720ea4010801d108a075c83550399d622102812c8871d6222842ab81c70aca224c24c913101764094304861b0e3a3e3615588669ee3127c7f787a30ebe1e843a9854f0a2e0f3c20e83ad20723dc2758c6cf1d613dfe1d2800f004244848a78f118ce205e2758c5950b1e18b44498eb10c4a3222758c8eb0bca480c6424e8d893639a2606cca1181a189407988089c1701cc4264bc9874e149c89749b38ac613a244ec5950b1e18c498e4889a24240bc8a747d9874a003c1d4801d0aba13143bec45f08ba186c06f46e1894614742f283cf1d611b760b088988d83143c78846279f1a3f222f9c0f31791172635084208a3f149c274442183a23fca20fd333188d0fde0d0918487ab42a42b5437f81e61be474643098ac6139a15ec1850a3d016634386d4800b0014369877d06f20df41bf835f00b23a2415e8ae315e22c749b58a1c857b49a418483d5126a0af44a243d58aa6146425b856b0f3e3824790907e8613283c1948a0c80b3016418489b3135d0c261af818b16063c84184888880b32b8c19689ba800b1b4c1be837f000a2b9458e8b1b0a9e0ca456a839b06fe1b4c58e837d15ca19f43be8945096e0de45798a1f160626cc38f81951ac23db45848de10cbe0bec18090a50b0a16342f5805883232a9c052c4b70e3d0016369837d014a001444e877d06f20d7c0c88aef12823c84184ce0b1a45064633c877d06fa0d7c2a781910d2a1f6425b888883230de41be818b865a2b5a002c6d3014a19e43be837906fa0d7c002893715ae220c43f8af115de26bc25b81951fde1e7c7048fbb06521b045768ac70c3e35849498ae925ba179432f818b033607e483381cf09aa3ddc011418ba52621fc44181010206008c0b583010366093464240a58a32144c58c400586be3c843f18e290da61df40028b191e722502002c35f0d2a19e4369877d000a250c480854f218e0654035cd61127500161af8f210fc638a4369806b1fde00142ab8a1c80d712dc25a89bb160e06546b0400586be3c843f18e290fbe1d7c3ba87dd0e9a1f8434a86790da60df42b58ae3113e226c4dd81951ac2287458381c70bca1d9c34886630cc201ac20f85f3014a108427e83f703160644184806f000a1b841ea86270b9110861e783d10db9107e0e3834080d71f7c3af87dd1aba407470f923f0842107c0ae816500d64a8a758cf7f1d614c5e75b8b0ca58b04545d147778eee10ea915c15b200d45060ba8e6a9f2b1a547ca507f95ca0ca456a4f959e3e382c84842bd857a24ca4d9c9ad136626f2581c32d15c926ce86c897a911324d486c89128efb1df4444837d0da622761968ae28efb22243be86d313752226444877d06fe227419689bc913b222415b877d06f20d7c44e832d12f5227628c867d0aa60cb44d78695218e1f644d98491093e02647ca89b691131df41be89ad06fe2b941bc8ad70d2a0d7c78f87e31c521e9c507477d86f20df41bf835f26da1df45818889113a2b5c572887b0d2a19e42898e870a564504571489d91121df4581819526da38441bc837d06be22742a7850f26be19fc98b8883258a0adc83f80fb24554d7e1af837f06f206543be8e65160622749b6854f0a1e4d944448e1111523e2c949815b02d63e6c0118b1101f628b49af536596124c5c574489d832a39941bc837f26d22c745788b070d2a19fc3be936d22ae071c2ab93690736228444481951c223af43ee8d5d0ece106c7c5929302b605ac9b2901d00462c3c25e80fc91132c0c0ca8e6526da0de41be837f06be229443b887f111220a433f86950a22155c3ec936711391df61bc837d0efa49a656b8329158d1df69b6837d06fe0d7c3be8ae5158a1a5450792691d1d1df6194877d26df1b4c569477da6da0ca4506855706fe1df456a536da6da0654708837906fa0dfc1af8b0326de145c9b88ae116362bbc33f86950fb2154c50d5371832a149c7c4536f9cca222444587ad16094db60ca8e1126d2227445087ad16314dae15e8ad2a6d306549b3c52b1f114d96450889d1d0e14440ca8e651c22056c0d8817102d6008c95a80fb0a861524915813f099a11542f286b70cbe0f328abc6d314392c0e9b29157032a3994258849f1605455e248819506fe03fc0fc8547039a122424584ff074e0f748ab85970c5d) (ReplayFast.packedGroup 6 0x1ffe0e092768fd306548648ed48fcf00dc7da47d9938a058451547d18b56413c10147ad871600141c947838b4a34723bec5611c551ce61078009003a02c420c45359ec614d236ed0c10be717cc31d863f193d17ce639863718e114d60fe81cf04d112660d091f889274a3c2ae8e7f223111ce2a9911a8297071c34a83651c4e077c19f8341005a052c05e82e104c21ce40b4436782fe008c0cb87ac8183155c060816503b5041e2f2888a80f721ac23986d1020e01ec449807306ce237c41b87fd0a3211d40798f0f0c3e063c92688b886cf21ac23986d1020e01ec2ca80731126163c3f684a30c624934450853506ce21ea239c89300f6041c2ca858f0c5a20ac45488a10c4a003c01085191ca211d43cf87811c1241cc23987ed11164b3c24c86dc820f16542c786cf0c5a124c03d81e51126007400b86d311c2189403981070ffa03cc607449380f6224c2498395108a01cc84d87e8892701ec1ca85950b1e18b42b381e51126003c00e801700e6041c24987d901c21df440485f30fa11df684d87ec89270e540399203181a1794475909b0ffd11ce43d9011115101ee249807b0efa206c4198473119a3dfc4658161001e00840bd88930d9e23442ca858f0c5a20623bec783109a07444604493909a0654249877d0f0614ac6ff92068f0711cc450477d909a3b4c249c84d08e601ec46686cf0abe224c03d88d10c4a16542c7862d032a14ac8c285990d1615dc3be84931bd11df60ca852b003a005c0fc8109026b04d47ba44938926231c901935689db1e0c3ef9072892735e473f87f91a3622d45f14473909a124c03d84731bfa220a239c07b08e6220a17bc4e705ee13a2250c2f105e613ba239c4a106f24164075881d11260ea48ae86d114a6450c23944a190d612841bc935a8943224c24f886b094213b4420883089db21ac42084a109da0cb43fa44ed8ace21041d4915d0efa003c00e80e109a22f72250c8ab10d6159c449800f0752008400e87e7094213b44108fef0f4245743a9881f01c205ec4058d4f018a136442944ed8cbe0e942928e2f09da202c41e881e915721ac40e886b102237fc455832d117d22ae6ff8519107220c61968830907305846f8449389262132416cf8703bd124e4358493103b158c2e44493910e0ea48ae8493111e1464449908f0f3e1e04195887b1c1e03ac86f8219103a20441998872903b14b444544939072124c449881d115e20b49038195115520b610c882c915f226472987a11aba3a3c457821910e522be903819511c6204240ec51911ae20dc46d908f0f42357474788af0432481c0ca88e3103920e61d4915c88e7146423988e5185d124e3538421075245742b1849311ae20e44778e530f42357474788b104320cac45e44938d4e0e140e885950b1e124c3188fea91c70cb419a88b88927224c28c908f0f3e1e0424980eb208a187c464ce330a12392a239c89311ca411423983cf11c523061d4855f11d907b625181ec917707040f54471894611c245ac833018a2322459c0971ac522762a8841d219635b435d879f09e615aa36ec17b0db911b6312846c90d701ec44146dd8c4a30cc36e881090d31ac45f3485389a22f4a420c01d002e0424707483d82b63542409ce29211101ee415881300f6154c4498519093e15ac3cf8e0910461b4445448278aa63a12412c52d074a0e9c04d841090471a5479f48139026228240cc6251865204e369807a8efb0cb445e44998a4a09be2b183a5001e008424c84e880f709bc4438893001e00841d3801d002e1df44098819093e0cac03d8823101614b4897918b1089208e00780211126221c137877d1026206400e8017093e0cac03d85190ae2462c3cf88451b0e389444e88249033003c010801d002e071c72985530f3e1e846c3871103ba0cac0ad88231d8e209c40c8ebf22ea214c0c18df6904f154c0e38e530f421c440ee815b102214b404b924a904722642a981c71ca61e8438881dd02b60e94413481384de1df48a688a090030654732477d84de221c449877d102620f40e38823100a1b3c40487d90d2a45948fb8800904720f42ab81c7074a0ea442082af066a4d3441188fb0a5a44d446083611d6a02ec06280c311e2412c4354841907a003c00e82af094621a4070934d0d9e1f440628bd8907b21043f4883d11570cd4405483d89460abc367884506ca3eec31287bb0c9e177c89f48138efa221c409883d10820e948a78671105b0cc441648138efa221c409894111ea0abc9a686cf11f121a629483a5074e13142078411049e336a409c26f110e1df40078525074a158c274802109ce19c40bc801d10d2204c47d88090fa21f6406280e117b121a61b283311bbe0abc3f84813874e1b3c89788b3064a23023e8c8fb0fb22c423bec26f110e224c1d287d11026394c2a987a10e22389c0ad877d104f14944d9477d838e154c72987a10e22077c7268941066a1df2409c83d0a4a127c8c58845074a003c01083a7003a005c2b184e909ce19c41958179225e01ea3e8c88704de224c0078021003a005c2a787d10fd23934422869b10260cac03d48138d0e224c2a78b3b104a41e47a347d18a9e0e9c0e38e531c9a1e843888ec703be0cac3be87e710121f443fa477d81760cac1d384a10e3e03143be886710262c443e8881e90270e941d4904a8fa314b4897477d874a)) (q (ReplayFast.packedGroup 6 0x19941e64df18a4e36626f5d1f9064205547cf4ddf9c2602944934dc7894e0eb421e421d806e1f9c10e4dbf84d23d8c6d0c0b503f136662b18d419be63502277c56309dd35b613582690b064d0a6a7c333135d350677284e69a6b055c0eb4d338016055c6e34d1d8032002c06f4d1b9ba61c3a687c009213116f62de8fe28f5f1ebc074826899f71b4450f462d8c5a1b7266ac67d1bc1330e158839c997b12dc7f88d22993f12dc8548d2298f7381c0cc935298e3197c97d4c5f8aba496261ec1d106b530ee00c90b298670d54785835a85d3311c1748c2c985f1a8460dc5651cf1303e62682df18f50bae6588c7905d60ba467d857b1875303604481b297af186c2b28f0097ab15847de4bd39f0a29a25d1c52b1ee92e6600382b7044a40125c9c5470a86036425e80ff08be00f40a04b8b856e40125c3c00526b52e162128ec096f73fe40d94b5b8aa649dc93d9315037e2d6a5b0c2a705492d6e0758ef096ab056c7d74837a57220da5a3c52b03752cee2f284b50c9d2c060ca915922ba10a408480551ee91c5e2a987171a4d294e31c864118e527160be833d05f526ce1368fe904d607542a5496f98be2f5247dcd211b9523d62b1921491e319943cb48efa29e1f546e7414b870a052a1d8c5a300620ec2476c0b1021123ae2c0910891d3159423145db804e176a473c13120bd1976166865c91cb157c8b444ad895a12c458044ad894a12b449d48e3880614ba470c4b11715237e8518ac48bdf17bc63b48db9f6a001c82f48d7800e3d12465c239064123060048f28915316c42d784e68f63154c3d848a1855e24ca44cce610369223e4c88363135d222e25d84251e7a3b82443c6b10601220e2d890fa90f70cd419589a290e700f436f486787da2302426c5f50c6120ae13982b8845708ac17d48118b02160c31747ed814e49c23ccc017003a041237dc52d013637ea37cc6f9095e12ac4b846f992de12dc5c945878902152a2b9ccbd186a0bac61e451780260064082442180520854885807687ef1b94306422f9a820e22103c22f1b32081a1a7c34f22710486013812100e90cf60aa817a82c70abc4a1414b83a23f72083c14b0d9e041a0a5c10702961b4c443414b80f6041c1d383a90b2a163c3178487097e222c45787ed002e003c0a58811013a01c403d84bb111e1fb4007801d105603840628ba28297058c37d87110df21d2c08388af119622a41ca807b074e0ea42ca858f0c5e121c25f888b0976223c3f68017003a22c408283a5001e069c41580e1018a15645eb8bdb17c60ae42b983ad0c421724139814b1105058e08388af00f60e9c1d485950b1e18bc24384bb111e1fb445880eb1a6a20aa083c07b075216541d3858f1142041c0b18887067a18bc45888a9090e03ac07f84c1109a222c5bd92e2867b01ec083833d01fe058c705433d820e058c4438e0b114201ec1d48f1d11160e9c24484bd111e154441583f710220cf4441881d16c2226219ec8111142222c40f87a10e22389c763815b067a22621fbc19503fe0cac1c3887a82c7041c450807b0752058c42683f709823c7489980eb1022146c0c28f0f10550fde0b1884d020e163c2ca88a100f60ea41d3888b0a2e1b4431788b11152121c09b84bd111e15447fa879910f6220c137c3770739058e083807b01fe0fda083c58f0b0e041c44585eb24a5041e083801d002e058c08283f682c71fb408388a1096e09bc0b180eb07ef1b44458426f8ade154c41541638f4235743f683f7055a219c450800f004209bc2968525102222640b18873043e20ac0bd9191103509be45085190842223c3d586ff0f461dd43f683f7055a219c08384b7074a003c01083a7105603140938069082a177c36888a90cf21a4432f9145102209bc199817b23de21ca210c1070b1e165403d88350da218ba1fbc10711421fb425b90eb0f561bfc41586d100f616542c7862f116220d40758d33111d041e443810711160fdc19a8810820f22843f684b721d61e943e081071106233403d83a9074e1794327861f0842121a1fbc10711061084412410791421fb425b888721d61e943e087ab0eba462c45488cd0d36221c1cc835f22a60d8c19a86870d86213440883f70c3e14b4083864e8843124445087ed110e43ac3d586ff0752007400b882b084222c407581051a6a457444744218d42124445090eb0f4a1f04466807b07520e9c00e801711b6108446b81050972123c445861f1cd1236e03d882b092222843f6888721d61e943e087ab0dfe1e846ae88cd07520e9c2a185630aca226444784d51d1e34d485388730236108c2ef887b227e0cb440848d79142223c2558551105615bc3d087110d420ea42a58421037e235c75b87ec91af1b4470548cd910e232e15787ec918f029c099847d263d0db671b836c918300ac90d4837894e20da3e8c0350fa122fe01390fe9073143c41c43b3806a0eca28ac515262510d62d18434917b16946df46c18aa21b0245ac1332109206e28a8b548d531aa440d43db83460f6a458d14700f522be8a4807a915702dc91948939d9e01ea435c5651eb1205e40b817c90a715945ad48458a3a2e12420d16f1b4120f629f9234906f144c70f4833894637aa1e6c513079920c62578b86904307548d3481f8a2e4b9a40dc6831c190f6e04383da90330dac5a346278aa6189a405c4ad24d9) (ReplayFast.packedGroup 6 0x13ce4dc84f313fe37fc4e74a83a35213424ffc4f30da22c644ff8a831282146c37a8b0d160a1bd45cf4b0586ee0b0c3ed8e1b073a09040df922b05f127fe58c86d115062c6427989ff06ee1b4437a8b0d0ab23a9c32f82b716361e9c3d187750a3619e497d86910bbe0ddc0838b0501323e8c12d4b9f92822c34568815f1aa12a0e5418b1a973715142a3835889e713cc57749f181964882279cb1909e6406c50d44f3943626e458c86d11d721b4437a8b0d0f4e1e843888b9913e22acc2798b9b1282071c803815b018a1e9c3d586ff0f461dd43cf8e0909562c6c34a86790d7647bc32f8691035618fc0964b9b856a2a62279c4f31d4629aa5ccc1c725192e561af935a96c703ac98c4b4386ee31ea54cc37d0739266e88384ec91ef31fc1cd8c6c916719e42f28fae8e1300141ce46f58da610cc1978b1889e74744535432f82d2286a0fecdd30f3e3ce427a84f31d0505a60fe8b0d13360cbc0b486f515f61c2434d8f470c3e22cc1c381950d0e0c8c2a9838103fe03fc03d8ed525ea2e542b787a10e224aea459c9410aa612dc80682af0f421e9438887c11c4e193c0ad85e51eb91c662a9900c8e0f030c1548eb48deb2b84195832f15f511ce0ad88b282d307f419781c70aa605a457d8a6b06c61c641cc82ab156505a60fe899b065e2a6457d8a6b04e606640d381c70aa62c341b188f711f2389c0ef894102b600b496088b3172a15bc239879f013e361c0668df70dea0624383833102d12a660fe832f15312b067f5900c95332b841958e19153123e60e3855306c61c641cc88f703be048c08a847291ef1c3c3888d870f424d42384c5531636393457d432f8da22c340fe899b0aa640940ca8b6312821e7447c88f7096e029428c8e5315821e843d187110eea1d7c5cc837d1c2e024482881ff173649942f285010e120c845a1805f065d2e6672987a30ebe1dd43d087110a32154c19c90191ac22e6c2f28de10e12197c5a1821f215e1a7460d479d8aa6412c72987a10e223f5425b86951ca61e7c7048f3f0f461d7c3ba87a10e22154c28c837d22de06540ff810715662c4c0488103160a1e742f292fb0e12197c5688b9382e208a41804b63832a071c2a98e11181a413c5b18519172615ac3d08711012a3e2c0ad832916862e640b5903901f63a5c98c4b938922127c5c98b9e981b0df460690cf026e0e72827c1950aa614646dc87e31c5215ac2488b9310022e525c9ce11084a03fc07e88b103f2122476481cd172617543178ebd8b2e008a6dccebd15c11c260e38e270e12056c27b8db90365412e86c8ae09c3338647b74c0d86fa385c7038e150a8e303406c92caa04b4094535503991f223dc01150259c262c6a7eac1c724ed3da694582fc9337266c4dc833515f5266e4cd81fd0da22c344dc8b1b0a361ec43d386951c262b443cf87a314d638243ba875f0e163cb479f861f16264c1441a89411ed22c1405288450bca01c40d48ab30cbe47c40d6499b83fa266c3688fd49d733ae4570501b93721ec45684fd595c226e475cd11d163507f650d81fd15dd1e4e1c386871b3e06546b2808f02e23e04897432f832a375c7ea41fd83fa0cbc3c98eb89ff30ab49834ff181ba46ba78fcdff14d53ae69708ed314d51e4e19781fd1d722bec2b3879306622b4275ccafb25922b8266fcae120222c6a1bac3751e3d1bee247807a865f2c340fe8dfd14d60cbc1bb8c7b065e21640e08553140a250425b856f0f3e1e843d18d870f021c443ba883315a22c4c28c86790e12177c2f28b0509721bea502c37726b50cbe19788598da22c6a197cdfd065e29aa211cdfd14d50cbe8088ae083fb286c57781fd1bfe1a8442c89b903fa159c586832f0f4e1e7c6c386d5249a0e0c21192bd1c3a06fc3008a6b030a041c039886b128218ac7ec8b12865f21644dc8a05065e2b4252bc49f19bd21664dc81fd161a21646ff8aee90b32bbc3688b1b0f4e1e7c6c38377257a15942a989ff05863ccc70d83191d4e151c32f88591e2603ac08392fb160a0f6c8d182391b660be469b83b914ad21661bb8e1b0a8e0b0c18c85651e664af442c91a3047208dc17c8d371b66011c52bc03f08c927fe1998ad093e7034c75c49e5889e0a920fec1fd1337266c4e7c32d15c1266e4e7832b13c907f657786d1133607f44f9832d16c507f63508b0d0aca159c4f889b906f207440fe854b01d6106c2128ff114ae189424f89ff19be1e143cf87e10ad614cc79f4ff18f4e1e7c3c080eb162627fe31290dc93371b4458d899b13fe2a0e7fc8ff115053fe671f8a6a93ff28d480889fe9fe3406c751499b939e40444cd49f38da227ca7f5c2af22753f766838cb7050e2fda7ddd11117cd3ebe27683cf1f853e3634a85591f0f208c20e934e836b14ac0ca81b49eb315747394e3d80c2152c2c38e3c9e9303f42128f4499c7338c13a8cd28cab19543454f45800e00440734f3d8d420d72794c3ed0bb53c2e6238ef198c609d46364ecf874e0ea4243807a9d8f1a848c3498fa022263a760c8c1003200242b1906f09de14947e84ebf8a5e0192758c00d003e05ec76c4e8d80364452742d1bd14d939e66718bfd04ee334a715c0190016039a712caa9154a280c4d087b1156935560b38e8f1aaa078a70fc013000e05fa706c1670aae382e6ab8e8e9bf7059c6fd4e07a2de4c1403d8ed49bf7))) (q (q (ReplayFast.packedGroup 6 0x10e244cc36922364a3c21cd251269a26ba1b4c55b0a4643ec33884e71a86446c7c1817702b63dfc1b48fd108723ccc16190e7041622648cb8f37101b44cc4c84439a1f63e0c0bb86710ab6350c29184e706d23f448998609223619e41d5832b2216272c1b58559087245a44e64369a266446c87d8f8302b619c47bf8c2f16420aac1b48f37132a203480c5133a1f6086488750199e663e0c0bb86710a46156c6a190191a6e07546d9868907c2478a898cc0306b544b63678ad486131ac4184511b8d9e26f2833c497253120f62a3883c8fcf3b3c83343b7892e0eda1d8c437076104be09787e68a2b155c28a4435805610d2522c42314891df6293877c993b010c64e4fcfa1323f3a7a7c51d1e9d008601092369a9b14e498144419dd211025d6c38325b5211625a884489271324249449d86e2353215ec49d057928e61958a38974f2e9c5d68119258944662f291baa22b0cd44c8510f865626b24c9c331066a264a885c32b066a2652067c0cf082d4426690926ea20f0cac5724f558d123d5287fc365135d43ee198925e94e30cac1988a7087eb179428e83f4a1bf0cac86ec3311589432e1958934911337cc44443f787ee1caa80cc6a10ce239dc222914e8ce719cc92b477f85923bd221cc495083a410c3bf84389eb322a42f548d9898a2362756c55b076a4b4c2628ead1a424b4246ccdd511b23ab275cc9f3028505660b681589c433d641ef8db291331a8475c90188df71a2471045fd8b3a19b41df933e875306547088898874f0e9c1d486fa8373149c89791350d0e066498e83870baa0c8c0dc8563219617f4318848507be34ec6b28d8f02e613aa865c199063906e63438199070e0c8c293912f226a05d40dc809b1b4a1e4a864c67123dd43063368d42a16734c473b4cdf85664bca477c2af12891f0e83187c320f6337a316d14f0986132c26488ef1fa23aec2c085830c5938164a0911f02d11df60b9877c86d30da47028398a097187c3034dd1864a2b1a2fecdd10bf938163aa8e050ead3af60ca8e1103a21a8482592b50a963af42184f1f872a0e2c78f8c7ea10b140c0fc4aef95de15da7e3c195210a3f1a11ec19905860afc750823d221e36cc0418faaa10b0654842428984260a22854c2b918d9428e617861b106a19bc445509f9f5e1c8c3c55099812a3dd2847c61b1d2d4216750821f1f9e3dd44dc861b0106417c47682a29d373a6c17d423d84ca098c2ce80230d1208f2115c66f045542060b8822905f141fe04a924a9e3f3c7c5725079850e2f62835c8a5209f041c011502594ba40945638dd30ea9412e07f92fca07325444ab81bd12c54096450934b158d406e7fa8ad69ed3071c34a83651ed2389a80ccee71a61022e0459004a01b07041b587069fd702ec9844f6982b63da27e6c19700fa06ea716c5651c593cde1b58f369f8f020c97f8022991b0eb4646488b8aba222a383c70716413ebe10f91251d373a6c17c4f8789763be27aed15515c93c7e1b08af28fb3059c3ec4ecd899249aa75cc1a30f6636cc93e4b858aca34dc2328b85084e18c2239c4731f413a9e0cc868722fa0e1c0ff80ff00f61c0a752c51122fd34a628085091a511a0633486809d4305c49854e9789763b8274ac1a11ccd3a0e1238da18d0e0e1c8964c2d985a320426c8c8a9ae71a6c3664ad18c6a43bc6d046198886114c2a546138026064c7e3435d8b1a2b4205cc6a70a0e065c0118db304c610a406a854b06ba0a8c05c82cb0c261864228810b0b3a18ac2434b1b9c4e3e845304b139d42296a577c54303f12b864828d2d11fd2b462c98630956703fc7664a6b81fe35ca4dccfcd0206008a05fc6f5017e0cba44bc55f0aed02fe4dc80bf0dea108c44b92af12820abc5358f1f156529ae74a8a6a912f01cc4a086cf055e2c6c1b5909b112e2c4a559caef269a2c6a44bc1c11d660e648b1861f0eae03ac38892f7262d22560e083631d6902fe37a80bf065d202e0759058865f0cac57040bf8dea02fc44a8941055e2c6419780c5101603ac44b8e0f14d5225e7298553018a1e843888e1915dd225605f89b916323c7c72987a10e22154c95d8aee8e0745c427f8f8b012a0664708929302d63b548db8023061619de07d8066817f1bd44dc81c1017e25041578b19065e12ac28c8e53200e1eac0ad86ff2492429a05fc0bf16320cbc0e08e530f421c4494687a30eea1e7c28c833115a202546c38199058619dc55982b3043e4494064d23904b502fe0d38b19065e154c729879f0f42361c3888aef1bee38647138331112a225c0c4818d017e03243814e19838e077a6dcc38520b11e7634d83871e8e3ccc3ce4cdf853a099422049b993720cd437a4c0d8d2a3e1a3cec62b0c52080469892431d491bd62118afa89e710ac3034423943613cc3ce84230dea303466f8b0d1282070488f4cdf981a1b4466f8a050f3935460e081de98f7221c14f4ba181364012582c21f239e27fe840829e913b065c0dd4859a4aa051a409c1071da91e7657784f3160a1bd4586881312822164369879d1631216636886d3018a071c2ac8ba1213e1c62409c859160a1bd45868c0d095622746dc87e30a32204a44ec6950d722c3498289ff113a2c4a606c6d316312e7e2c285ea811302249484b0595de29ac36988591c262c624ffcb1b0c4a2c4a279c6d309e6286a4e7c0c51015) (ReplayFast.packedGroup 6 0xabc1b5833521360cc414486790d72157c4d58acd139603142578acb0bca155432f8d430c12463a144c51306d6157c30d8c2f0cbe2b3c25d84251d2e117406e83ab1f3a136c41a878b0c3e1afa115c6cf051202cc05f822b00d625941b18ddb121e14ac47783248803197c8f84325865625642ab81c107321c843ab875909f213ec38887750ebe07740ad924b248e01a41fa897285131b3c115806b016602fc2ab82af05122c44062832486132044445428986120abc05980bf0aae08ac03581c108020a2438344018aae01ac2af861b1d2e02ec192c89515e50c261158b1700d60704931828986c62bca115c309016602fc2ab851300d60704157832504562c8438380c324ee0d7c38987150f1e1cfc20082c31c3a3a6c12e828884571b3c350806b03ca0e5420082c31e660cd411588a5137a041c11ec52b04790e96295899e864b1b3c03582af1eb901ae3b5806b113214ac2e4855f102a35e4870857709860c948b287df0eea1f743a68711066204441d280b3017e155c2898679065627342f286910cbe3da2192ca89064a2a2a493c2bb1d3520563b5806b124a1dac03585c910290e962958577124e35e487084c3074a29d22e4c5c90abe22642958577098643846bc876b00d627622e4c3950872172419586a1113214ac3b5806b0d720e54083884914be0b0c4a349d994ca2f4c53349c7859644924a3cf33133d22663b5806b22292056157934d14c117263b5806b128d10e65908135857249fa035c4390a56426421c8195102a01ac40a81350872157c295857706621794248852b0cf2041c49b87eb126645943ef8fc3079e172449f4815855e4d3409a8439032a20546b08ae8902b0abc9a681350872157c295857709220cc444c8107158e21fc57685c9a4ba3f3a09ac4390abe14ac2bb92fd026a17246ff90ca8b9310e46ec835f03a237fc2af85c90d4202cc05f85570a5615dc19888152026065419581b71eea271c562483b8936226221cc335087214c405980bf066244cc4d589af038e1a548b2934d0fba26dc8cb883b145a26d221cc335087122662f28898902b2c84383927b0a761d568ed8754887344cc21c47d7879e13f4276476b8abe02cc40a80bf0fae14ac6bc90e10aee1b3c24884c316224da454f8aa30bca1daa4ebcf15268206d240ac6cf102925361958e62902b25144eb8b21102a02cc05f8557129a2bcc53b8fd493af251440a894d1292275c0e389d916223adc53bc7110eae041c53788a52419275e46889d693b339fc4a6881511de14ac58485e51e3e31b4642824f1f55275e295855f119e2a442bb8f1f1bd23eac4e3c17102d63f1a4a7c9c523dd25364a686cf11dd2536350855f06620e544a686cf129e37fc53d892d0586271c59080c305722fbc94d900121420be24e3cf3305861b3c6ff885f10c214ac3508395133f08ac11e494f929a1b3c1988fb904320cd44cf494d8d9e441a4a4c33115a91f5e19a911a87eb144c2f28f2507e918b624d922482ef1ea405f40b3872a05dc744833113ae271c4eb87d7066202cc0bb8e890ab627644a481c70c5a35e44a6855911ca30344a7462d8fae05dc744833113ae18b453b8531126529de0bb8e8913ae1f5c19880b313b225240e38acd0ab2303456749498a46156c4a48b2d1af2487c5958f85165d276674490e11265275e3eb8331016605dc74482af269a2b1a4e6d2af15010c967c28a8c86131b3c4a240b382ee3a24291855b0d4202cc19286a9033205643eb8679061227346bc83bb1dce0cc43f787f1124e167475681c1129a275c4a784bf08563e9c450861f1d65275e1b5904316be1f8c27c8de703d1275629181990df61aa4350855b0efa12ec73984251a6e36cc22e84631df643a46179096939b0cc40bb8e8906120e5405987d70c5a271e03989328c5b148c4938a7521c2487c1d2c62d14ed0c263eb8177064a05643678e89055e0cc44e3836b21360e9418489cb83822b3456780c5095e026c8168d4886131a84744830910de3ab21d2c3a50fae19e44e3909b066205dc19281990d521a8474485230ab62b344378acb020e2b3c2ac851d0bca1bec8068d311a86197c33686910b3a1f24215826520961c8a1d2c7d7138e07041988177064a06643548e890a46156c3be89ca8613148c1d283091125272e565909b06d60abc35084b510de041c56786fb097610947108d371dc2122405d902c938f05dc74480b3128f0cc452e48998c4a193c3dd87811c1241ca3ebc1771d121006198912c864b0e540bb840100e63a243eb8325128e22848aa4325872a100403987d7064a24d23ebc401055e45540bb8e8921b918b67c28a78880305dc74480b314e10da67af912081671a840bb85230ab620740ca81d11bfe376497e8ed32332152c6c58d0b01660da48e18b0108610da62c585970b261a2c285806108024ab20bbc33502ed0c4e76190b282ef0da488d90fb1f06056c2ad85230ce2139c44c862d139a272c0bb832b0626071c34a916506ca1f743a6833f05764492189c9c7043e0264159912504a2096c1898311081105de0bb867109ce1f5c7e88e770d2608ac15d89af038e45941b291728c5b22641b4911b0cf21ae487d8f8302ee19c47bf85230ab6272c2988d790fae362c2c4862d1daa0a9c1af934d13ae276491d89d4939b2c841558f37269a265a4e5d11b06d2)) (q (ReplayFast.packedGroup 6 0xe5498e909d0c3e0ae43d287c10f421c442a981950e2a389c0ad91751d8a24ea38ac195070e1a1c18e916f04e61fe4762895d0a5a45d4750879305e23ed481a4707893a432c72987ab0eba1e843888553032a030c5ad8fd503b212cc0ad832b22ea2d2224ecdff1da6441a191ce530f561d743d08711032a12dc5ad4135816606540358135093a08f41c386871d4e0e0419181ff037e03fc03d8ad30fd20c6e18d80be8e0b09cc13a8277188e3f945ec46bf8d1e337224ec1b900d612741ca82732151136e0618942893b0aa44a142c781ca158484b42899fa20a920dcc0b30512154c72987a10e22136c07b849d0d7e1c1408381b91d4e24bc163931c8373154c72987a10e22389c0ad8f8b1ca61e846ae89331d1e06e44a047059ca61e84388855301661afc713815b065612747c589348d7f127419289371d4e0cc4563449d9ca61e943e087a10e22154c0ca81110d7e1c540e38e27223e041c0ad8723263a187c8ba82c7155a0abc38242c78d0e0e1c6cf81950642175c6ee82c70646087c24e87068e47154c72987a10e22386405d8e2702b60cac0358aa715ba087c8ba8e8923de2f5c42a800b1f391c5635f81111ca61e943e08195064a0e1c3438ddd06460c84163810715524c74157861f0bae12dc3278d311b3e087c2f2849d15d235bc29682a320be1e4a383c07b1ade34c415180bb20be20b2382c4b71cd11afe0888e530f4a1f043d08d5d0e22154c34d86bf1c4e056c86f8f470c3e06e405f8e8f114212dc3279247249d1afe157869b0d7e3d1c30f8687070e394c3d287c1032a0cc425b864f0bca2cac6ee852d248e47ac76d91668d7f374456b45c9919e2344381896489b702cc76980f6851302cc035823d1bfe04d40dc80bf05123a9c1c081bf06362b4a144c0b3078206e405f855705122ad41c380b30d0e367c0e3869b1e8e36842eb8f3300d6187c0ca8323043e041c4a18d31093a35bc58a82a3053e02ec47381df0f261c3c38987150a5a1e043af87c10dc22c1a24ec69b1e8e36842eb83871bba0b140ca868706461e74314810124862e4c01143c180d60cc4569428980d62bc211ec06b251108ae05d85df17aa491209ac06b163903de03590f481670e5407b823d016503de07b806b22660a244dd40f7893a0aac88781a1016608ac0358135137614642a98e530eb626f43d0835f0d0e4c743888323213a0cc44d58da1063a175c16283c101f603dc07f807b0c62008c2fa8225135e386405d8bec878302cc24e910f00d60aac4dd89bd263a394c6d085d7066226ac0d086870aa614643ad835f063a0b1c19187a10e2208042a181bf0a8e077c94680bb020e26d46cf8d37170a35944749345078212f475f4135a21e0cc44de8e95135502ce05984db0b921afc72987ab0eba1274975835f06d61c1c47f40b3845604d40598e530f561d7424e92eb06620d7c382870711fe243c48183631cae241a383ce530f421c442a980a524ee06fc0e089931c36265a382c0b31ca612743d087110f3e361c2a9813515c21ffc8854135826a154c72987a10f561c443ae8705093a4bac1af8707034207ec0df927712011c1e195894d014a2412382c22b0e0a37fc43d413580d60e541158135134d1c161ca81348d7f172472987a10e221e7c6c3855309b608ac57086bf24ee0cac0e089948d7f263c4d145c989b601ac11589a7121a267406182a903820dac75a927b0a661d5226dc22b09b6154c7298e4d0f561d7489989a5120e43fc93d44db80d608ac4d3890d05524d344ed8dff16b912764d0822b845610e603586b921e90e963128a568513154c72689ae847b01cc4c8422b845602cc11e82890f122642144d2510aa61464447875a847b26f48878381037e02cc729833103424c741158ad10f421c442a981df03ba02ec0ad89ab043e47bc35882a2845726f4035880d0f1208ac1c1924d257a187c9618e1d04ca26ec083890108ea26dc3159243246108ae40687890e0a01ac4e8890d055e4552059c9bb00d70e54035807300d60704059822b06d608f44a08557074a0a2459082ab0872458c7598eb501d6187c312893125ee2582144c22b00d60e9414480b3047a25041b585570a2624dc24e874f043e3574493443986d6070434a849d269a1c443a68e1904ee0d021d2c395087208ac03582890d4208f419583350d7207941ca89351e660b0c3f58107074a2402144c23d066224ca11ec06b04560dac33c86b9038202cc1ca909b017e0abc2ab8335269a403411e82890b921afc57681c103ca0e3c4d78aeb0a56066406284af1d42362407584db15d20f1464646bf8aae144c2af861b11262bb425d84251d2e117405d80d501ba0eac6ac815b043e47bc76c82f90cbe3e741628fc50bbe3ff22e4c2af269a0c961958ad6851308f4115806b03ca0cc4812423d845601ac05980bf0aae403419a85130382426c35c81e5072a1a8414483251e660b0c08385c9246223cc7b9865f02b63d0c446823d136917261618f330d42144c35c81e5072a30bc33785c92146187c84f45c9820e224411e89b6864b0a24115806b016602fc2ab900d06560dac19a8513055e426c35c832515be070456e89ad018a12bc6c480eb09b62b6c2aa84011d49136e04d8d48864b157c30d8c2f0cbe2b7c25d84252146117430f83ab0e464a92144c22b00d602cc05f8557201a) (ReplayFast.packedGroup 6 0x480464286370269064e07b855f0382003c0c98b1f06e601cc4a58e9d1e5e0d5c59a870f0a66186c0ef81ed01763a5c59b419382ee1bdc07b800f032613ec1b981e52599064e295855f001e064c383871516a23f041e047079cfe1c1a0c9c67907ca179464288a90bd61634811819305ae31dc17187c91e5e2b62390cd1b1d6d1c560e0800f1d3a2bda383c00f15e91bde00789c08b930eec2e486f39d5a05b46ea46e182e636ca36dc073128113ee0398952804313ec369802115a517267738ec2823f047c5ec44fb847a00861998020893b189457c44739ace44c2110c005252d022e003822101150e66084819a86df0de494b41358c663222010c13506de11cc5368dfd032a13ec2118557093a0df48b78021012217245618ab9157e19e41cc45c986fa330a298c32915c513ee0ca8dfd0a4e12741be90511dc6126224ecad3163a12746fe8af0893b06f45714473826a058a1b7c9bb026b04d41b743c196a623945a741358da6003c5318381026a02fc2ab86d30a56003c33c8ac902ce19941e685e51eea026c57a439982ce19942f283cc826b0e641c081950abe466429586d3001e04d4083888515ce071c1e08af90a62239492e893915ee479c2ac80c502b605b40f089b90e1e45e470491fc8783208c3ef87e10ebe1e143e083c11bea2bd21e0c6250a563e143708af721c224e209ac00f07163bac0df813487331b4c6ff800f15920ca456c43818da603da1b7c6d301990b8e28e85e505c61a4211ec00f1591058e0078afc829b26f44d689ab037a26ba09acad915ce0dbc56440f7801e2bfa066c00f136102e634488ca81672bcc3d88ad480d7197c3388839017d003e19a800e805b087c4a7400f82c6394c3d287c10f421c442a981350166033403580f701722c6c0ad8d29001e0d7c71b836b06c6491c5798aa915d21a6c366861f05563b12007c1631ca61e8438881350aa601ac05c8b1b019a07040ef815b0166003c744879f1b0e1eac3ae87a30ebe1dd40f488bb030613e427d8189031a45d405f92eb013e00b4432886307822ab207bc06b019a07040b18e530f421c442a980b901ee0d8c49b9277155103de0b18e530f421c442a980b9019a07040ef87ab0eba1e7c6c388bb07320454975892e817304d403580b3019a058c72987a50f8202e41af8e3706d60d8c9638df515d22bcc153869b1d8a187c36140b9801e087c03580cd0382058c72987ab0eba1e843888553026a2c6c0ef839902b602ec4438b6080d7003c059810702c6394c3cf8d87019a34b40e087a50f821eac3ae87a10e22154c09a82bf01ee3a2c340887700d62c4c946927725d60aac80481df15ba24d41af815b0176159404a8d291f0220846b9823d0c3e2b7c762849f15b6193c29684c70bbe4d62035c1631ca61e7c6c380cd1a5a02cc00780f71d1621dc34081070f421c4410f806b012a0acc12d82510ba234c4152829f01760994876924323e101ae05981630a32154c72987a11aba003c0a6879f1b0e033469680f7038204d40358e8b126a12dc43b81071906447c05c8adc8397109425e80fd1d7105367d78f7302ea02fa07ac2c31f5d033600781631ca61e943e087a10e221e7c7048553026a02cc066833922ca0cac713815b020e21245378a5f0d0e491c532814d06be35cc30f8ec5055e0aac07a414d826a058c06680b31ca6154c1958a5f1092041c19c800f0f561d749758ac101eb296c1c08924819b04d4530806b072a47d407a40b9a526087c35382bf017203340a640f5801e02cc09a8a6f1d160cac52f40cd985e033494f8db3010606ca066c6a12619003e007849d02c6394c3d5875d0f421c443cf8d870aa602cc38385c9158e21c443688f906c638647138df703964bac016815b0312063404f86d70db6491c73686f30dee2b2c05f80cd1ee203d2007c7070b9202cc24e819902c6394c3d287c10f421c4407b8383249a1a1c6ee916f0c3e367c19082cf05a208e40078715020e1c8455282ab08e51c868c08d3125d20a94131903c8e2b003c24e80b3033203dc926861f0e0e17240b18e530f4a1f043d08711054e11ce2398ec51595003e24e80f707064b1c1ca849d0166066407b83830d0e0c8411c8ddd05a20b3c8b78163057209141208247036606ec0ad8527017e424c0bf8797001e011c32f8d310b82300c15147078b9202cc24e81630f5240240ad8e6d017d1726198813514b9127624e81631ca61e7c6c38d2d21b9127609a8a70887319a44e3416380d60e548fa816287eb4a0c2a5438185660fd20b1c163070210e21fac09519ea08e410f825b1e66477c69882a5226e46042c1816b248e17aa1c0c78907010f0636c83f50dda22fa1c0c06b128508f62b284bd1dc23dac77c416388720f041c0806b022202cc11e8ecb2416058c0e0806b07321c848b18af116321d5c3ac84f909f603ac07985570e221dd43af8b151d6a3adc7138113161e0fd46a58b06887301ac09a8a6c870301ac05983c1047a06647338b1c864b31c4574432380f603fc4584135887204d20dcc16b058a3bd20a6c4d309a245d494f8c1a826b02cc0dc81350aa6394c3d08711093a0c8c08883250b920c941918e530f421c442a98949070206fc0a64325893a0c8c72987a10e22154c7c5815b1c4e0c922e4cea725761722191c49d0e0e0c8c4a282ab1ca60c8c198893304e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f640898c0480af015c3da40df84e6037a3c4c54326a91e1602880268ed715046d4475d8a823d323adcafd001e28723acc4d31eee135237cc4b50df10b5685782d487d30fa467f83ef177d0fa61f483eb17851d5e3ab8d068e9f1d3c6814757996e09f466647559a0632d41438bf48b8f16942e38235860a08d23a7cccb04fa32d239fc27304d507de7818200821f02c40fb810e8233046460247358f660c7a27dc4fb13ed1c9e269845c804f009c03a434f88ee0d3c90b4125824a320a001c7350005046608c8bae8e470d3c888472187ca0f1a38ac111020902863008706805f00bc39390e4805f00bc0504707851a3fda37bc13d05320392379c5b71ead1b6e23e8d6e86c3284c5088361141d1a0e509836594220d9450f45c994260abc48945b5a20a287a298cfdf172e129c5ce409181222c7227dc91301e6286226dc97b065a283a239c5fb1b7a03a4138442b9b7a36aa1c0cbcf17b613645f243418a560d021abd1210a46156c8f24341832a06da010c02115a61b4c11e433f84e6350c35b919b0dc50a060bc8fbf239906d61188c8682ef1ac471d41358502311a010c3330041032e6439079188d02463128b148043032c5698091026a05dc0da802104e60d5c96791711f16025415b85270846343c40b826904720c6c81791f303b10c6e12d92190dc507663328d0c836b024409a80cb140a14c2048c0cb15a6024409a81b50636108c2b181d88637070470641d9804205dc139833f02ee149c01081b51c720d020dac0cb09b60082048c177026a032c18d8381036a200c4a88805125619e40ec80910a4e25c421185e50aae37ea0dac13502ee0e04065802114da06646fe837d1c2e41448fc81bf0856108c5698557018606d2215c37d03320eee2938ee28703032c5698357819614c219fc5271be63b9499f4177819626ea0b1c4bd084a4ac4739413582c6032e369831b0042032c09a8176836b059c705417780e60e041399330826b04d40078177159104d69478523026a003c0da8e7f24ba362c24883ba836b148c13980c31b162f64227833f058d04d60078909055a0d5a065c31b0042003c066852b0856157c2bb80bf092206d409a8a73152a059c2898665019635543058f08826b008418d80cd036a10ac295855f0aee003c23984c3093a04d2239c0bf04e603941c0800f08e6239424e85b488e709cc0728381001e275c5f9847322d619945fe82b9205e21a2239cb35075a2cca1c0c00f08e506d62af852b085615dc2488273001e438473f925d0702065427d8d1d043a424c0da45b58c662fea27dd0e10a564974007855f0aee124473f83bb018609cc15682b917dd11ce06180cb12d110ae2958273001e156c6c58491111210ac87088af243e496c1c081951c22466424e863301ce3edc0b68ebd1b7e11c665d8bfb04f63342215c42b04e6039429588890ab60ae45f390350b6a3642215c52b1b161244139800f1cfe49741dd82ad057212741e0c63319c10eee4b588b312cd0e0654b88b315250d5e73f925d13be20ec4f143418ac609cc5ec8c8b0d5a425a19fc6ad229d0c6e1c08b1c83b3065472f402183b24dbc199802083b300840078f8e8327003c914402180422ad207bc837203900860c9802101ee076496c842283db02ec5b141d9832603dc01081ed06362b4c58e833f0a4e45c433c81c115e21a541b891ad1ba615f43a787dd0e1e0d5c170874d0ab207641a080bb04ba0ac463682a1022a186c4ba433f9662149c80b8b75168a0ca45a58dd30e9e3bbc2be82b10e1e0b840c18c6d03b23e2408a9038863727d44ed869503820dc48d687dd0e9a0d0412e833f13861c441ab82e10ab20ac40ec8feb13d907b60c980f703da0c6c1bb86a90d42158c95e82e302b2066429382b10172041c6988d430cda1f0c239859d0a8e36cc1328efb1b3e08dc04182a10c0e36d42828d7f221218cc25c8410863714c456942e3856a09ba0f6c0f71375064e0b180f780421b4c590819301ee003c06681ed06360eec17187a90db50eee039894a85c70b8c0e0800f00e6256c4b491ad0d2a0dc42ac87dd0e9a0cfc1abd1ad0fba1c441708e2685c7066429581c1001e438430d88930ff6256c33c91ad0d2a0dc43ee87df0e9a1dd419f82e30b92259a18dc55f0382003c18d817716522ce433c8dd30aae3d6c38781df166e3adc05d908f16690c6e29581c1001e0c6c59486791ba63d6c3878b371d6e497459a431b878219e418d847109f50c6e0cc831b06ae46340e0800f077612fc8dc88250d0610ac75b870f1ba62b9a215c8d516d216742be842b1a8913ee0e0800f16ee1c845b34471801e14742f2923d15cd0f0629583c124ba19e40078b6b16e6374c3a787c90e1e0b8c46c8b78878319e40e0800f08e218947ad8fd910662d3427a87850f921c3c3f088d91e7e2d9c74885e505da1a421abc1c1001e2dac3908b7e8637003c7e08f5b16d107b611e8b21038207b418d83570332157c8cc852b0aee1aa400786a100e61fec3fe8969221237d44b384cf0bca46346988f590d6e2fdc6838efd086e33fa1abc6a1001e438430d8893185e1fec32f86790de6259c28e85e50d221dd427689d512d507b60e0831b02221a840cc852b0abe003c2bb81ed22122f64062835711ca46345bb8f5924a50d5e0888df5099d07b6590861b185e39fc92e8c870cda) (ReplayFast.packedGroup 6 0x1ac61785f104ca098c0a582c90432434c340804b001e22e45a8843b017e4c3c859883d0d0a18ac719443b801e22e480981611f360acc8308b4f1fc20962183d2bf060e316a03bc7cd00ed07ee3b681fa8513365c14443d3a30e42747a343d18aa63e6c1d684a50d820f441e9815d087619843318f9090171dcc3b3838507cd1ebe007832d16a11dce02586f90ee6003c95047738df21d9c0d086871ea20e1c8be8d9f058a0684025800f020e2b9c46c88d1001208943388e8106011d9e02592e08df3012c06646f386f639da35dc1071d011a8e112830080971b4402541278a32087c0938d5300d2056c89492390601188e2ce853b8d461b0c30085f5053d144632f815b06010f9e464888d0be10f6e2888ea887ab003c939437582221be2087c05d021d068e0d192ec86cf3d243e442299d1237c2113c4590de5080684c8fc6838b0d9c0bc41c3803234ca0d4d1870f5d067e1be8e0683231e9c3d1870b0ebe1e846ae879f0a3612c42f281a907cd04a61148301007e0a72025c04b0251062e8e78169853a1abc239406d884620e470b865f0ed9012e3d387a10e22012c1398b8702d23db458182b1114a041c00282191e66068457981c700d905a608380050f4e1e8c3ba851b0cf206440b4818b03a21a8495e835906b60b2413182b11016067a0b4c7a70f421c443cf8e090f46146c2a98339038e1a5488e882312123cb443c887521a2187c310862302d2108c8648563108a056c56d8e75106a2b720c8c553020e00143d387a11aba146c10c8f33034245bc158821f017234c48e791370b060c4c21188391d36197c16292ab23dd05a63d387a10e22154c0b088390cc619843b38d4d0ee501b605c8d31239e44dc05d85830ea20c4c211404b8f4e1e843888553170e012c55b88f915e60864581404b800a1e9c3d586ff0f461c2c3d087110f3e382428d81e5001e012c0b4818b03a21a841ad8fe9261e108c1968161154e24d443c887501860ab425b8751193e04b429d81c3038a061c036837482d3146c2a98339223a0644484404b820e00143d387ab0dfe1e843888219034245bc0b48aa9126e030c15684b7193e04b4075807104022ba42a181bf07b61d446b2804b084505a62a9867922de1e9c3d087110f3e38243d1851b038e1a5441186bb0c3e02e41ea8169014a089c55780c5200e1d440ad91d90845089e385875f0aca243c97d85e500e22114722842282d3071c0838553125e2e640b481dd127a19c40ad8853044e3b0a200c93f014a2ac21eac4ab096e12c449e893f106a24ea094c005020e26f440785190cf204a415383d513422e1c48087190f461dd420089ad21b226bc0e886a1033e0d641ad82c904c6202e4058039004601540fb480b843e47bc443865f201e1a4401b8ef6880319e45c38901043e1c643d187750f3e382425b8519101e041c00282191e66068405c89af1a62071c34a900f0d7602ec31f900b08021a421eac2ad170e2402094c9bd07aa2e1c48084b70e321eac3d286ff0f8204a44d690d9135e074435082b1043e067c48380690c4a429c4db930d136904a633c8b8712021c643d586ff0f3e382425b880f020e001410c8f33034226bc0e3869510461aec4db861f0562087c05c8d31201e44dc05d8129025a402c075806902b64a5412d91ef07ae3eb21eac519000a26845c38901014a0f5440589ae833f0de410f82b1033d243e55888351559067e8028737033d242649b8e4f1269241e327864d0bbe182412d8f350549067e0cf8e7c87ab154c06184b707a91e5663f830718ad0f9e0b085150f2a0f9c0d64903832a3b7a47fcb57001e28da10ec195043a3cec0d948e580f6042402f88e491f3287c7ea894491df2a6c0078a0091cf150c73848e5a2de4be419048e19c220c8c73048dd86fa022470348d99bae008a0b4c82702d123464688a12904f071c41348d589622bd2468c1c70f4e1e84388918915f5031e2a880c707a9233e0ad81751f42060421148cb81fe29ac28381fe908b12d403887750ebe1c2c42247b991c206ac3dc8de0908b3d3c422481b9036108a3c8c00f15b11dde3c885390eed206653e8818917f179424d899a9177003c50848af801e2832455c00f143522a6549800f13f522864b3800f1235226628e8e7a912b14ac7d5489393e61182448c07313310af62f282bc911f18cc5db487b8b06419224ec49d15fd206640c8a9d16b1206640c887a911b3c9c82c488b9fd2152a444c4c9245d21ee5438a7e90ef003c9724365801e0d92434c00f142d21963df86509077285441d8a1890c70dac4fb4849801e285241fc4ab12d11bde22a86f68a6316b47b385cb192a21321f4c3e90a6120de0b78740905b305c13d8c10822f045c5d24815902a20fa1d9cc810766311a40bccc9186e136466945319a022f041f68cfc823b2e442984117977609ec5dc4115823a045408b4815801e237208ec11d1795045e60c811719b5200e2fd880306f504765f7811d17e920360089002824711dc455411582460454610426b86ee09aa402c0ab1cb9200e35089b28fff1c1463140e5a16a34dc07247fd996e2fdc13d8ccc8fd332c4663827b17e11f869968bd88f171e2c5d747c9800e4ce2136c27304d91f0e2848b8e8f6b0ed408647a981560a44800479d865a270a08cc11918d91e4e1f284d48f1f24e400789128f17)) (q (ReplayFast.packedGroup 6 0x35747478ac881c306f402581c71d1204ac07041018ff6127c0ee810112d6040c6a540e1809603840ca91748203124425b849f03ba20944b580230202352a0eec4b7107d06f6025880101c303840ad81bd0aa6146400780b31e4615ac3d0871108d506f602580950e6207740ca81bd0566087c11141bd83621a6c025819501c205d405f816b02e2056c28c81c70166154c0078aab037a15ac3d087a50e2235743e081e303c2408405d865f0d1e426427f80950e6206547088af70aca29ac35b807b0c12008c32880fb2459077675383230e0503860258e89017e06c434d85530a32003c05981dd1e4615ac3d187750f4235743a9879f05ba071c19c81a70ace0b4c164865f2042391c0b282e10e3e2aac10f88550032002c0e680e10a7a106c359854a81c30e7c00786970d320bb42f085e50bc6234c2bf87630e4a10cc0628fa50f0613540708be885db0e7c348867d0cf622dc5a78337075e1d22170c553001e228466a89528593003c05981dd05910b4e02581b11db2154c28c800f01660774791856b0f4a1f0419c8195070e4c747998f510172187c16986b10cde0bcc1708ec515e90b861c382a7119a188c55583d30dc50b4e059800f059347bc55580a5127107767c5804a837b124423780ff03fe07e43658547091506ee2b3849108de262407f8425091606de6ca88ca836302cc970418184223aba095c15b025505364ff82a48257154c0ee81811c0902ce36880050096065405981ff01d60e74153814d00d204ac37e87a51ca505360258eeb037e012c0ca8553037606cc286815b1bc504ae25b812a816700140258dfd016606f4164814d036e06548288dd705a6240c0d88b7a829b05343f842d380960b240ca80b3037a37f482882d31ac206ec0d9852702fe001c02282e104ae24cc17385af20610b8611f85810b1a19d417389328593012c19181950166358404a82b71f161cc400282c885a3001c00981c4859307fc76a80450e6d06f60de826185621c220dec005009606540ff82c9009606f46fe8709049202cc8288855128a03ac02581952282108c0de8260859306f44a2804b032a1c241cd81ff01d60ac48a08423037a06cc130c16b02e24bc40258dfd032a24dc3f5810713721002111d0050e6e096c8ea8251047607e490c876c837b012c2a980950379074631b8cec837b20040448323032a38448a084230a1e06cc0ad816b056e3ba40de8023256a03ec11d9319028e12442b587a11aba408432f876d2432115489480e6837b3a1c27f81951c2206cc33b8e40836f1fbc40387f7037a1fca0a6c8090fea06f43fc40b38da202ca066c19506fa37f482883bb093102ce066804b06fa38540ca80b323321a12066c04b032a0df40ff8e1520a245bc70b8dfd019a126402f814d1cda46640c9c10721ad05362a9804b019a05341be8e17037e108c69387a10e22064c0ad81db073a0ac40618aa4832706541be8dfd20a2375c8b781b7238a0b642cc8b7a829b01b449940cd809602cc049c19506fa2a640b88092816701b470b819506fa375c0ff905122de239408389b881273e7c88981b280db0df4828916f1bfa065440088dd11c2067c9a381bb0366011415b91c504b62e7c16c404b801e012c03680930d02012c6ff806d0126003c183409380960332036c2c900971b44049833301260cb4036804b158901b6049833301660df40e886a106b20b441ad8e0f01624af404981a1009602e40368265029a108c56a87a70f42357428a83ab1072197c0838d310b3a19e40c882230b8217a4565414d903a158c69890c10b3901b60498fe90e864c3c03640b3829a024c02580b30326389413087a70f421c443cf8e090f46146c2a98ac7038e1a5441181db200e3cb433180bb159a187c2b2861b106a1094232900f159621146c94261896e1e9c3d087530f3e38243d1851b02b6058421185630eea2b1c34a8679108a3cb456585251baa13a42758acd0756197c062843d0c6e1a420c9c7a70f421c442a98fd5158d05360a6804b1265024e368809300964252049c9bd0df212dc13081d106f2383c07581931ca61e846ae8e8f0846158c350835b261e106c0a68e3d103a1d4c0588359059e068495e85530876040c73984770906008c4da80c5139e10fc15386090c8a02e404986b71a723442130c6d1135e1b042b18193038e05342a985670df2447c13089ef1ca61e843d187111faa389c0ef89a902b602ec30d8dd51e0227ac1d584b305da4332130c6f90d2a064c0e3911f0aa6029438c879f0f421d2c70487111c4e077c05e88231e5a1884170834304c21cec1d1853c8df3053448046c183261a166af8422894b059c38b414d894a0ccc0a680cc894b012c11e814d8da20532164c04b0479064e02589aa829b1294164814d0096064a340c32715b112966ff804b029a0b240078ac9060f1ec457342c9801e26c40a6c14d0096129416480b3060e1ec41938ad6829b012c252814d059307441bc904d18661ce494b82c8829b012c0a684a5809637fc867930501d6129405987a70f3e0e94331caed0f622b3a252d0cf01d64c142a989bd087726dc24f83a522050c1e562911d158d0b269b08c328097202c02585670ee6074437c86a104321d9c1c290d300d630bc3d784ab059236e43c888c9208e0c1a164c6f9065a202c3b986f903a21a848098767070a) (ReplayFast.packedGroup 6 0x15b425b81611322056c3d586ff01860ab4924812c824f1a448ce8a4882371c7492092fa81df108c0b0815b0aa6143c013806b0da215b43d08d5d032203bc617865f1c8e0eac02585530ada26443d1877502e219f43488de10bbe272453240ef82c205740b2815b0a1e012c52d84b70096154c2b6879f13221e943e087ab0dfe030c15680a5025a01a47c08a6f01d6211c42580ef14d210946a5811b0bca299205ecfcb174101ae01384230a1e154c2b687a11aba02f40e0806b0f2e137c26e90070cbe02ec06183ab024e02ec5758f931551049e70986d116223e4c55b406b8846009c05e81270da201ac579815d02b6143c2a9856d0f421c440e080c10f3e0b7435c8f2f036204a455491ef248e0c92094c87d1102069c2a9800f0186029407880ed0db21d1c19b4127817a01ac01384230a1e154c2b6879f1b0e3dbc3d087111faa384c368879b02b6108c28785530ada1e846ae8ae5024e2c448f792470cbe15545844127956e056c287861b1eda47bc1589247239e3a6c7f891d501aa0b14041906a817b07b42a984230a1e009c2b6804b0da2049c3cb8a610aa61e846ae850f09ba169c1d5839f0cbe1c443cf8e090096071c0ed9007017602f47c98aa110ae198434a88230a7a1c047964127809629840f686d102b6012c094812714dd06ee2f281ba824f009c25b81c70846143c2a9856d0f561bfc3d187750f3e3824088804b0ace1a54411867914ce14f47968a69018a106c30f91a901d6049a094c6d10846143c2a9804b14de15b43cf8e090d2a208c7968a690c3e20d453292fb0cbe47ba077c04f1c121e0483980ef00ed01ae0f5806b041247bc01691250562087c01c8129073a36ec12842098846143c2a980270ada07ac01881ed8846143c2a980270ada1e84388804b14b63f5453041eb8da2012c04f899083c32b1c7098ad483bb17841d041bd8096445a0d8d01b15e5027e4de8e13135d00c63d1870b0f421c443cf8d87038205840c28f1322961d42013c4231abe009c0188932804f027c211913d004e108c04f80310a1e1b440704027940a009a070cad50193257c562409f80621a140a740318062027c3688944813f00c401384230a1e154c0f08d2712be1e846ae8191126901ee112808f01920402018c031004e108c287807b1a4e1e7c6c3809f0382038204fc027006206f4211807b1a4e1e7c6c381c1013e2e54692409f88460b7419c86d113a6230c462809e83230b0c0d8407b85824d6a018c0270846143c03d81c11a4e1e7c6c3803101c33e2c9ad815b06be137c0f681ea806306f421182dd0672143c4af887510f226b40188679032101ee01381bd0846012c2a981dd057e297c33f807b012a0adc774407b81121ae404a8f8b056e4d6c0ad835f00f6143c0708a65010a008c7bc885914d212440e5c625204d038628784b11f36409c533862514d203e40e5407b802e163c03d80e109824d720eec027037a012c4c8832d02e106f6211850f0aa60b0c69387a11aba06c674d81072345061e19e830082e3012c52f40278da2009a04fc09f0061053e0258a5c804f108c0d880271abe2b1a013c1b1004e2bca018cd270f461c2c3d08d5d0e221e7c6c381c10a1e058441c81851e261d4428a832d0061027e41c868d0321009e0d88171004e027c211850f12be24dc9678ad6813f108c693879f0f461d7c3d08d5d0aa624dc33c8e090f022ba497d846d01ee197c0c08089020e2bb45758565097a109407e8f9713e605ac7c54027884606c40b882dd037a0f9401340318cc206b40c3809f00624872013cd270f3e143c4af87a30e161e846ae87111b0e07044d7887d1102058441c81851e261d4428a8661035a061c04f8027006300c4375870d0dae08240a741bd884606c433c89af03222ba20b8c1710363108c0de81b11c26129456a41b18362012c0ee8a7b125a059c1948f07150a12c49678a9e83bb06c40ee804b124a012c967902b1e421f746ae8e8f14b90776025855314ca4bec3328a5c836306c46938e130f421f6495941bd837a07741118e131289088e4678f8a83bb07740258a6e83bb06f421181dd03c3012c49241dd8a1e078433c804b0aa640ac0ee8f2120ba14b404b8e6525021f74248850702b614da0f0d2cf03bb012c33c86950aa629945ca90c6837b06f42118ffb1c2626f20dec4231a4e1e84388804b104e26420d8c04b094a29720b8c04b14c104ae0258990814b12dc7fc404b809606c476980a4820305c435140e18b1e16543178ece814b003c0598ae70a32071c059804b0aa6003c09581bd03ba0784080856b0f421c4405280e10446447c6514223816606f40ee800f014a0ca44a940e18aa63a7c6ea40a58aa61464007804b016604ac0de81e1020215ac3d187750f421c440ee80e1038e06544a58b1f014a19f4555809b04462cd4803815b1ac5088e00788ad0a5a071c6ea83b51c5e1df40ad816d0cbe076c348861b0455078607080b3001e078405f41dd837a04ac28c80b30096154c0078223017e04042b587a10e224b7c9234101896e07746ea877d02da0402111c0e10166003c0f0c4a5159106f60958801009506ee1e883da8257154c28c800f016604ac791856b0f42357438880e1009606545648e8f017e4b7c735412b8096025409580bf0a4e3dd2095c0e1001e02cc09581bb1fdd04ae059800f0f42))) (q (q (ReplayFast.packedGroup 6 0x1b4416987b113790b4e19989dc85631b4406182dd00620ad413791c684433a8c4de40c3823a009c0258031056a149c1ce86d1018607168b88392818700c403c86d1056a0e7408e80270a4e158c16e86a103221ac4052810f1f6e05b406191dd0542098c1a68ff30389030e0ad804b01760344061885f10c20712087c031056a0e7406d92c105424c640878f88823b00c411082b1023a00c415a839d06be25ec71a89f685630474368833313190476018822100620ac467d8079056a0e741af8f8b012a45c40ad85270846159c3328f0725ba047425592c114950ac613080310da20ad48d9426180620ad4137807905ba3e2c04a91ff011609840c8852702da4a7c7e6935d0b1e36cc66f81c501623cf2130c0311f16056c15a826f0116025416e84231c3e05fc80281d302aa3cf4148814909223c1a0fec79d164907762b0933e836325ec4fb8e3f141d0636018809905d9062615d82c5068a4604907416586ea05920c1c423004e349c3cf89f71c12361c50f8e01141d03b60598cfa814b41ec83182a4813f245c025895680df197c338881a80630984018806f0da629b2049c1a106fa375c0ff90510126385a018c2610061024e4728093137100c6018809f014a12dc03785190cf227dc2a98cc306be0ddc82e8a60814b01bc52f89f7004e0ca41968a5d1d122642018c06f0061027e369894300de2494059891280df0c8c052809f03060c0c36883950da62c74578889f113619e48ca8dd31dde15f44dd876909ea06240c680ed1bea2c1c25a85e5242648f419b806f0e89029604f86d31285027e368818303620b4c052851903fa3ce43cf87a11c121c4450882b10382009c2a9809f1d3e39b2052c6d105a6146479c87a10e22287c013855315e6330c1af8ea3014a26f20d8c6d10646251428c81e5064a1e7c7289089103e43ac84881b1123a246c24881290a9a186c0ee43259ba624da0eec1dd1dc10c8e1698182856319e48cf81e186be330a0c1c6d3064607845078ae30da20794661839306be0ac425b8519004e154c751862703062b944d68d61032231c456d41e18da20794661839306be0ac40c7867d03c207047e4871b1b0e1c446ae879f1ca62c7469e853306520cb456989bb043e3a2421185131f5e0d1c63d8e99053907860f08a1c86471b4c3688935128640444a240bd8b2a02f2183c76f0a223e6a176cfe122510b86215827085a70ac413742c992fa0cb451042c181062272115cbc90a4e008c897808f02e63e02113c30102aa0bea111c2f109d506c648c81b1124508261b88a1083df258c4bb890d232a24aa0f6cb81143107ae58e837314d907868088a1e83bb02148f68d4a837b474c17d41bb8c1217ca0d8c8fd232a24420c8c6a11836158c99f8de51a86089c0b8c04705110596256894282bb11344f2414f864e297a00ec01d0022002400c80e0825b12c450a411d8922499c08e4129893e12dc48f4127a0e236b4837411b8f3222c2077c6430c8e3372070d2bd1b91030e28c84de818311742e2845e817b160c2c5853a814b4b7c736407b8ac2154c03d406b8a4a37541da8e2f098e056c035407b9f4212c42f285190f7101ae0d682f500d2390a018c6d114dd009e36884230a1e154c2b687a11aba01ac7478ad5004e108c28785530ada1e84388806b017a07040608d5d1d1e1e7c070803100f61a843d1875f0ea61e046c38679106621b44d58871159e029456680c5200e06ec0ad92471595029628785530ada1e846ae8e8f0f461dd40528aa51836197c6f086911c8e2b2c2ef83ab0a5a1f1a052c565096e154c2b687a50f821e8c3ba80c3014a049c07585e51a962b2a05ec50f0aa615b43d08d5d1d1e053a03dc50f0aa615b43d08d5d00963a3c03bc1e114b901ae03b84230a1e009c2a9856d017a00c40e0811100d61b443d08d5d03221e8c3ba80ef02363fd433e8ab7137a3db458882b100f6401c582815b110d046e01381c1223e2b72077c4230a1e154c013806b0da215b405e879f00ee07046c380ef1fea063c33e8ab71e1e3f6461780eb162e197c6a58de1161103be2b284230a1e159c2a98027022201ac2b687a11aba064405e879f00ee12dc0e08711154e30bc30d865f1c8e0eac6a880bb17ae118423284b9083607bc56f4077804e108c28785530ada1e8405e806b0da235740c8850f0186137c0ae8553014a03b407880f301d615b43d586ff096e0ab409681c10f421c4406080310f4a1f043a987a301de01dc7fa818f0cfa228c4538b1109fa1b64418860b1b8e077203bcadd10f221d43058dc700ed03be15684b70ada1e943e087a30eea1a842b280ef1fea063c33e88a3114e13f409386d90bc217941d040ef8aca2b9456f811b1a962b6a05ec027096e108c2a9850f0ada1e846ae80bd0f2e197c025811100d606443a986a101de06f46178171065a26445c9821f056205343048a670aa63f6a077c7970cbe154c287856d0f42357426e87530e22012c06181db0a72488c533855301860294287856d0f561bfc25b82ad025a013c01587a50f821e8c3ba856502e21adc196867d0c12049c38e93350b3d02f6025806b0846143c2a980270ada1e846ae819102c22644077815b025205c433e8165037a087c15880bc82cb154c02584b702b604442b38a6509aa378432f84d906023dec67e41298aa6012c01384230a1e) (ReplayFast.packedGroup 6 0x5c2036c56303324662035c23923ad00c604980a5004e00c415b806d00d6005c2b1807b019a19c42b18c6d036a318c357827504ee311c5ec82250dd2470469092831b8901ee636807b06f61ffa018c0a500da01ac0598031018e0d7c2a98f95135e3a8c53040c780d6024c052802700da02cc2b18017073a031c33880cd0192090418c8467044503260648300819b461c37940c9883e1f8435790a0818f158c06380c91c761ac403dc1a9036900c605280270a4e3a242b18199233201ac036809301663eac03d839d048a00c203dc027002e08a4744839b018e05dc03d40c79bbe2b1a059c6d100da02942a9809300d6394c3d08711016624b47ea8a908167024c05286d11ca61e8438889450382154c93b40a58da2287c0358a110d2a01b40358679014a02cc036810f13ed02ce93092cf0846153c0a790c714290296489806d014a1e7c6e989f6814b146479c409380da005c368806b1406296c8938ab680db03b41be81a10166005c70a81ff01d601b4052897b1406244c28d84b71a460ab465e80c70f3e1e9464f8071142e0e943e080bb03da2852036cdf50da201b40598093096e12c448d4093820e033421186d100da0df482881a11bae45bc0598b7b0126056c7838a0c819b06848a080cc821f46544bd40e58ac640d437180d30d621abc22483f52381029615b8a9880d728140354079804e2832035c6d106ee01ac1618e1d002e1f6c5da86ab22a20e9c95e91e1073a197c12082f902b61e5c8d8842280d70ddc00b80a504de01e403582410632119c6cc817d1b024b5203cc079141901ae05280791bfe1a841bb80170ace0ba471d817d11ae23042728f3b0d621acc035810517da3fa46c6930f08ca0d445418c0f096e244a052cdfd00f20ddc1ce811b141a0294124824108ce3eaa052c1990d420ba471d815b0cbe1acc3cb84230a4e05648cc80a4818730b42114079804e0ddc00b8567018601e41ce8aa500d603266cc824108cd01ae0358e3b0d621a842b1812705d20a0401f82e909ca135c06483e50765032678084d502ca320a03cc0270d52158c3508377257a012c2b380c3002e0e7408d80c90a0614948e284670172090403c841f01ca34dc40184d502ca42c2064c5630d42366409386b1058e032a052c37722de005c16080a48187009c2b180170d420ddc8b781590a4e066402591990582046c052cdb300460d6c13389b280f72f9c6d886e280f30d4444540779f761b8a037c5b31b0501ae71d84e105d100c60cc8deb0631005e03c8031056a030c54c86d1002e01ec369806b1d0a02940648031056a2a6403b86d300d6267442d8a8f10ba071c34a8f210fba1d346ae810f00de4492064c0c90149043e10f91df0311029636880a48193005c369806b019201e601882b5018601ec03c839d043e025467a91d506164492064d3011375030e01882b50da20e743d6801780620ad4137807b002e158c3388c2f234a05bc0c086a100620ad41ce8439043e44941a38349053a3fcc06891812166418411d8250811707ac5714017802e00c415a839d00f63ac408786a10da610e410f808b005a1acc33786b1053e09941a683471fe63dcc220818d140e42f4297906d2402094a00bc07b00620ad400b40a58da601ac58e407b80d61b440108077a2ae01ae064855300620ad408e8a99014a01ac0f080771f2a298203bc1e100d60294064812b1c2638d44d7406b80620ad406180a5023a1b4454c80c9004e01dc33881810ac6394c3cf874b00d601ec5488861038e477c10f90c9224a3a0415d80d1239e0a7412e83450d2611ca03dc06b01921b44095822080d7032401882b5023a2a6436880c3014a009c03b86710302158c035886123be087c8648e8101a2062a035c0c900620ad408e8a990da204ac06180a500ee26f47298031056a1e8c385875f0f421c4401385630da201ac8ec815b21da02ec8e7821f02d101ae0c2835f0a3201ac03d8b0882570324013803124c20472064c19119f604ac01882b5023a2a6428c80a5019227e479087e31c52422451689fc8193064467d812b019200c428c80a51c6a25fc6e9879f211228b44c2419199f600c415a811d153202940a7c209220227e2064c031056a047454c86d1014a01e41ce835f02563a242118a1f0cf2153c28c80c913f20ac44fd40c9945a032208ec031056a0e7400280310da20ad41ce80a5072503262a7851901921e7c3d087a31c1235743af91ad147603dc51e40c98ad2422452540a580620ad413780c9023a009c3388c2f0ac646940ad810f014a40244c8832d14bd0326061811d029e043c28c80c914b9053e36880a5160626f208ec031056a09bc08e412b8186283208eccfb021e02940d8410f86de00c2052c6d1018600c415a8dfd05c60e7403c811d004e154c2b18e890a4e06447e6865f0d62199c08780a51f6e05b468f82630256053c28c80c8829f213c428802282572cfc5938de0823b00c415a82e30186283400bc21f012a047400b9004823b00c403c82b5073a10e410f809523fe475412d8251037a174469840c3829e071408e80c3009604ac3d88a608187030c0a781c5023a384c6a7414f80620ad4137811d018607140258261029e2642130d011066626b20e2c11d004e00c40258261056a0e7429380c30d720712158c4b120b9098e0ea82631e79030e15880c3023a)) (q (ReplayFast.packedGroup 6 0x41c429423b820e47a211bc107236d08ae08391808453041c3d941e3820e3e8a0ecc1071e8107560838db28397041c20c41a9820e3f820c7c1071fa505de0838ec282c7041c72c412d820e2102048c1071ad102260838d3680fb041c6984023820e1672008c10702ee00447448423056e005c09380230da21b4c1ce809516da3e2c0ad8ee900fa009c00287ad14da2c74578851303324b3c0e091ad1a7e2c1c3ee82390616179438888f3237e078c761865f10a62c3a03ec2b700461b44369839d03aa1eb2011c1071bfa05dc04a82b71dd2005c36980110da21a840448e8926b62d0c211835f004602147e6850d00fa3d142b281630122287450f8a19207e153c09681ca8123009c5368b1d15c62c1c58a9017031e1f5a03ec1071f9a1434042817700223a2421182b71f1605ac04a8ee90112005c3698149027e1244075873701f2017c81784cd04b215942ef86b70c1201f401380910c9629b458e8ae3160e2c543dd818f0cf2396a03eca1d143e4bc450c4023820e3e2c0bb801102d62d0c0448095056e3ba45c58db300460bc479e80ab00f905de16e81a9056e0e7416e80951f16005c0bb8127259e08e493083771a1e0764134831a83b3005c81782dd1ada47cc09381d9084506a615b81a88447041c4494077802e01dc09342218a0e140c76e420985ba00820f8cd8d029d07b654a800f13f907ae00b841f024d07862378b7d09362e220eac0311439074682c854b03e234ba0e2c519211101f603e813e831b06340dec00f105106360c688848363083c10591dd206a049a0c8c29f0dc6049a0c6c18d10de0e6c00b8127041e082c371820b042206c20c6c18d041e08441aa887e831b21bc00b8127041e082c108818d032232bc13e8ccf03631ac41734191831a21bc107821106aa082c19d82ea831b21bc107820b0422331416f8ca6831330bc09340ed8a82416a03ec107041e3ffa03cc23d14190046008809501da00c40c44011820e01e4350818d01da0e6c95e835b03aa074c7308a0d002206cc37080268023005403e8011036501e6076807900622834153804b158e237c47b407980f2149c0c6819101d906a604a81899dd206220c8c563002e049c6cc903520c61b8c506804b0d5e0394374407980f203b20c6c0ed0062083c0c4c017056e3e2c04a801102ee0624802418b8af647ac32d86b681db2b4c2af86d30a561b3c87085771af2124426180ed001e28ac5128a291f0a289a0c4d1ab20ad0046083801105a105de12c90db04a105c61bc8c3c82d325bc0b2c2a1024d05661188c8718c61c14636414f85462fb4093412b94c22bcc1b58ae6824f280c0938a0302562c8400791a1155504ae501800f155600c455a412780962ad2049c2a70126029208ec279199a1a3c669411b87fe102c28540618d0e06648be8060819b003c44240619bea0182036cb83001e2952032c49f09562c2a030c527179201ec367869b0da201b47448563225e06647ac806107be3ecc032811d0d9611e423f854b1bba03340ab811a819b1a6c2b1854b1d1205b49419183016a363c8f5933f0b0a1f542b18463077e03341148127001e04ac0a784b1147622a450483630fd1053e0078a011416482c3f4412ba16234042f28a08824f2aac85888d515f9047603081991792149c897806d00f60f7c032811d0d36158c736816d00461f9c8c1842d0a9602d4093933f1cde158c5e4807b00c20664293912f00da0f7c032811d1cda05b401191830d3610b42a580b50d6e049e33686670d6210bc2ce411d80da149c89783df1f661a6c03d85631792121423d84810b0e435c0578c531bca23d47db86670d624b042ce82690c0d019698e83871b4a3592030c07b0a4e44bc0cc83e300c201941c381fe8237363c6f240658236149c897807b07c60044343861317921a6c2b181d7261e019421885fd0a4e44bc03d83e300221a6c343861303ae4c3c2b180650862199c99f84450d6d0196343852700f6066403286131d12164c16c831e82371a1c0cc917d0ac605641c18321104208dc115410f8ac64842076cb33167a22cc59b407b80f6149c0cc8ee68173012c506407b8d1216340cc8e89047202e418f807b1a3e39b203dc1991d1216343448239063e01ec076808300da39b48f58fb30da903b62938faa80f701ec0768249112903b603685810a4e066437d80ed021e03343448d7707c208e418f80b90b1a3a2408d811d23d60d04367838e823b1a240cc8239063e02e42c8858f02b20d1c97782a28237133c6c5410f81da0ae403d40ed80f61a242c7858d00da06642938e8905660adc11c80b920fe4abc18f91eb1dda2eb436a40cd8ac61ac430d83c7267d031e069842911d101ee0cc852700f608a42ec902304a501ee344858d0332149c744856300f6031c6a18de523d6176418f40c78a4e0664344850b07c2176481185910b1e16347448563063e096404a80c7019a05b48f592ef0d424422066c1990a4e1a2428583e11dce16442c7806d0ac613a47db844725de055c84640c980961d6a063c52703321764344831f017201ec2c6858b1d120a841a3825f04e102ce0598ce919de18e467840b38166190c31e8cf28167074467540a59a2219043238d18812718fc3248d1480f7186c03681990a4e158c03d82950d624cfc77387ca80f71ac430d81990a4e158c6f2933f1dce) (ReplayFast.packedGroup 6 0xe6c11281e305e22af450381d50729078e1cd801703c6089428187a904920e84120820b0da2159426b915b06a207541fa848105fa162c1718f9d0caa14344718e228a23135c1fa450d87361e543c593631209140e00b87a90aca0e84240846289fb04a449044fb990e13ec2d28c57191216a460244fb9752314461f8c4b21e6168c39744f589fe140c033427fa64209fa274c82d1795139699080df08b61abc69044e1801209b226cc3a1074a03a413444cf915e288a200c5fb07450a4e235800905250dde2008377019502e6114850a80f301e49b784cf01722972267c6d115aa40440188ac483b3160c0ec402f84f600ba189c69b062512f608884fa88c30e7c509445fa18a064201ac03524f10aee10782ba84d709ac00b445d9d6206321d1c26d002d0a7681a829c830306040c64201a526080219fc33f0745106e00b86d4854b2f9c15243e782f60bfa1bdc2f106f50e9e1d0836b18a50e7e0078863143d0e2e039897886df2f145de8283177104d6636813517b10d7633587e4867b055c17e43278646118216fc3a10a950aee2e582ba85b31464347915f21110b5e1c283e6824f0b0c09342238776050a0ffc4ab095e25b20f0c1e11712128c4b641e1896e127c4b541a383c2003c0d1416d82da413a07ec00f131903b65b7800f147d03ae2d9824b074e05a2052c0ed00d61b2c16f82d70be21b14111804b0aca02941cf835d03fe03ac1c9800b05b23e2c07e41ff80d61b2c16f822300960c9c0ff40fd9ea203f2193c195034203f216bc36f06e20b5c0a542df80d61b2c10582251025059667c8cc704f2335a076c2b301d903f64df898114460c9c51740ed814a0d74076832300d61a6c2b280db01fa0592076c06b0d360e14076818885af383c73e8d3b0a0e0b5c535835c844701ac0fac6cf0eb503f631a8dbd039e152a075d0ef01d503b6035814b05e637b2075c0fb04160b7c4099051009205a409b8222814b109425e80fd00d6159434d930d039e117a035cb870aca01ac00380090082012401d8e2d014a1b542b384c921c203b444484d908be050430482a7083603ac3198225049607d40078209244e127465041f5867a0e2c24d81f48717260c1998a24867b261c1998a2883eb3c5c3c087bb0c59068e0d18a590936293a0d1c4b1093e2932059d0bb0ae102962b280a480d7159403580a59af21b52035c0b30daa02942b2820b099215dc870881309fe140c70884cf01da1ac4357806b0a96117c8ae81f500fe068c1c5406b8726140c70885010416204c2a381f901f6413c1d0865d0112117419e8f3d00d60e2a22ec77f1dfe0e2a076c4cf099215942bb85030416118422e80ed05ee151c20c834d05e607e477a80fb053d133e19184ce8167364c052d28f0da9024e05980930c8a02920ecc58b084e076222fd0490416413c14f845e89b315142a0804108bf012422f431b9bde391a139c27306350bae13982ea85c709cc17141279ee6049a0f8c27303e1135e1398ec689ab09cc99b410f821e049a267cecd024d12e66bd8126817b02f40934107820e049a256cff1024d05360a6812682bb0574093401d803a049a070c0e1024d005e00b812685130a2409344a5a552049a1f3c27307cd0876139821c893309cc298448584e63a4a241c2730f911206139880284d709cc135447f84e6201223dc2731e7511e61398722805b00b40934477a102049a07ac0f5024d11ce8f7812685470a8c093446fa192049a100c201024d11b6892812688d709cc3a1444184e61ba221ec2731c5510ee1398e8c86cf09cc1b3443984e63d12218c27311d510be13988fa885709cc850441984e616f2200c2731ad90fd613989b2825f09cc09743e184e634720e1c27303850f7e139853487b709cc8e443d384e644421e8c27311b50efe67a8126877709cc6e643b384e63d9a1d7c2731be50ea67c98126874f09cc7f143a584e6461a1d1d29d024d0e861398fe8873f09cc82a439584e640521c9c2731f310dee13991f286ef09cc1bd437584e640ea1b9c2731ec908ee11d8126845708ac093437184e642721b7c2731e4d0dae1398d8c86b709cc7da435984e63d8a1a6c273205d0d161398dca868709cc396434184e635aa03ec07d024d0cee3088126845b09cc11642918522049a14bc297024d0a6614c812681bb0374093428f851e049a146c28d024d035606a8126843f087c093426984e609a2073c27301cd0a961528126866f185c093429d853a049a159c2b3024d0346068812681af035c09343259836049a191c61b024d036e06d812686430bcc17882768637152405490a11d2606ca189cf47070e06546ff905103fe03fc1ae82d91bb90c0e97f904e85ef157c35b42eb85ee350208ec2eb1a1a047499342ed9fce06d213bce7922f60e0413b8c3709b23322175c6bf1a1905c6350817085c71a842b286b708ca366c5cd42df81b2204a001cda700050b4e00b82c7024d0b466818cb50506336a10dd10d04350b1e6438c47050631b215dc6010045041e08392ee8573041c84340e1820e038215ac1070e690ac6083931a83ef041c0fb42a3820e0c4a150c107075108060838200853f041c4f94295820e4182140c1071f9d03e608380f884fb041c78c426f820e490a132c1071e05098e0838d2a84c3041c845425f820e4b4212ec10717f1094e083886a847b)))) (q (q (q (ReplayFast.packedGroup 6 0xa145ec40119ef639fc6c940058062055c013800500820844054904f002e06fc01d86b106f6116c8e0829b0176108c24186d30022011402a86d1030626ec50e87510e1e361c5368185011607a202ac26100d501160ab82c3033e075a018c005002e009c2dc8274800b01dc35780270da21ad4369801706f600ec35880b1008a0e4c071800505860b14018837d00aa113422280e503ae02bc0a2811503dd015602a801681c7005c35a86af068e0f6a022c00908020112002c6b5002e009c01d86b1016201141c9800500ab01540978422800b005c01380b100761ac435a804507261b441af86af0da6113422281570692039400281d7015e038a072ce4922da364a071c145022a24045b881ef1d460cb4494407781620e7202ac5610941009e01386b101620b4a013c0770076009c2b080b1002e1c2407285fb073a08fc1a3865b07b5009e07486d300ee02c402a839d01c61714072837d04d6009c16692ab0601009e0fe8027059109ae1bc837d05a908fe1ce834704d60b52074c077007603a422d805481d302c400b823f053a03a41a983a481d301dc074823f80ee00ec11f80110162005c2a1834504e60a721a2c5490a860d441ed42df85de30e203bc0b1032201dc1a88353054a02ac00b8121007e11ec1a28011138a158416f4077816201da0b6c16d0a4e0b021d6c01320be066a1d3c9810096279a0b9cafd0096284a0b6c17302d90e6e47784ab03d90cce198833313010e5602c831e86ef02fc50d4375817e28d213bc49704ed04a6094800f03c10da605a8d7c80f719b4333807b00450d6632f8472869703142ac8ea5203a0eb43bb433d8422003400f83e68643334c13d8bfc863b0d7c361836c861f0ab415589388317350c0c543098416083c0c842eb9e6601f215bc6b1054909de2ac80c520ce0edc0ad877906d1096630085f5032108b6041904e840f02c441541eb860a081a0c9cc3704f630d209ac4ab096e2472097c321053903e6090822702aa017e173807880ab02c402a403b802e00ec861812f016204d202ac135002d00ee36981eb002e10c41ba8373025e02c414e85b90d6a1ac401183b30bf20adc9928055008a017c01d4045853a005c83e8049008a09dc211405f802e4c9414e822d00be03e40a4c15702a60bf207cc29d002e03e4211817b04ed03e607c82ea80bf438c75d813f04b2017c0c940f989fe149426680f9091d015600b812f06ea0dcc218829d0b7217dc011403b86ea0dcc218829d0b72008c0a2814900aa00ec11685f7032707540578193067a075a15bc0170162004499241eb81621c22097c017025e010407385b9015209d2097c5c5002e4c84008843d01621ad435786b1085e04ba0b8c1750a3d03960f586b10162005c0f5829d0d6a03940b886af085509d635a85f70c3a08fe3578dc482e30c040ac412fa3820a74955812e82430c0413f40e5816207ac07286b502e10396090935b05f602c414e803f002e07ac10e80e506960d246e240e5802202c414e803f138a005c0f580e5043b1ad40f1c6af08810486090807882e30a748e0812f853a005c21183cb22f6205c13a8c2a824302c400b82dd02b1038e16e82e71b8615ca06fc04701f102c615b80b081870ba403c40c18912122c1ee862e8163030409080c30736005c9908483084a037c05580a107a61c1c1a08485106a160c2c580b123da0e9c7be84530a0e14142a58351063a48242f5825681630f4c071905908a602c206fc0170242120c1f080c3047e029c8f6847b01be1bdc0b882e9190604bc018804b096e215448a412f802e048411f80a708f6120c8f6821d025e1b4c0f141718242005c241823f02e247b211fc0170186048406093210da2107c21286f709123b242ea8da281bf005c061841e81831b4431986d30242030c00b932109060f44219856501be0e8405583d30e0e17146b8848508f6350c2c5802500860ba406084d320d20f9482982f9058608fc27d40df8242005c99086d30186107c22a84590d62320c71d812901be00fc2778887004e25442518b4081bf1abc0908017264211242b280df0152152a171ce7f097644ac6c5830884ff15cc03c420585f601e20e8cf330259072e82882b90395048609086af0d6a030c074c0170fc20e84074846a8243005c06180ca81c70e841ef873906820742058c3a1041e0d64058933d044a34bc0038507090e23b2061c0c3002e038c0da40c381860904124824b056e005c1338c8517b22ebc62b843310ce01446408205089a1ccc64186ef07de0482133c04109c904a627e812909462962061c24b056e038c13386b10d6a1abc13f8045009241f4061427f802e4cac7988bde846308c41874267856e038c13f801683c74d8c4dd40e3856e005c12481e301c6430c120839b04ce0c642338fab05c60ddc187890b17c10dde02282f11b5d0b8e00b82670062078c36982938c162c3a133c1e301c6430c1208c8717b20e6c00b860b0f2a255451841e38da60adc00b81e30ac2136400b824b04ce0dac149426784ce1442149c01708d608f66438c850c6e3222112cd2f0e7209920f1c01703c609240d9834d0aca135c24086b683c7005c1cd87a9049209040f1826906ee0d6455e822506321432112c26900321cfc2c9858b074a082c16d82f30479078e00b87a90742078c14983af0aca11920f1c0170416) (ReplayFast.packedGroup 6 0x19c026845508b20364069809d00f638bc209809701020cf4827407b800600a404286150d621abc026809d00f600cc22a80a31906029c14f83670345027604e8274814f205403984b11151028e22a8c83034606dc5594083839a09d203dc04d010a112422a86af0d6200a400185650a9602740cc888680cf021435880330052000c04180670b9648644268499044e0604180842507ae42b406f8e2c80cf021435786b10066183c014800300ce486441a818105f6022412980a30596029c03d86cf1002030e3ad804b09b5028e263861501a6028c13a40678b9e16442c680850106091c35786b10066183c01485650352093c1138301009a116414f80070262049403384e703d1028e35880d903021abc04e84591c5e028c9558886813b054c04e40a384be05ac04ec1c305fd00ce001882b1e1500a60198079000a00a404e856721c20824199403380f20014001856501461ac4357803301860c3c65482df19c503368a786d4818710ac14e40a3832200ce0028032813b001401486d4810b107c00140298da200a2041cf0b000500a60148159000501ee1c4836d0fd101363f08002805300cc00181110fc2107c09c813d026211645d78c83188e301464086b10052013c2d583eb1c76086a019c82b0005005e1b290f8802717b41fb40038026000c1918433188e0b7400b872b0dca321c45e8c62802f085410b80331861005636786328027030c001c0030646053c009818d01ba01346e040038006004c191814f002a005c08380d501ba099403d81fd02f6062417d80e30ce60a8c7aa82d480f70394083401f817e155c1e640178646005436780030026053c06e82110b2e166c0c081fd0ce2065473f82e302aa07ba00ac0030026056c191814f01ba035406d80bb002e041432f86710cde19a417a841b02963d4400a810700f604a400f808301da2e3452381c70aae144c6ab8e9a8107012c6fc8a44803f007c19588fe80f7040c0c78f76803f1e5c1974015802a20540258797105d000e00b801f019a0c8c0a7801300f603740fe8003009b05fc06a816c806b0d7c1aa836c80070c8c0a780dd002607f403d8107002e036c00f80d50aca0b74337866905ea021487482c1010613fc11b80031b0a095c2eb817700461b5421380fb0e4d000e191804d002e053c06d80d5013a1d643f682571a72170c0518339006a000c6208bab18d231842e38c54806b32946288c7d18ba2edc2d282348007000c01a8c4f188a07ac61f4035806a085c64b40038e4a000c62b40a38aca1ab4085409d8f123be479e81e080f70c8c0a7801f0026027403d8491002e20540c6801502b6037406a80e902ea041432f8df90145041600b80cc81d3037400b81fd019b3c6c192409d803e005c40a80150646053c06d801301ba035406681fd02f638bc04e40cd831a00540ad81750302197c3cb80a3817e20ba03dc323003e005400b814f01b60354082881500f612c409484b71a96228203dc18d05ba083464d8c67189a302c5d880a318b5007e0098323029e03742b2801f031207f403d844f24b101ee1918ed1029e0374009801f031207f429586cf1cfe01ec84980e5020e1cc4191814f0026041c2c883e30b2e0bd433480dd03fa064400b81af0a16033434540e58a560b0203dc323029e159400981990886037400f818903fa1a84744930f031a07540418323029e0374009801f031207f435085651d1206341318b46803f04ac34e869f06461b3c00b838f029e064400980dd01aa15940cc844f003e08442bd90a5020e04b48a785c11b3e4aac1278b6c803f0c8c0a7856500260664227812b0d3e007c06e80e502aa06340bf8dc100f603a20cccd8b24b24aaa0aac3230d9e005c73f814f0322037406a819908d904ae191814f0026035494180dd0aca0c940fe861924b1007e191812a80270c8c009801f02571b3c17140a38052028a072c6cf002e081200fc323029e036c1d680130d9e005c0a981551e7a18cc1c785ef025628440728c928027054c0aa8f3d02a2007c0098323029e035406d841b0d360764192930d0c3208b487881dc83c30db41c481a3191d077600b8239002e1a6c11f81dd190605140f0423f871241d211cc39506da0e246038c65189231e42bc8c58845b004c1cc4205871a206463f41fd9e2205ea0f7c0150b2211741f1868b0a56142a0f4c15102f6098c0d78730833319c4066819908ba08a2066c2a703ba0c7c344826f019a20ec42141dd841a08e413741d7827611fa064c0c906c1074e15f822c837f175c46386db029d067e002878e830b0f948744183801e292a0a2c33100f104be58a8495161d0496098813909e9045617382048217145c08581d71ce503ee31484f281df09948ac40e982f207740bf40e5801e1272071c58d0b0a05dc19240b18a023ec200cc019074213641a081d30a95029e3198471093a003c2da408b899613241e34077817e0dd41958a4480ab199c3368022808b029c1ad80fb209d00ee0778d010c8a336a002c045000a171400b804501620b1c00280ab073a0e8c302820f1fce07642a18478800b01140588017036a00ec002845908aa31b47788c47190631dc6408077175e093402a40779906049401583eb00ee315c0288305239601d203bc24300ab192464240458162005c99180170162009c00b80318d6a1202013cc8718da)) (q (ReplayFast.packedGroup 6 0x1ad404480250082182415383af009209041258d970ce2149441b85f71af2016409b80af019d01660a0849107f6020c28487c300b20b040ea820903ea31fa041cdb700ce01cc6b981f303da08dc16c8c8a809f00c40128001076a000c125925301c900a62da800f042900962db80251b260f241e1800908d6000a012c0410b6e00a422684050dbe40a47bd8025188e000481b81170ffa0f942d0808317a20224088813709d21ac4027832105de086a041c11707ca00040c9827b01061ac4669408384f608cc39486ef243a305c09b82068053020c01484570d5e183c1fa80028107000412580828113081c00040838d624ca2014c0410b6e00041d9861d206e40a47bd85f921623e9c35880810ace1b3c2b98301004208fa000c09f000200a4020c04308b216dc1e5843b01ce02a4056843102ee4c3a01dc41501c900a6000809f01120a6c2dc804104161ad40148083175e320413a85490152110422a812519060fac07285e7044209f4732812d0075020e35a8083008a051c22a81e28113000404f85c51e150206032812e80df06dc0078a5880771ac404482fd059634d2014c02918d9000601d809f058e0104000835a8077000408c819e80530ab40cf4001990e00fc000819b0076172c0868c87007e00ec00080e500de025a000c03f0222321c184809f010203640cd803b0b9617a401480910aca05dc0668d7904c6019c363800104f2191c1688ccb083219a415d400187ca336c5de840900023364376876108690336040809f190e00fc01d80290612066c2e585e901220334033819d025203ac00782ab1316261c24f8cda81d7097c0ac40cd9cfe0202048c177044500a604f8c87007e020401d85e90336172c06980d90612069c0668e2f0686064407580a5048600a409682f1012200cc0b240cd813e321c01f819b068606441a680288103027c01f80cc8053321c04081ab005104a62e583090c520d0c1378128819b03346438293033603740328f7901ce0d0c020819081bb321c66d82d104f23f9c66540cd8abe35e2040cbbd04f22eea01fc03f190e06ec04f8343036900fe04f8c9d007e321c3058081026610f407380dd02f607f48c180cc8267131c15140dd8352039c05582308103027c02082c6807f027c0998c8706120204263852d087210f4305807303da065401f82a08103027c64380e505460374227808103760d0c14140dd85460394643809f01ba3f9c6cb828301010a8e04f806f0546064206ec191190e0b3404f409786de321c04b80dc80df31b4643863b04f20b540378cd085ab027c151c0ab10f609b2111c5650d6d027e0138223264501ae04f806a84470b5411182a308a21202151d0c30d6a0a8a16ac19f004e2e9c1dd932285a715941a086b6859b0d0c0dd42c980ce0b1634d86b6850709e43228ccc837706ec85f4205975e32141f68c8081032ef40408cdc806700cc10282b4827f04fc5d3819e833707e4323819a83f3336c31d8d04833718e46704195832a0b0204bc2d105060fac659408187da336202dc19b01a204ec01b822b04ca020402d81f9236a025a0b2c16505e20c6401a42c183360c0a15fd11901c900466c580108547120414e429f84e2053a148c3d701c903a6348860901d107fe2ef85e51caa03920f0c52901c907760ff81e1096e07720d4c985001e06a2142c86902fd09ce0c88139029d032619c845e800b00140644017800a005a066c005019900d6002803484d700141cd4261800a0cca12fc005074d094e002831c847f00142674239800a0e2a0f6c00503d908de00288ee814b001405241ff800a07fa11ac00509a901b6002806c845f0014230419d800a0672116c00511210856002849c84230014341420d800a3652104c00506d90816002822e80b3001402c41f5800a17fa0f7c005110907ae0028b7e83d3001459a41e1800a2e0a0eec00512d107660028a42838700144f141bf800a2d4a0dbc005171106a600289e0834700144f44199800a291a0c4c0051481060e002838e82ff001457b4173800a2bf20b6c005136105ae0028a6282b300144cc4155800a0e420a5c00515fd006600c829081bf12a406f412d82a64aaa095c00515f104a60758190824b0fa420980e48217026c07241079cfe0392082c3b706fd03b62128fa701c901ce00280728187087c12d40b3800a030a04fc6cf014e0014367875b01ca1794002800f01ca0cac2588335013e3fbc3d287c1141e25ec98e80ed0c3e1724327409f91560014072809f0d9e041c19c8105072e02cc762861f263a0322059c4b10a3a02ca082c105024a1a6c67b920510f6042c155810f02c63aac2f5410b99ae3a0c0854125801e0e1c943410b94723a2486f4107800a07d2082c5e501c9027e36780050eb6041c04f838501ca416446480ff20ee494a04fc005020a159c08380e5001e042c2f284b121aa17243d287c10656193c93a809e821703940828005001e172489187a50f822cec195861f263a283a083c8bb020b1b3c0534103800a22ec57340fb8d4a06fa076cea7062503a632f82f681cb21240028af481bf05841a540dd99b62ef41f58cd8814f00140b940a3800a2b6204ec005131212ac2588182812f00140d1407b800a1d6a033c0050da901360028a12806700141c44029990e30dc13c8c388007001404286150052000c01986b10d5e) (ReplayFast.packedGroup 6 0x160c6a1829e808300c40c68011007a000404c82b300fe3bf414480f9045500c60138011007a000401883c71dfa3c542c4810f0eda158c350804504e60acc252807f015609740204045a6222034170814e8063004401e80310ac6011485c4031802200f401887b7008b19bc0c382fa8063102c20380271cee1a6c2bb8066804f21cc9978525004e19c441b83ff080e00f4000833721720cec008840d21ce00c418681d1193200fc6bc8044807f15dc042403181321abc2928001066e0cec3388181106e442401f807d05b600c46c58084806319c40c088370e82000451c80870d76075407083690a960a74216824525ae17740b18030807f1494884819f0ce206043a0858d0cb236dc02b90330d76073c1b48d5b1de602cc3678049147200c610a8d130d1e345a013d32f007a000419b90b910e60044358852520e2017a008c03d0002082c7bd8d9707fe004410f9095047636dc11486b11d81006625782848023365c04c8d9700223dec12480190a4a00f42df90b90d5a4422008c03d0b7e42e487186b70d36004403340199b2e00f42df90b921c63dec105840d00321ab4338909502d214941b482291dce015430080928033149410580010d6e2aec0bb821f02f2054477390948003020c0188027007e02ac0008019090900fe0008031010606441268019007e04743568d21090900c601880832646171400c806b04ce000a035d3210033027400c81b4808b01dc7bc808080330274044801901063f9c1634019813a022404180d3058e027c00c84c700d6022c05040198142027c0418147013a0c2404480d90032011416380d301170b4c045834d26c6025a00cc09d01060b1c044803f0032028604e81b4813f0274041808901a60c2414a81b501060b1c01f8018813b022404f80d308d6027c044861501a6000404e800305360a54358814904e9027e0448001006e087204ec06d0875025e11c800f045902260418089004d022e01f84d70d6e0d347c54089810600fc2409322810700041038099057d01b6105820f0005012625184af0092003c0f5403f8a7e15942af803f00da020403b8e31006901b635a85630aca020c7bd803f0922157c0cf932100da039401382490496104a036c4b3095201b2042c19f03ba12bc007813500d9020e04186b5058d020e35a803f0abe159429f82070922020403b8fa71e3a3de409881f080ef039404e84a700d900fe01f80bb0d6a032c03b803f0d6a02ec01340778492000201fc565007e4c8435a8001027204ec06e403f8106081c04182a7007e157c2b185650a9a14fc03b8a45031206647f7860b0f421e943a987c1087e371c326841d01ca187c7d481d880ef01dc2af85630aca0a4c3058b0d0ac615942a6850f010a1ad4359815b07023dec065408580963fbc26f8d530f4207b429c875313e1020e35a8026807f159401f819f26420aa45f78207007f2f6401f813d190500fe5ec86b50aca020c168819103ae00fa041c56505d901de35a8be080eb0554161818280e7056c1ac4065897e039202dc163023501666b98066802f094c00b40538a5a0392024c4af09462942020c2a50276010402782a5058e036c841830900b60122027c1f91935010615282c701b6420c09d81910156035c18480411906012615282c701b600d2020c26501de2b4201ac07304d500ae04781d2804b153c7864001804a00040158041049600d2020c0010056013c0508049036a16b4020404f99122ebc0128001009e081c640802b000204c46028c8307d611a40728d4700a32864007812a809f00ac11a8000809300940158001006b08d4092402b805600c401a402b97b200ac996404180060eca01ac0cb0057009400080890056092c092402b89220004153821300921824027828b0e7a1ef45d7803517d601440128bf30056044409b8bcb00822fdc1f680750dd6369c029864c809f00045d78035009e092c0128001024a081c0888137183e308c7948c14809f2ebc01a8041009e315c08985db1909013e012820480932ebc01a8025008200046438125040a01245f98cbf19fe081c08885da8093081c088813700920ec43b286f1009e1e1460a404f87621d94378921c80932fdc99d8bea8083092c000403584820002012c089004a000401a8043027a01046c58011009216c48bb8447092501060008035027a0094020824b197202840da4049990e32e4050874f0c861d5a020c001006a04c409e8043004a321c1d580490082197c359804f018e000c1b5826d04d2083c65c858b01de019c3da924d00e601dc18d8236809f010c22040498a8a1a6c34f84d7018202143a780650525010602182230d6e039c2b190b922ee0f142c0858319723de43184035804a321c3058035009e01240a780670d36088c35b82930a7e158c02c8fdd0c6e01041b8807305ae07b202cd17711061f3c004875507fa07c42438064809301242df90b90591013e01a802500020bdc350804f009216fc125808b0ed632e48c983c6809f053c1b880590b62013a01ac5bb004a0004041820b075e0124120824b05e619c485c8f9d0f6e131c9429345197202c406392d70742029415a80352155020e01280ca80b3053c643804f00b21d5431c804080b3132c045887b09c1013e7ee8cb90bca132c072404197f60a1c65d4025808200c43f085b7009e0dcc30e80010766))) (q (q (ReplayFast.packedGroup 6 0x3e0a05dc0250072006c02b80bb001e05ac9a48050817701942578c8280af009400780bb0072015c15e8025001e12d46418051097605fa05dc10702fd028e0f08291022d015e00d8056808318940204039804a00e400780a302fe00942af8055014f129c64140a3804a15740948c830936014421280d280fb157c02a405b843e0a92025c00101dd00e624880ff008a03f4012800f02fe1b3c028841d004a003c0a58029008100de2bb853f01ae12242838aee8067003c0b686f501be05fa00fc00f02d9006e00d801f001e05b419680a28037006c016c0250a5649740288c5f004e003c367805f0295006e03b80250a56157c1409258801b006c00681c90361007e019800f02da007c012800f02b605847c186f4803f003c01286cf029608640198037003e003c10c8103038e0094367814b0abe00b4025802700ca00e2025c0250066003c0b680370abe00b42ba82190206071c367814b0cf21a5403b81a100e217945d9804b204642dc35e80eb0cde0d7c0fd402d8aee320c25a81e0803f19e408180250abe000402a85e500b6362c00f865f005a087c07780850972043202dc1c7004a003c07f80fd007305fc7c68050806f003c01286cf0296157c019816d0a4201a401b8055117e00e408d80508073003c01285230dea13fc45f85e5203e01440bf80d71ae900de03482190206003c01286cf02960004019816d0a42068401b84ff0a46078437a80df043e05fc0018ad1117e3e1c028403780d2071c33c8695004a157c03b800f0aee012c41186bd1e5a01441af861f2256072c0bf8039006e4102025c4910a42009400787dd0fbe1c443af870b1cea06b40bf84f91132009a019c1a1004a14ac0dc8b4700ee01ac44b402b8a7e3d82012c04b001e05cc053816b02da009437a805b0206384c0a58e8900c201e419480a2804b003c03e817f02e6154c025816d1a4e1e8c3af80e700d200940298067006612c46f084f7113100960078173014e05ac0e0807d02fe039c025816d004a056c0158de9014500ae00081c1017601e4693879f1b0e143c03b800f12be3dbc7f6814b02060d7c34d801d0055009669387a10e22154c01240bb9a4e1e84388855302ce00960ed80bb0049039e007817300fa05fc025816d00ce4adc09240c3893e014203ec00f02e612ac00780a702d607040b98553009605b42b7879f0f42361c388807d0dea016c29381031f42447c7b7815b007e492c051407d801e029c0b581c102e6154c2b787a10e224a343d287c11aba012c0b680770a1e039c7478079043e3a6c183810b178206cc0ad81db1cea137405d80ef0186026421b8251054a0a742ef80951b76192c03e91670051039e034800f02e6154c053856f0f423574388816b00ee357c03c81c10aa63e840ef928d223e056c05d80c3043e03bc23982f9060e0a9432b809500f9012e03d87a70f421c4428d804b001e05ac3e98b2302b6057c37a80e700f102be04380ae82571134390411f823e31b2027c04f14a631d43238ca4815702ac0e4412983c2009c2bb40b98d0e02e2092c0330f2d047614880990919046e07e8576823303fc75d40c381de030a069c00101b6034a06cc5bb016500963cb80250cbe0eac06c4117815e45dc054411585221222088c1110f25030608880c0821f0444268410982220422086c147033d026604c819e811b02340cf40db81b6067a07fc4c9033d03f6261819e81f304f40cf40ef8566067a06bc0ff033d0346068819e810b035c0cf4035806a0212075c00105d5009628780248123032c0484005800a0822074c20f0449039e000846e81cb0004236405b8096016a071c00101c50376000832681b300041d440d3819623a203ec00100f9033e000810e819b000419d40cb80020c8a063c001066d03061f284d2817b0f941e140b387ca0f22058c3e5078902be20b80e4815b103c07240a988220392052c3bd01c9028620280e4813f101c072409d876a039204dc3b901c9026626080e4811b0234072409787f6039204ac5e701c9022e2f480e48113100c072408787b20392041c1c3001e261a040c1bf001e28ca03fc0fd034501de0de81ee80d70004100402d800200b202fc49b1165016e02d800f0146017c194807880bf003c02d80a31d120cb40b6405b80ae016c2b3806680b70004350810f0d52003c1c1924d00c24af430f818f0256067423a819e80af003c0b5405581ca35e40cf4049817a117a022c0e50996067a020c679079e179428e84ed1ea61b9c3ba869301d100fe04a819e8067197c018c0010aca0c8c1624027898a039200cc00102ee01f435b40178286067a008c011002e026c6cb4017802200f400b809b1df9005e008803d002e3a2404d83c4802f0044000818d002e0cec19b8873265e379420381af1b16016c03340178022026c0088f150ac637940c58114802300f40088031002e1edc2dd817d04fd005e2b18031031a009c008803d0082067c02284070816021c00b86a11a86075488486c90a96053c05b904f003200cc16790948067067c172823f115e2f740f440178002009c01e8011008205342b18045080e021c20582450062005c0a7910918761ab483740178ac606340248055209e09c431a82e1039a055c34f8017006600fc64740558ac61ab41b440498ac61db427588c105c101160138011007a0f1c77e9311101a) (ReplayFast.packedGroup 6 0x554014863318490016002802500290016000803b043e006c00182dd08aa0014219805909761b3c31980290026016c65640598036000401d845501aa087c2298003067e007433482dd00da001400a843300ce0164060818f002632a402dc5ab04061cac3728c870c1a17b4670401399ca32ac67382170b4a004a02cc03b0002087c00d800305ba006c22a8001000a10cc6218c7318de16947eb400580020012024c3390091011e0938102808b0384081404381ea040a01cc339215d00ce6a1810280630ce485240278d42040a011c33904e10076337803a8037006c0338001000a032c3ae88e7261a006c00a80c10aca11947de803b043e053c6de801d1c9636e402e8108803b000400280150866194c05f8c010fa2302200dc01b003a009c00a8071005a0cac05488950159007600d86cf097600a4447401b819612ec013801b0d9e008a00dc24d049e0a9200ac0010076032c06d80ef00b5003e061807a8013031415240058012001403280150012028411e8009000a019400a801b051e0a643048009000a011401280650142027c24880c50d9e00a43268c6b194231445db8be30f7616840898781001e4114028401b800a0024022802500ca1b3c01483c0800b0024002802d013e0224008cfab065602b2002c02d000a31fc51c8009013e02840628257012e022418a83170a15001600480c5002200b4002801b02060d8c045401b8012027c05080c504ae006c008802d06be0014018839f0f0e025c044924d0d4e03ec00e80b900861e2a018c3d5011500161af8097011200c40029059116a053c074804701360484174812300f20be43598f2a806337fc0d08d9d0165007e132807280230024044809f0036007c01980a500ee00c400880970396047c1478d5b03ea0ac2019c6b1089a40a406281208023002422680c5002240a4358857308e601e2008c0a1012e027c04480a5006616dc358801080671134364803302ea05bc2db80cd0f0e095c873806702c6142c0318311034900ce71d807880630024050809f018a0a6412d401f889a043c00dc0090142027c06280ef04b5004685c84ea801300cc004801b00221c84058858304e21a84067401180360044018401b8bca004424883ab003e006c32f8e030f4600e200fc04300220314088801f002243f401e8043006602042db828f0bf602f409f856308fa0d3c358856309d6140402c40338012004406280330086053c14e844d022203ba019c0330322053c07c844f0391002600880c5001200cc05580d1029e02dc05a806700621a6c98780b08157002400881110063019c0378030810302040088185003502060558081008e00cc00880c50222034400f40ab808e112c27180b08103061402380331a860314023803300220204088844f029e083c13886350c06030473981532506413c15c8f768103011c01980c50102113c07c872121ee0642040c04700660614062814f041e09c42c1858b0b260062019c5b702550046062803302ba004404080ab054a064407e80850232034a040c0c5006605742db8721017a010c02382b71b9d00ce24883ab054e00cc30485b701961c8405e80471b9e197c06f406f81b219c401d403380661b3c1538491075603bc07184bb00522cec28e85e50f8a1dc401683f100de0cd419583cf00d2020c44a808081c71b3c2af80110e423aec05885bb0a4617946a180b3005a0cd40548cf71f561eb2019c0ef008e1b3c1538491075600cc01d84bb0bca00a459d87bf06b2380a019c0c50086053c004855f0066160c2dd8d4304e100ce02380bd1f0601e41ab803281570a940c880430155037e2f290cd10c9034e12a8ed70db9031610f803a80df0fcc27883f8805f12dc251806e801f003c01740bf801e12f205dc00f045d02ce0078210815b003c50740a9801e25ea04ec00f143d022e00789f680e7017438a405783c2148c059404f8aca038c0188811003101362e5804e804b003c01240038002000a01dc00f047e0cc402640398a3a15c403d4033801e0982016c00f00990096157804c804718cc2f280291a11008604380950075007e07782a4803700c4033400f801e00942b386cf0041003e0008025005a041c00f803900660034012802d03c2042c10f83bf04b61744045801b00ae008c1ae80730146003a039c1010cae11da02bc01f0066009401681e104b2003c14892a6803700b400f810b004a0784032800f8072006c007816b02fe01448338b5503cd00ce02b80330036003c142807302d5015e01c801b005a0094013800f006605ac028865301e6128c6104033804a00b40838025005a019404e8057006600e400d82dd001e3dec0b5816d02fe0314257810b0146001c004804317821c545e68be901e2108204ec025005a078404e8051004a02a4142802d004e00e400d800f0946087c0b5865301e6304c3e88c2680070a3414b80028153006c007816b004a00b40f08073013b019414880a9049e02b2039c2a700720414028405780660094007855b00ae05c40b64057805a00cc01c801b004a003c04e8e8902b206a46c5827700ca020a016c02d0066003c02b802d1f06009202bc17502d900b600d800f02d6007c01c81c1001e02fc016817f1d4a01cc2aa401f803e00ce01c81a700ae10cc05d8033001e006c0b581c1007200942ad8057017621143898e7502b6)) (q (ReplayFast.packedGroup 5 0xddc00b815b2495005600c80ac8013001c00a852b003a002200ac01f0d9e001c44b80fd0012014402f809c8013007c00486cf00fe020c00a8040803f001c03e401d81fa000a002c0f70009006e7b8800480330cac01640179f36001200ac41d0009004e2a88004801b0cd40164009894e0012001c02d00060014053800d0012045429f8055085a151c08e804b002a005c0468012802b003400481150a7e01542168547023a00040428013841a01dc0fb400d8026022a004c0d70012004c006808a80270014053801303c2225a004c0091905004e64181e5001100460e28004801b035c006854701fa2d9401b400d81fa035c8428036801703ac1858048800f00b4001c14500061b3c0038001043e21dc74480030036157c157800d1746096c12885d1002a002c85b8583018e19bc0648032801b21dc0858007001a000410f80030abe14ac00e865f01ca089c92c92c700d601d2003c8771d120014000801108e6056c003806902161e341bb400790ee004407280030d9e3a2400d8ba3073e01d400385850b1a3ccc009800b03fe42dc648400780060044367887701ca00045d1839f08e6006c2af852b000e031c0198fab0061001e36780e5174601d410f822703023a242af852b000e006401085e51922091c2e691fb0072009c02281972045004643b80031d12006c32f86cf003a042c0058ba30022004a00ec8771d1200142aa83768037000c3678877011e000c5d1800110ee0e7c0a2847700ea31fa005c065001500560148633017e194c60e401180a60052001c07b096e320c001887700a6042c008401582163eaa001c00302210036001800c8017000c0514009800600d2003c0030f6d00161428003800a0054000803b00da15940658009054e000c062846301ba1dac770814f084e10a401583ab0b7609bc32f8669000e177c15d85cd0046025425a806f030a380c005804705f21efc3bd8b3b0d9a00a2003c0cb000a1594004800308c600ac2148ee101ba005400d84b500de1794003803d17fe2f1c08981091851006e06580050aca00240018ee1002a006c01d80cb000a1594004800308c600ac036842704de021c06e809b0b763b843678057015e18cc085802d1e9628e2004c0050196007c026801f0002032c00480d50aca01b400e833f0b66024200ec005002a009400f801d216e03b4083801a804b01b401d80010049007e065806d007600040028093003e0096027826f043e096200fc0cb000a024c0008009002a009406a803b095a01b42e985d5005e1b3c3198cc11aea078400f850a805f032c0028093005e18ac033402f800a005400dc02f1905004e32980bf0176) (ReplayFast.packedGroup 2 0x68009000602a403d8001001e001c00980110f42357401f85190032019c0288077015a01841bb801b00a603bc925815b1bf23c14478865f075601e40728021043e0efc0058042800700240548067000e000c04c80150a4e01ec40f87a10f4635743af800506ed00560038003013201ec01f801500c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29320 : (runProg 6 (evenMask 217) (s29320,get4 s29320 0) p29320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s29320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z776 u111 111),(R Z5068 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1870,(R (R Z7053 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2720 113)⟩,⟨⟨Z174,(R (R Z4379 u23 23) u87 87),Z174,Z174⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z2035,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z2035,Z2035⟩,(R u107 Z3037 107)⟩,⟨⟨Z341,(R (R Z4737 u23 23) u87 87),Z341,Z341⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5551 u23 23) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z7782 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3403⟩,⟨⟨(R Z511 u78 78),(R Z4911 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1610,Z5762,Z1610,Z1610⟩,(R u113 Z2506 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),(R Z5115 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u45 Z1899 45),(R (R Z7139 u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2789 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z4404 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u94 94),Z5291,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2058,(R (R Z7389 u16 16) u80 80),Z2058,Z2058⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z366,(R Z4763 u78 78),Z366,Z366⟩,⟨(R Z1411 u92 92),Z5590,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u60 (R u43 Z2252 43) 60),Z3465⟩,⟨⟨(R u107 Z557 107),(R (R Z4952 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5856,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2526 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),(R Z5149 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1969,(R (R Z7294 u16 16) u80 80),Z1969,Z1969⟩,(R u56 Z2850 56)⟩,⟨⟨Z258,Z4496,Z258,Z258⟩,⟨Z1276,Z5498,Z1276,Z1276⟩,⟨Z2082,(R (R Z7569 u30 30) u94 94),Z2082,Z2082⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z401 u80 80),(R (R Z4820 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1490 u30 30),Z5633,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨(R u45 Z622 45),Z4981,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1775,(R (R Z6850 u30 30) u94 94),Z1775,Z1775⟩,Z2574,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1065 u23 23),(R (R Z5224 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1992,(R (R Z7321 u16 16) u80 80),Z1992,Z1992⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z295 u78 78),Z4588,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u28 Z1310 28),(R (R Z5526 u23 23) u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2197,(R (R Z7657 u30 30) u94 94),Z2197,Z2197⟩,Z3325⟩,⟨⟨Z472,Z4852,Z472,Z472⟩,⟨Z1573,Z5693,Z1573,Z1573⟩,(R u109 Z2360 109),Z3633⟩,⟨⟨(R Z696 u30 30),Z5013,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1830 107),(R (R Z6928 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u60 (R u56 Z2633 56) 60),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R (R Z7061 u16 16) u80 80),Z1877,Z1877⟩,Z2734⟩,⟨⟨Z178,(R (R Z4386 u23 23) u87 87),Z178,Z178⟩,⟨(R Z1116 u30 30),Z5259,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R Z2044 u111 111),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z349 u87 87),Z4741,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u28 Z1368 28),(R (R Z5558 u23 23) u87 87),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u107 Z2240 107),(R (R Z7788 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3432⟩,⟨⟨(R u43 Z525 43),(R Z4915 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1619 u87 87),Z5769,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2510 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5120 u78 78),Z926,Z926⟩,⟨(R u109 Z1925 109),Z7158,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2827⟩,⟨⟨(R u65 Z225 65),(R (R Z4420 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,(R (R Z5420 u23 23) u87 87),Z1215,Z1215⟩,⟨Z2062,(R (R Z7425 u30 30) u94 94),Z2062,Z2062⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z377 u16 16),Z4772,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5598,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,(R u107 Z2273 107),Z3495⟩,⟨⟨(R u28 Z573 28),Z4965,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6764 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2531 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4198 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),(R Z5156 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1979,(R (R Z7299 u16 16) u80 80),Z1979,Z1979⟩,(R u56 Z2859 56)⟩,⟨⟨Z265,Z4524,Z265,Z265⟩,⟨Z1286,(R (R Z5511 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2090,(R (R Z7598 u30 30) u94 94),Z2090,Z2090⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z405 u80 80),Z4827,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1504,Z5654,Z1504,Z1504⟩,(R u109 Z2327 109),Z3585⟩,⟨⟨(R u45 Z631 45),Z4992,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,(R (R Z6885 u16 16) u80 80),Z1781,Z1781⟩,Z2600,Z3858⟩⟩,⟨⟨⟨Z141,Z4324,Z141,Z141⟩,⟨(R Z1089 u87 87),(R (R Z5228 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2006,(R (R Z7328 u16 16) u80 80),Z2006,Z2006⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z299 u78 78),Z4604,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u28 Z1321 28),(R (R Z5533 u23 23) u87 87),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2203 u105 105),Z7673,(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z3339⟩,⟨⟨Z483,Z4860,Z483,Z483⟩,⟨Z1579,Z5709,Z1579,Z1579⟩,(R (R Z2456 u47 47) u64 64),Z3652⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5020,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1849,Z6940,Z1849,Z1849⟩,(R u84 Z2670 84),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4068 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R (R Z7073 u30 30) u94 94),Z1885,Z1885⟩,(R u126 Z2769 126)⟩,⟨⟨Z182,(R (R Z4394 u23 23) u87 87),Z182,Z182⟩,⟨Z1127,Z5267,Z1127,Z1127⟩,⟨Z2049,(R (R Z7372 u16 16) u80 80),Z2049,Z2049⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z353,(R Z4751 u78 78),Z353,Z353⟩,⟨Z1400,(R (R Z5565 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z7833,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3452⟩,⟨⟨(R u43 Z532 43),(R (R Z4923 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1623 u87 87),Z5789,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2514 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4144 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5130 u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1939,(R (R Z7184 u16 16) u80 80),Z1939,Z1939⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u65 Z232 65),Z4440,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1238 84),(R (R Z5424 u23 23) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2066 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z382,Z4802,Z382,Z382⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5603,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R u45 Z2299 45),Z3503⟩,⟨⟨Z606,(R (R Z4969 u23 23) u87 87),Z606,Z606⟩,⟨Z1754,(R (R Z6773 u16 16) u80 80),Z1754,Z1754⟩,(R u113 Z2551 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4204,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5165 u78 78),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1983,(R (R Z7304 u16 16) u80 80),Z1983,Z1983⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z276,Z4552,Z276,Z276⟩,⟨Z1293,(R (R Z5515 u23 23) u87 87),Z1293,Z1293⟩,⟨(R Z2099 u120 120),(R (R Z7602 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u65 Z434 65),Z4833,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,Z5664,Z1509,Z1509⟩,(R u45 Z2331 45),Z3609⟩,⟨⟨(R u109 Z660 109),Z4997,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1792 43),(R (R Z6908 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2605 113),Z3863⟩⟩,⟨⟨⟨Z159,(R (R Z4371 u23 23) u87 87),Z159,Z159⟩,⟨(R Z1094 u87 87),Z5235,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z2020 u47 47),(R (R Z7338 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u126 Z2991 126)⟩,⟨⟨Z305,Z4632,Z305,Z305⟩,⟨Z1341,(R (R Z5537 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z7679,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3359⟩,⟨⟨Z499,Z4871,Z499,Z499⟩,⟨Z1588,Z5716,Z1588,Z1588⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3658⟩,⟨⟨Z761,Z5042,Z761,Z761⟩,⟨Z1858,(R (R Z7001 u30 30) u94 94),Z1858,Z1858⟩,(R u49 Z2694 49),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1889,(R (R Z7109 u30 30) u94 94),Z1889,Z1889⟩,Z2779⟩,⟨⟨(R u84 Z186 84),(R (R Z4400 u23 23) u87 87),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1137,Z5271,Z1137,Z1137⟩,⟨Z2054,(R (R Z7383 u16 16) u80 80),Z2054,Z2054⟩,(R u45 Z3125 45)⟩,⟨⟨Z359,(R Z4757 u78 78),Z359,Z359⟩,⟨(R Z1407 u92 92),(R (R Z5572 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7843,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3460⟩,⟨⟨(R u107 Z548 107),Z4927,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5802,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2518 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z971 84),(R Z5137 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1964,(R (R Z7229 u30 30) u94 94),Z1964,Z1964⟩,(R u56 Z2843 56)⟩,⟨⟨Z244,Z4476,Z244,Z244⟩,⟨(R (R Z1251 u87 87) u120 120),Z5438,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2076,(R (R Z7457 u30 30) u94 94),Z2076,Z2076⟩,Z3211⟩,⟨⟨Z391,(R (R Z4816 u23 23) u87 87),Z391,Z391⟩,⟨Z1466,Z5611,Z1466,Z1466⟩,(R u45 Z2310 45),Z3521⟩,⟨⟨(R Z615 u92 92),(R (R Z4973 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1770,(R (R Z6784 u30 30) u94 94),Z1770,Z1770⟩,(R u113 Z2555 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z5173 u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1988,(R (R Z7312 u16 16) u80 80),Z1988,Z1988⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,Z4566,Z286,Z286⟩,⟨Z1305,(R (R Z5522 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2175,(R (R Z7653 u30 30) u94 94),Z2175,Z2175⟩,Z3319⟩,⟨⟨(R Z455 u105 105),Z4848,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R Z1515 u94 94),Z5671,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 Z2338 45),Z3616⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5005,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113),Z3880⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4375 u23 23) u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1099,Z5240,Z1099,Z1099⟩,⟨Z2028,(R (R Z7345 u16 16) u80 80),Z2028,Z2028⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z330,Z4692,Z330,Z330⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5544 u23 23) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R (R Z7772 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3392⟩,⟨⟨(R Z506 u78 78),(R Z4904 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1601,Z5754,Z1601,Z1601⟩,(R u49 Z2490 49),Z3671⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5062 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1863,(R (R Z7005 u30 30) u94 94),Z1863,Z1863⟩,(R u113 Z2713 113),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4030,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1874,(R (R Z7056 u16 16) u80 80),Z1874,Z1874⟩,(R u113 Z2725 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z4380 u23 23) u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨Z2038,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2038,Z2038⟩,(R u107 Z3041 107)⟩,⟨⟨Z344,Z4738,Z344,Z344⟩,⟨Z1360,(R (R Z5552 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R (R Z7783 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3412⟩,⟨⟨Z512,(R Z4912 u78 78),Z512,Z512⟩,⟨Z1611,Z5763,Z1611,Z1611⟩,(R u113 Z2507 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),(R Z5117 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1913,(R (R Z7140 u30 30) u94 94),Z1913,Z1913⟩,(R u56 Z2792 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4417 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1146 u94 94),Z5297,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2059 56),(R (R Z7390 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z369,(R Z4767 u78 78),Z369,Z369⟩,⟨Z1412,Z5591,Z1412,Z1412⟩,(R u107 Z2269 107),Z3467⟩,⟨⟨(R u107 Z558 107),Z4954,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6715 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2528 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4186 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R Z5150 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1973,(R (R Z7295 u16 16) u80 80),Z1973,Z1973⟩,(R u56 Z2852 56)⟩,⟨⟨Z261,Z4509,Z261,Z261⟩,⟨Z1281,Z5502,Z1281,Z1281⟩,⟨Z2084,Z7573,Z2084,Z2084⟩,(R Z3237 u47 47)⟩,⟨⟨Z402,(R (R Z4821 u23 23) u87 87),Z402,Z402⟩,⟨(R Z1491 u30 30),Z5642,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2317 109),Z3559⟩,⟨⟨(R u45 Z625 45),Z4986,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1778,(R (R Z6851 u30 30) u94 94),Z1778,Z1778⟩,Z2575,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4313 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5225 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1993,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z1993,Z1993⟩,(R u60 Z2960 60)⟩,⟨⟨Z296,Z4592,Z296,Z296⟩,⟨(R u28 Z1311 28),(R (R Z5527 u23 23) u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2199,(R (R Z7658 u30 30) u94 94),Z2199,Z2199⟩,Z3327⟩,⟨⟨Z475,Z4854,Z475,Z475⟩,⟨Z1575,Z5697,Z1575,Z1575⟩,(R u126 (R u109 Z2361 109) 126),Z3639⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5014,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1833,(R (R Z6929 u16 16) u80 80),Z1833,Z1833⟩,(R u60 (R u56 Z2639 56) 60),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1878,(R (R Z7062 u16 16) u80 80),Z1878,Z1878⟩,(R u56 Z2750 56)⟩,⟨⟨(R u84 Z179 84),(R (R Z4388 u23 23) u87 87),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1121 u30 30),Z5260,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2046 u111 111),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z350 u87 87),Z4743,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1397,(R (R Z5559 u23 23) u87 87),Z1397,Z1397⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7791 u30 30) u94 94),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3434⟩,⟨⟨(R u43 Z528 43),(R Z4916 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1620 u87 87),Z5773,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2511 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R Z5126 u78 78),Z927,Z927⟩,⟨(R u109 Z1930 109),(R (R Z7173 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2830⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1216 56),(R (R Z5421 u23 23) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2063 56),Z7427,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z378 u16 16),Z4779,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5599,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,(R u107 Z2275 107),Z3496⟩,⟨⟨(R u28 Z579 28),(R (R Z4966 u23 23) u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1731,(R (R Z6766 u16 16) u80 80),Z1731,Z1731⟩,(R u49 Z2532 49),Z3764⟩⟩,⟨⟨⟨Z87,(R (R Z4199 u23 23) u87 87),Z87,Z87⟩,⟨(R u84 Z1028 84),(R Z5157 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1980,(R (R Z7300 u16 16) u80 80),Z1980,Z1980⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z267,Z4532,Z267,Z267⟩,⟨Z1287,(R (R Z5512 u23 23) u87 87),Z1287,Z1287⟩,⟨Z2093,(R (R Z7599 u30 30) u94 94),Z2093,Z2093⟩,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z414 1),Z4828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1505,Z5658,Z1505,Z1505⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3589⟩,⟨⟨(R u45 Z634 45),Z4994,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1782,(R (R Z6892 u30 30) u94 94),Z1782,Z1782⟩,(R u113 Z2602 113),Z3859⟩⟩,⟨⟨⟨Z148,Z4352,Z148,Z148⟩,⟨(R Z1090 u87 87),(R (R Z5229 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2012,(R (R Z7329 u16 16) u80 80),Z2012,Z2012⟩,Z2982⟩,⟨⟨Z300,Z4620,Z300,Z300⟩,⟨(R u28 Z1322 28),(R (R Z5534 u23 23) u87 87),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2204 u105 105),Z7674,(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3351⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨Z1582,Z5710,Z1582,Z1582⟩,(R (R Z2457 u16 16) u47 47),Z3653⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5028,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1850,(R (R Z6950 u30 30) u94 94),Z1850,Z1850⟩,(R (R Z2675 u120 120) u124 124),(R (R Z3994 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R (R Z5105 u23 23) u78 78) u87 87),Z883,Z883⟩,⟨Z1886,Z7076,Z1886,Z1886⟩,Z2770⟩,⟨⟨(R u84 Z183 84),(R (R Z4396 u23 23) u87 87),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1128,Z5268,Z1128,Z1128⟩,⟨Z2051,(R (R Z7374 u16 16) u80 80),Z2051,Z2051⟩,Z3105⟩,⟨⟨Z354,(R (R (R Z4754 u23 23) u78 78) u87 87),Z354,Z354⟩,⟨Z1401,(R (R Z5566 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7834,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3454⟩,⟨⟨(R u107 Z542 107),Z4924,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1624 u87 87),Z5791,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2515 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4148 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5131 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1943,(R (R Z7185 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u65 Z233 65),Z4452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1239 84),(R (R Z5425 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2067,(R (R Z7454 u30 30) u94 94),Z2067,Z2067⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z383,(R (R Z4813 u23 23) u87 87),Z383,Z383⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5608,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,(R u45 Z2300 45),Z3505⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4970 u23 23) u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1755,(R (R Z6774 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2552 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z5166 u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1984,(R (R Z7305 u16 16) u80 80),Z1984,Z1984⟩,(R u49 Z2911 49)⟩,⟨⟨Z277,Z4553,Z277,Z277⟩,⟨Z1301,(R (R Z5516 u23 23) u87 87),Z1301,Z1301⟩,⟨(R Z2100 u120 120),(R (R Z7603 u30 30) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u65 Z437 65),Z4839,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,Z5665,Z1510,Z1510⟩,(R u45 Z2333 45),Z3613⟩,⟨⟨(R u109 Z663 109),Z5001,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1793 43),Z6911,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2612 113),Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4372 u23 23) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z5237,Z1095,Z1095⟩,⟨(R Z2021 u47 47),(R (R Z7339 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2992⟩,⟨⟨Z309,Z4656,Z309,Z309⟩,⟨Z1342,(R (R Z5541 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z7682,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3372⟩,⟨⟨Z500,Z4875,Z500,Z500⟩,⟨Z1591,Z5737,Z1591,Z1591⟩,(R u128 Z2475 128),Z3665⟩,⟨⟨Z762,Z5046,Z762,Z762⟩,⟨Z1860,(R (R Z7002 u30 30) u94 94),Z1860,Z1860⟩,(R u49 Z2700 49),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1890,Z7113,Z1890,Z1890⟩,(R u126 Z2780 126)⟩,⟨⟨(R u84 Z187 84),(R (R Z4401 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1140,Z5272,Z1140,Z1140⟩,⟨(R u56 Z2055 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z360,(R Z4759 u78 78),Z360,Z360⟩,⟨(R Z1408 u92 92),(R (R Z5576 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u43 Z2249 43),Z3462⟩,⟨⟨(R u107 Z551 107),Z4931,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u128 Z1660 128),Z5806,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2519 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),(R Z5139 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1965,(R (R Z7257 u30 30) u94 94),Z1965,Z1965⟩,(R u56 Z2844 56)⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1254,Z5449,Z1254,Z1254⟩,⟨Z2077,(R (R Z7458 u30 30) u94 94),Z2077,Z2077⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z392,(R (R Z4817 u23 23) u87 87),Z392,Z392⟩,⟨Z1477,Z5612,Z1477,Z1477⟩,(R u45 Z2311 45),Z3524⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4974 u23 23) u87 87),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1771,(R (R Z6809 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2556 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4234,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5208 u23 23) u87 87),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1989,(R (R Z7314 u16 16) u80 80),Z1989,Z1989⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,Z4568,Z289,Z289⟩,⟨Z1306,(R (R Z5523 u23 23) u87 87),Z1306,Z1306⟩,⟨(R Z2176 u41 41),(R (R Z7654 u30 30) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z3321⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨(R Z1516 u94 94),Z5673,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2356 109),Z3618⟩,⟨⟨(R Z693 u16 16),Z5007,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z6925 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113),Z3881⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4376 u23 23) u87 87),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1101,Z5246,Z1101,Z1101⟩,⟨Z2029,(R (R Z7347 u16 16) u80 80),Z2029,Z2029⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z331,Z4708,Z331,Z331⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5545 u23 23) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z7774 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3393⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1602,Z5755,Z1602,Z1602⟩,(R u49 Z2491 49),Z3672⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5064 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1864,(R (R Z7006 u30 30) u94 94),Z1864,Z1864⟩,(R u113 Z2714 113),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z1875,Z1875⟩,(R u113 Z2726 113)⟩,⟨⟨Z176,(R (R Z4382 u23 23) u87 87),Z176,Z176⟩,⟨Z1111,Z5257,Z1111,Z1111⟩,⟨Z2041,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2041,Z2041⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z347 u87 87),Z4739,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 Z1362 28),(R (R Z5553 u23 23) u87 87),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2238 107),(R (R Z7784 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3413⟩,⟨⟨(R u43 Z519 43),(R Z4913 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1614,Z5767,Z1614,Z1614⟩,(R u113 Z2508 113),Z3684⟩⟩,⟨⟨⟨Z35,(R Z4124 u78 78),Z35,Z35⟩,⟨(R u84 Z923 84),(R Z5118 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1918 109),Z7149,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2795 56)⟩,⟨⟨(R u1 Z213 1),(R (R Z4418 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1147 u94 94),(R (R Z5418 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2060,(R (R Z7392 u16 16) u80 80),Z2060,Z2060⟩,(R u109 Z3145 109)⟩,⟨⟨Z372,(R (R Z4770 u23 23) u87 87),Z372,Z372⟩,⟨(R u28 Z1414 28),Z5593,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u107 Z2270 107),Z3488⟩,⟨⟨Z559,Z4955,Z559,Z559⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6722 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2529 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4188 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),(R Z5151 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1975,(R (R Z7296 u16 16) u80 80),Z1975,Z1975⟩,(R u56 Z2853 56)⟩,⟨⟨Z262,Z4511,Z262,Z262⟩,⟨Z1283,(R (R Z5509 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2086,(R (R Z7579 u30 30) u94 94),Z2086,Z2086⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z403 u80 80),(R (R Z4825 u23 23) u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1492,Z5646,Z1492,Z1492⟩,(R u109 Z2325 109),Z3581⟩,⟨⟨(R u45 Z627 45),Z4990,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1779,(R (R Z6852 u30 30) u94 94),Z1779,Z1779⟩,(R u49 Z2579 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4315 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R (R Z5226 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1994,(R (R Z7324 u16 16) u80 80),Z1994,Z1994⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z297 u78 78),Z4596,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(R (R Z5531 u23 23) u87 87),Z1315,Z1315⟩,⟨Z2201,Z7669,Z2201,Z2201⟩,Z3328⟩,⟨⟨Z477,Z4858,Z477,Z477⟩,⟨Z1576,Z5701,Z1576,Z1576⟩,(R u126 (R u109 Z2363 109) 126),Z3641⟩,⟨⟨Z724,Z5015,Z724,Z724⟩,⟨Z1837,(R (R Z6930 u16 16) u80 80),Z1837,Z1837⟩,(R u60 (R u56 Z2645 56) 60),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R Z7063 u16 16) u80 80),Z1879,Z1879⟩,(R Z2759 u62 62)⟩,⟨⟨Z180,(R (R Z4390 u23 23) u87 87),Z180,Z180⟩,⟨Z1124,Z5261,Z1124,Z1124⟩,⟨(R Z2047 u111 111),(R (R Z7370 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨(R Z351 u87 87),Z4746,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1398,(R (R Z5560 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2242,(R (R Z7792 u30 30) u94 94),Z2242,Z2242⟩,Z3439⟩,⟨⟨(R u43 Z530 43),(R Z4920 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1621,Z5774,Z1621,Z1621⟩,(R u113 Z2512 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4140 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z5127 u78 78),Z934,Z934⟩,⟨(R u109 Z1931 109),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z227 65),Z4430,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1217 56),(R (R Z5422 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2064,Z7431,Z2064,Z2064⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨(R Z379 u16 16),Z4783,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5600,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,(R u107 Z2277 107),Z3498⟩,⟨⟨(R Z587 u16 16),(R (R Z4967 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1742,(R (R Z6767 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2549 113),Z3765⟩⟩,⟨⟨⟨Z88,(R (R Z4200 u23 23) u87 87),Z88,Z88⟩,⟨(R u84 Z1031 84),(R Z5158 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,(R (R Z7301 u16 16) u80 80),Z1981,Z1981⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z270,Z4536,Z270,Z270⟩,⟨Z1290,(R (R Z5513 u23 23) u87 87),Z1290,Z1290⟩,⟨(R Z2096 u120 120),(R (R Z7600 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u1 Z420 1),Z4830,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1506,Z5662,Z1506,Z1506⟩,Z2329,Z3591⟩,⟨⟨(R u109 Z657 109),Z4995,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,Z6895,Z1784,Z1784⟩,(R u113 Z2603 113),Z3860⟩⟩,⟨⟨⟨Z152,(R (R Z4369 u23 23) u87 87),Z152,Z152⟩,⟨(R Z1091 u87 87),(R (R Z5230 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2017 u47 47),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u126 Z2989 126)⟩,⟨⟨Z302,Z4624,Z302,Z302⟩,⟨(R u28 Z1323 28),(R (R Z5535 u23 23) u87 87),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2205 u105 105),Z7675,(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3352⟩,⟨⟨Z489,Z4863,Z489,Z489⟩,⟨Z1584,Z5711,Z1584,Z1584⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3654⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5031,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1853,(R (R Z6962 u30 30) u94 94),Z1853,Z1853⟩,(R u49 Z2682 49),(R (R Z3996 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1887,(R (R Z7086 u30 30) u94 94),Z1887,Z1887⟩,(R u126 Z2777 126)⟩,⟨⟨(R u84 Z184 84),(R (R Z4397 u23 23) u87 87),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1131,Z5269,Z1131,Z1131⟩,⟨(R u56 Z2052 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z356,(R Z4755 u78 78),Z356,Z356⟩,⟨Z1403,(R (R Z5567 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2246 43),Z7837,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3455⟩,⟨⟨(R u107 Z545 107),Z4925,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1625,Z5796,Z1625,Z1625⟩,(R u113 Z2516 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),(R Z5132 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1955,(R (R Z7193 u30 30) u94 94),Z1955,Z1955⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u65 Z237 65),Z4468,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,(R (R Z5426 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u56 Z2068 56),(R (R Z7455 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z386,(R (R Z4814 u23 23) u87 87),Z386,Z386⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5609,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,(R u45 Z2301 45),Z3517⟩,⟨⟨(R Z613 u80 80),(R (R Z4971 u23 23) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1768,(R (R Z6775 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2553 113),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1038 84),(R Z5167 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1985,(R (R Z7307 u16 16) u80 80),Z1985,Z1985⟩,(R u113 Z2921 113)⟩,⟨⟨Z283,Z4558,Z283,Z283⟩,⟨Z1302,(R (R Z5520 u23 23) u87 87),Z1302,Z1302⟩,⟨(R Z2101 u120 120),Z7638,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u65 Z440 65),Z4841,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1513 u94 94),Z5666,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2334 45),Z3614⟩,⟨⟨(R u109 Z664 109),Z5003,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1807,(R (R Z6919 u16 16) u80 80),Z1807,Z1807⟩,(R u113 Z2613 113),Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4373 u23 23) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1096,Z5238,Z1096,Z1096⟩,⟨(R Z2022 u47 47),(R (R Z7340 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z323 u23 23),Z4676,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1343,(R (R Z5542 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R (R Z7701 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3375⟩,⟨⟨Z501,Z4878,Z501,Z501⟩,⟨(R Z1593 u23 23),Z5746,(R Z1593 u23 23),(R Z1593 u23 23)⟩,(R u128 Z2478 128),Z3668⟩,⟨⟨Z764,Z5050,Z764,Z764⟩,⟨Z1861,(R (R Z7003 u30 30) u94 94),Z1861,Z1861⟩,(R u113 Z2708 113),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R (R (R Z5110 u23 23) u78 78) u87 87),Z908,Z908⟩,⟨(R u45 Z1892 45),Z7115,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2783 u120 120)⟩,⟨⟨Z189,(R (R Z4402 u23 23) u87 87),Z189,Z189⟩,⟨(R Z1142 u94 94),Z5276,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2056,(R (R Z7386 u16 16) u80 80),Z2056,Z2056⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z363,(R Z4760 u78 78),Z363,Z363⟩,⟨(R Z1409 u92 92),(R (R Z5580 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u60 (R u43 Z2250 43) 60),Z3463⟩,⟨⟨(R u107 Z554 107),Z4932,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5818,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,(R u113 Z2521 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z5140 u78 78),Z982,Z982⟩,⟨Z1966,(R (R Z7263 u30 30) u94 94),Z1966,Z1966⟩,(R u56 Z2846 56)⟩,⟨⟨Z249,Z4484,Z249,Z249⟩,⟨Z1255,Z5456,Z1255,Z1255⟩,⟨Z2079,(R (R Z7459 u30 30) u94 94),Z2079,Z2079⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z395,(R (R Z4818 u23 23) u87 87),Z395,Z395⟩,⟨Z1484,Z5616,Z1484,Z1484⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3528⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4978 u23 23) u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1772,(R (R Z6820 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2557 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4236,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z5222 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1990,(R (R Z7317 u16 16) u80 80),Z1990,Z1990⟩,(R Z2942 u105 105)⟩,⟨⟨Z292,Z4570,Z292,Z292⟩,⟨Z1307,(R (R Z5524 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2177 u41 41),(R (R Z7655 u30 30) u94 94),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3322⟩,⟨⟨Z466,Z4850,Z466,Z466⟩,⟨(R Z1517 u94 94),Z5679,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2357 109),Z3619⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5011,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R (R Z6926 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,Z3882⟩⟩,⟨⟨⟨Z172,(R (R Z4377 u23 23) u87 87),Z172,Z172⟩,⟨Z1102,Z5247,Z1102,Z1102⟩,⟨Z2032,(R (R Z7350 u16 16) u80 80),Z2032,Z2032⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z333,(R Z4733 u78 78),Z333,Z333⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5546 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7776 u30 30) u94 94),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3395⟩,⟨⟨(R Z508 u78 78),(R Z4908 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1604,Z5756,Z1604,Z1604⟩,(R u49 Z2495 49),Z3675⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5065 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1866,(R (R Z7007 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2718 113),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5091 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z7060 u16 16) u80 80),Z1876,Z1876⟩,Z2731⟩,⟨⟨(R u84 Z177 84),(R (R Z4384 u23 23) u87 87),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨(R Z2043 u111 111),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3044 107)⟩,⟨⟨Z348,Z4740,Z348,Z348⟩,⟨(R u28 Z1365 28),(R (R Z5554 u23 23) u87 87),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2239 107),(R (R Z7787 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3415⟩,⟨⟨(R u43 Z521 43),(R Z4914 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1617,Z5768,Z1617,Z1617⟩,(R u113 Z2509 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z924 84),(R Z5119 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1924 109),Z7152,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2804⟩,⟨⟨(R u65 Z221 65),(R (R Z4419 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R (R Z5419 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u56 Z2061 56),(R (R Z7414 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z375 u16 16),Z4771,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1416 28),Z5597,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u107 Z2272 107),Z3491⟩,⟨⟨Z565,Z4961,Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6732 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2530 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4197 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),(R Z5152 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1976,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1976,Z1976⟩,(R u56 Z2856 56)⟩,⟨⟨Z263,Z4520,Z263,Z263⟩,⟨Z1284,(R (R Z5510 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2088,(R (R Z7597 u30 30) u94 94),Z2088,Z2088⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z404 u80 80),Z4826,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,(R u109 Z2326 109),Z3582⟩,⟨⟨(R u45 Z628 45),Z4991,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1780,Z6869,Z1780,Z1780⟩,(R u49 Z2588 49),Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4316 u23 23) u87 87),Z139,Z139⟩,⟨Z1088,(R (R Z5227 u23 23) u87 87),Z1088,Z1088⟩,⟨Z1995,(R (R Z7326 u16 16) u80 80),Z1995,Z1995⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z298 u78 78),Z4600,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R Z5532 u23 23) u87 87),Z1316,Z1316⟩,⟨(R Z2202 u105 105),Z7670,(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z3337⟩,⟨⟨Z478,Z4859,Z478,Z478⟩,⟨Z1578,Z5708,Z1578,Z1578⟩,Z2435,Z3644⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5016,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1841,(R (R Z6937 u30 30) u94 94),Z1841,Z1841⟩,(R u84 Z2664 84),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4066 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R (R Z7065 u16 16) u80 80),Z1884,Z1884⟩,(R u126 Z2768 126)⟩,⟨⟨(R u84 Z181 84),(R (R Z4392 u23 23) u87 87),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1125,Z5263,Z1125,Z1125⟩,⟨(R Z2048 u111 111),(R (R Z7371 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R Z352 u87 87),Z4750,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1399,(R (R Z5561 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z7818,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3451⟩,⟨⟨(R u43 Z531 43),Z4922,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1622 u87 87),Z5778,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2513 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5128 u78 78),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1936 109),(R (R Z7182 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u65 Z231 65),Z4432,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 Z1221 56),(R (R Z5423 u23 23) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2065 56),(R (R Z7435 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨Z380,(R (R Z4799 u23 23) u87 87),Z380,Z380⟩,⟨(R u28 Z1425 28),Z5601,(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R Z2294 u124 124),Z3500⟩,⟨⟨Z593,(R (R Z4968 u23 23) u87 87),Z593,Z593⟩,⟨Z1745,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z1745,Z1745⟩,(R u113 Z2550 113),Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4202,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),(R Z5160 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1982,(R (R Z7303 u16 16) u80 80),Z1982,Z1982⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z272,Z4550,Z272,Z272⟩,⟨Z1292,(R (R Z5514 u23 23) u87 87),Z1292,Z1292⟩,⟨(R Z2098 u120 120),(R (R Z7601 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z429 u41 41),Z4831,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1507,Z5663,Z1507,Z1507⟩,(R u45 Z2330 45),Z3595⟩,⟨⟨(R u109 Z659 109),Z4996,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z6901 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2604 113),Z3861⟩⟩,⟨⟨⟨Z154,(R (R Z4370 u23 23) u87 87),Z154,Z154⟩,⟨Z1093,(R (R Z5234 u23 23) u87 87),Z1093,Z1093⟩,⟨(R Z2018 u47 47),(R (R Z7336 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u126 Z2990 126)⟩,⟨⟨Z304,Z4628,Z304,Z304⟩,⟨Z1327,(R (R Z5536 u23 23) u87 87),Z1327,Z1327⟩,⟨(R Z2206 u105 105),Z7678,(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3357⟩,⟨⟨Z495,Z4868,Z495,Z495⟩,⟨Z1585,Z5712,Z1585,Z1585⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3656⟩,⟨⟨(R Z750 u47 47),Z5035,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1856,(R (R Z6973 u30 30) u94 94),Z1856,Z1856⟩,(R u49 Z2688 49),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1888,(R (R Z7098 u30 30) u94 94),Z1888,Z1888⟩,(R u126 Z2778 126)⟩,⟨⟨Z185,(R (R Z4399 u23 23) u87 87),Z185,Z185⟩,⟨Z1133,Z5270,Z1133,Z1133⟩,⟨Z2053,(R (R Z7379 u16 16) u80 80),Z2053,Z2053⟩,(R u45 Z3124 45)⟩,⟨⟨Z357,(R Z4756 u78 78),Z357,Z357⟩,⟨Z1404,(R (R Z5571 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u43 Z2247 43),Z7840,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3458⟩,⟨⟨(R u107 Z547 107),Z4926,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1630 28),Z5797,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u113 Z2517 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4152 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z970 84),(R Z5133 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,(R (R Z7218 u30 30) u94 94),Z1962,Z1962⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z239 65),Z4473,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1244 84),(R (R Z5430 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 Z2069 56),(R (R Z7456 u30 30) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z389,(R (R Z4815 u23 23) u87 87),Z389,Z389⟩,⟨(R u28 (R Z1434 u20 20) 28),Z5610,(R u28 (R Z1434 u20 20) 28),(R u28 (R Z1434 u20 20) 28)⟩,(R u45 Z2309 45),Z3519⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4972 u23 23) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1769,(R (R Z6776 u16 16) u80 80),Z1769,Z1769⟩,(R u113 Z2554 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4221,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5172 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1986,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z1986,Z1986⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,Z4560,Z285,Z285⟩,⟨Z1304,(R (R Z5521 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2155,(R (R Z7652 u30 30) u94 94),Z2155,Z2155⟩,Z3317⟩,⟨⟨(R u65 Z449 65),Z4844,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1514 u94 94),Z5667,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2336 45),Z3615⟩,⟨⟨(R Z665 u78 78),Z5004,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z6920 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3875⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4374 u23 23) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1098,Z5239,Z1098,Z1098⟩,⟨Z2026,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z2026,Z2026⟩,Z2999⟩,⟨⟨Z328,Z4690,Z328,Z328⟩,⟨Z1353,(R (R Z5543 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2222 43),(R (R Z7771 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3385⟩,⟨⟨Z505,Z4897,Z505,Z505⟩,⟨Z1599,Z5753,Z1599,Z1599⟩,(R (R Z2483 u80 80) u111 111),Z3670⟩,⟨⟨Z767,(R (R (R Z5059 u23 23) u78 78) u87 87),Z767,Z767⟩,⟨Z1862,(R (R Z7004 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2712 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z920 84),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u45 Z1898 45),(R (R Z7138 u30 30) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2787⟩,⟨⟨(R u1 Z195 1),(R (R Z4403 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u94 94),Z5284,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2057 56),(R (R Z7388 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z365,(R Z4761 u78 78),Z365,Z365⟩,⟨(R Z1410 u92 92),Z5588,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u43 Z2251 43),Z3464⟩,⟨⟨(R u107 Z556 107),Z4936,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5842,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2525 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u87 87),(R Z5143 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1967,(R (R Z7293 u16 16) u80 80),Z1967,Z1967⟩,(R u56 Z2847 56)⟩,⟨⟨Z256,Z4492,Z256,Z256⟩,⟨Z1275,Z5476,Z1275,Z1275⟩,⟨Z2080,(R (R Z7532 u30 30) u94 94),Z2080,Z2080⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z400 u80 80),(R (R Z4819 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1489 u30 30),Z5624,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2315 109),Z3531⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨Z1774,(R (R Z6849 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2558 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4250,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1064 u23 23),(R (R Z5223 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1991,(R (R Z7320 u16 16) u80 80),Z1991,Z1991⟩,Z2946⟩,⟨⟨(R Z294 u78 78),Z4572,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1309 28),(R (R Z5525 u23 23) u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2178 u41 41),(R (R Z7656 u30 30) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3324⟩,⟨⟨Z471,Z4851,Z471,Z471⟩,⟨Z1572,Z5682,Z1572,Z1572⟩,(R u126 (R u109 Z2358 109) 126),Z3620⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5012,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),(R (R Z6927 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628,Z3883⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4378 u23 23) u87 87),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z2034,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z2034,Z2034⟩,(R u43 Z3018 43)⟩,⟨⟨Z335,Z4734,Z335,Z335⟩,⟨(R Z1358 u94 94),(R (R Z5550 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z7777 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3399⟩,⟨⟨(R Z510 u78 78),(R Z4910 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1608,Z5761,Z1608,Z1608⟩,(R u49 Z2505 49),Z3677⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5067 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1867,Z7022,Z1867,Z1867⟩,(R u113 Z2719 113),Z4016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29320 ok29320)
