import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 792726454291169416) (lf 1144019866924613660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027415749) (lf 8855446067257749012544) (lf 14027415749) (lf 14027415749)) (node (lf 16175177901) (lf 114361960628286) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 1071961176731369638) (lf 9371846796239801221150) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (lf 68727597867123)) (node (node (lf 117110136283283) (lf 13087752250) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 1144024268058640456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810645) (lf 9932570644) (lf 1810645) (lf 1810645)) (lf 139105000063196)) (node (node (lf 1351843) (lf 1080987063388209187) (lf 1351843) (lf 1351843)) (node (lf 106115489988768) (lf 139650862661696) (lf 106115489988768) (lf 106115489988768)) (node (lf 16577847527) (lf 12617826342) (lf 16577847527) (lf 16577847527)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 1144052852273938460) (lf 15772115115) (lf 15772115115)) (node (lf 990906280788394124) (lf 9298167936022699835476) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507192090831) (lf 130857722298476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 136352529055772) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 116559507521576) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 114358336749576) (lf 581655) (lf 581655)) (lf 8121147507)) (node (node (lf 10134659209) (lf 15033983072) (lf 10134659209) (lf 10134659209)) (node (lf 106115557187757) (lf 113261777895476) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457315920) (lf 103365905481776) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 125905692565637) (lf 810734797835190300) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295801989) (lf 138552693194836) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404841) (lf 1044931877552980016) (lf 132506789404841) (lf 132506789404841)) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 1116987276192055326) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 14161281140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946257)) (node (node (lf 113810124955783) (lf 1116999921246863400) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 9371846801737359360040) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288969) (lf 9395699724) (lf 6510288969) (lf 6510288969)) (lf 13872496543862660726840)) (node (node (lf 12550627475) (lf 17047249022) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 9298023803242437673012) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 15973220462) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 1384489) (lf 1080956277062172700) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9150449853951027707962) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052578913616040) (lf 129754184122416) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11879637135) (lf 136350046027806) (lf 11879637135) (lf 11879637135)) (node (lf 15101206735) (lf 6493884492663606050824) (lf 15101206735) (lf 15101206735)) (lf 132507192074417)) (node (node (lf 1225023082331226120) (lf 13087703092) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 103366241173668) (lf 13825835086) (lf 103366241173668) (lf 103366241173668)) (node (lf 1728715) (lf 12617629710) (lf 1728715) (lf 1728715)) (lf 16980599027)) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356228145) (lf 105565599039546) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 103365099814948) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 57727112224777) (lf 13422362652) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 950328) (lf 68727060930661) (lf 68727060930661)) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1044931881915941000) (lf 1080977167783411740) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15906463885) (lf 9372026958916594040896) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 13154287684) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885804043) (lf 136352529055779) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 9150666011339979096094) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 8560081958509419560968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 64329148440629)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916399648923) (lf 1080980470345105492) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 1139548160517701820)) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 136352864600136) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6567833617236861780010) (lf 15503777959) (lf 15503777959)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 7379454321087469649950) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472298741900) (lf 9298276022413756923988) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16175194343)) (node (node (lf 11610988683) (lf 837759151492251678) (lf 11610988683) (lf 11610988683)) (node (lf 1080969475564863656) (lf 138549740404776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023635) (lf 846754804666581004) (lf 2023635) (lf 2023635)) (lf 8523800679)) (node (node (lf 10738647188) (lf 16107724912) (lf 10738647188) (lf 10738647188)) (node (lf 139100906021037) (lf 136351522422836) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709957996704) (lf 104464342564920) (lf 123709957996704) (lf 123709957996704)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 927828389891653660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302198343) (lf 138553498501216) (lf 5302198343) (lf 5302198343)) (node (lf 132506789388457) (lf 936852088397889584) (lf 132506789388457) (lf 132506789388457)) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884109) (lf 7822230222052832739358) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 14161330214) (lf 1712209) (lf 1712209)) (lf 62129856716849)) (node (node (lf 1006739465) (lf 1597612) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864371) (lf 9298239969427482083368) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007709) (lf 104463000387596) (lf 1007709) (lf 1007709)) (lf 16712122600)) (node (node (lf 10478164980977407000588) (lf 1144021520219095098) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575611) (lf 9150512901047276126260) (lf 12953575611) (lf 12953575611)) (node (lf 1597603) (lf 846768000416923684) (lf 1597603) (lf 1597603)) (lf 3326221)) (node (node (lf 57727112241189) (lf 1409052) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 9371873833230728282170) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960523) (lf 12617924658) (lf 7449960523) (lf 7449960523)) (lf 3473729))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 8855274911780210950174) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353743) (lf 6493893499862860808200) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 1008905283517022260) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 16644407416) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 129751902421006) (lf 1663131) (lf 1663131)) (lf 17114816747)) (node (node (lf 8191210140627843104910) (lf 1080973874818842696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 123157785346106) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 127554355527716) (lf 15906676933) (lf 15906676933)) (lf 3522845)) (node (node (lf 57728185999369) (lf 16107044892) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 9371846814931498893376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441600868452) (lf 1044949475376562256) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1342130965958639626) (lf 1008922871206674460) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15906611409) (lf 9371873840927309676616) (lf 15906611409) (lf 15906611409)) (node (lf 69826572574823) (lf 8781713142954398154832) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476770955) (lf 98966985670684) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 9372080983420424912926) (lf 7583834161) (lf 7583834161)) (node (lf 117112082825364) (lf 1044909887320424456) (lf 117112082825364) (lf 117112082825364)) (lf 66528306045013)) (node (node (lf 2080563207) (lf 13826023502) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 1117015864433901664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 103365100175396) (lf 1827023) (lf 1827023)) (lf 14093884496544902398014)) (node (node (lf 88255274414891845003001860) (lf 1135039060579942512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 123159127523406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 12617859114) (lf 66528037642313) (lf 66528037642313)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 9371702681051725103134) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 9298240000213807661152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718443)) (node (node (lf 2080497675) (lf 954870333990141982) (lf 2080497675) (lf 2080497675)) (node (lf 102816485367955) (lf 9371783751342576058408) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826967) (lf 81373255860236) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 8264979113515059462196) (lf 139100905971885) (lf 139100905971885)) (node (lf 106994141370981130044981282) (lf 12617777268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 1324114368224616482) (lf 1116979577059786780) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893181639) (lf 139654083887216) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803241) (lf 8560226095687728234544) (lf 136905372803241) (lf 136905372803241)) (lf 3277113))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 9371756724247253647390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 116011228954686) (lf 62128917192783) (lf 62128917192783)) (lf 62129454063665)) (node (node (lf 5435940873) (lf 136350985551907) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864357) (lf 927840490828185652) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007643) (lf 792711603501269006) (lf 1007643) (lf 1007643)) (lf 8523849851)) (node (node (lf 1302559) (lf 1080969471201902627) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 8560081973902582349860) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 31338833174537) (lf 837768490630152220) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 9298167921729048674362) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 12617416760) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819193999) (lf 7379562407478526738462) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 6567707497755597504520) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 1116991671687872547) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314856) (lf 954865387127341114) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8389402717) (lf 90169885884436) (lf 8389402717) (lf 8389402717)) (lf 9372081034555501134010)) (node (node (lf 15100813471) (lf 1008922871206674467) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421857) (lf 139650460008506) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455)) (lf 3473695)) (node (node (lf 128104447402149) (lf 864793387331960860) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 9150512907644345892928) (lf 7181295691) (lf 7181295691)) (node (lf 16980484331) (lf 13960183888) (lf 16980484331) (lf 16980484331)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 1117024657037197340) (lf 15772000427) (lf 15772000427)) (node (lf 14832672909) (lf 9372081006510169096264) (lf 14832672909) (lf 14832672909)) (node (lf 69826438291535) (lf 8781713156148537688168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624270987) (lf 116559171977244) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 102265856147496) (lf 16174686381) (lf 16174686381)) (node (lf 974931) (lf 1044938476770623496) (lf 974931) (lf 974931)) (lf 64328208916533)) (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (node (lf 9224227824150619963546) (lf 1144050656337707128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 11141382182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889967)) (node (node (lf 125905692598437) (lf 1144050655733727352) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369576645) (lf 139651802185806) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487820840) (lf 801737494453698608) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 864785697058848798) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 9372081032898448162936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718415)) (node (node (lf 10671480971) (lf 11275624488) (lf 10671480971) (lf 10671480971)) (node (lf 837768498751226002) (lf 8855301938875533361192) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568218308758) (lf 7674638245168773726220) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 66528306077753)) (node (node (lf 3959676955) (lf 16913031292) (lf 3959676955) (lf 3959676955)) (node (lf 1135012671898681516) (lf 7600923348458071916596) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 13154648132) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 11342766215) (lf 837761893560287260) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 7600923351756606799930) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 8707908134668730171440) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 12819243179) (lf 113260301500446) (lf 12819243179) (lf 12819243179)) (node (lf 6510223433) (lf 14161674320) (lf 6510223433) (lf 6510223433)) (lf 132507192107241)) (node (node (lf 5436219405) (lf 139651064365182) (lf 5436219405) (lf 5436219405)) (node (lf 11363716797751741530132) (lf 1144013272942362676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2056413) (lf 846774596010393614) (lf 2056413) (lf 2056413)) (lf 8523833459)) (node (node (lf 10551960982613777367054) (lf 1116998268757762112) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 9372026952319524274228) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 1044925280483213348) (lf 7315693637) (lf 7315693637)) (lf 3227925)) (node (node (lf 26940786647049) (lf 1135006070465789980) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 9372026955618059157562) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 13959299128) (lf 16846250155) (lf 16846250155)) (lf 3293509))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 16040583335) (lf 9371810767442782191646) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 90169080578056) (lf 1745107) (lf 1745107)) (lf 16846348531)) (node (node (lf 46732801122309) (lf 1144021519816441908) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 1144016571477246010) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 846773496901402644) (lf 8389369885) (lf 8389369885)) (lf 1711436586065756268)) (node (node (lf 303139) (lf 1080980466318344259) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 123158187999296) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040927463) (lf 11140530214) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 97318121808009) (lf 1116994970222805020) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925323) (lf 8855392024062220468288) (lf 1925323) (lf 1925323)) (node (lf 16175177957) (lf 1071986466303623276) (lf 16175177957) (lf 16175177957)) (lf 3539279))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 1044931881915957412) (lf 1080973869248479260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027415693) (lf 9371954901322555981888) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 129755123646526) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 1071953479747289230) (lf 9150539910550412492830) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (lf 66528306159701)) (node (node (lf 12147925125) (lf 12885426211) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124557991190806554) (lf 954876382243618894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353237) (lf 936852086518841364) (lf 16980353237) (lf 16980353237)) (lf 139105000063164)) (node (node (lf 1368227) (lf 1080987063388209219) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 116561655005256) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 114360350015526) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 8633913990596238000266) (lf 92369580261406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963874826322060) (lf 9371954912317672259668) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194347) (lf 15838642284) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946263563) (lf 138551552344092) (lf 1946263563) (lf 1946263563)) (node (lf 132503030833321) (lf 123156577386536) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 127552476479496) (lf 974871) (lf 974871)) (lf 8523817079)) (node (node (lf 10805764233) (lf 16107044899) (lf 10805764233) (lf 10805764233)) (node (lf 139101174472891) (lf 116560312827956) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095056) (lf 11812470832) (lf 123709958095056) (lf 123709958095056)) (lf 1148553160883421374)) (node (node (lf 6641602578041397330052) (lf 10603446300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182341) (lf 139652204838996) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 96764808331312) (lf 136904835915977) (lf 136904835915977)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 1144008873956327454) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 1826976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946225)) (node (node (lf 13892706439) (lf 107214464712756) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 8855446054063609479208) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 936852085981970444) (lf 8120967257) (lf 8120967257)) (lf 13872496542763149099064)) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 9371810779537410097204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 1310836) (lf 1925315) (lf 1925315)) (lf 3195149)) (node (node (lf 26940786663461) (lf 1116985074618007580) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 9298023806540972556346) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 130853695766576) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 16040468647) (lf 138549069316126) (lf 16040468647) (lf 16040468647)) (node (lf 16174948559) (lf 846753704886501384) (lf 16174948559) (lf 16174948559)) (lf 132507057856721)) (node (node (lf 1225023082331209736) (lf 837768497676632116) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 103366241173652) (lf 14228488276) (lf 103366241173652) (lf 103366241173652)) (node (lf 2056403) (lf 7674701296663068655630) (lf 2056403) (lf 2056403)) (lf 16980599019)) (node (node (lf 105014166282383) (lf 1144019869408149568) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 109963645616186) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 12617809956) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 31339370061833) (lf 13825064988) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314408036) (lf 936853188714823742) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1117005965339246620) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 9298276011418640646208) (lf 14832771269) (lf 14832771269)) (node (lf 9298240007368016167084) (lf 8707908152260916215888) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033517067) (lf 107212987154460) (lf 5033517067) (lf 5033517067)) (node (lf 4362477609) (lf 9298239963929923944478) (lf 4362477609) (lf 4362477609)) (node (lf 120960574963908) (lf 96766150443016) (lf 120960574963908) (lf 120960574963908)) (lf 68727597867109)) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610995) (lf 1117009267364134996) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 127553281785876) (lf 1040479) (lf 1040479)) (lf 139104060407996)) (node (node (lf 10773132748219717271556) (lf 1144037461594194016) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 846773498377797674) (lf 1908841) (lf 1908841)) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 8855193846986918133790) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (lf 140203907735759)) (node (node (lf 11610988677) (lf 878304192522305566) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 7010402336126691033100) (lf 1728663) (lf 1728663)) (lf 16712130803)) (node (node (lf 10067542152) (lf 16643981347) (lf 10067542152) (lf 10067542152)) (node (lf 106115557138605) (lf 138550545711156) (lf 106115557138605) (lf 106115557138605)) (node (lf 843877) (lf 1310776) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 8412526040113556504708) (lf 954849988058529820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 139653010145376) (lf 6912811079) (lf 6912811079)) (node (lf 136904835899561) (lf 103365905121328) (lf 136904835899561) (lf 136904835899561)) (lf 3178809))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 8855247890182446678046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 14161362986) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761)) (node (node (lf 3288457229) (lf 116559776604244) (lf 3288457229) (lf 3288457229)) (node (lf 64324987412517) (lf 9372080988917983051816) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 9396191244) (lf 761883) (lf 761883)) (lf 16712122600)) (node (node (lf 1279072873654468628) (lf 927847087293972544) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691405471) (lf 9371873829932193398836) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 31339370061863) (lf 131952938975260) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 8265096210403906191418) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 11946328114) (lf 7449960491) (lf 7449960491)) (lf 3506497))) (node (node (node (lf 4899020807) (lf 3219847) (lf 4899020807) (lf 4899020807)) (node (lf 12819194023) (lf 9150422816960100646942) (lf 12819194023) (lf 12819194023)) (node (lf 15101206729) (lf 846754804398145544) (lf 15101206729) (lf 15101206729)) (lf 1085498367919587504)) (node (node (lf 12013707411) (lf 1008905279020490804) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 16912842876) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056347) (lf 9530408974) (lf 2056347) (lf 2056347)) (lf 17114816699)) (node (node (lf 8191210140627843072142) (lf 1117002671837872200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 131953878499386) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 11006804004) (lf 15906676901) (lf 15906676901)) (lf 3359007)) (node (node (lf 89464347826477860678565896) (lf 16643981340) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249747592) (lf 7822347334334842257472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091627) (lf 1062963873886077008) (lf 139104396091627) (lf 139104396091627)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 1117015860944044060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832771213) (lf 8265096218100487585864) (lf 14832771213) (lf 14832771213)) (node (lf 62129856897103) (lf 129756331606096) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13624254603) (lf 286748) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154984) (lf 11544100904) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 729159) (lf 74774575775752) (lf 729159) (lf 729159)) (lf 66528305913909)) (node (node (lf 1252017190627065862) (lf 14227767331) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 7010609527555859234970) (lf 1144037462198173792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2089183) (lf 855774099891798052) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102)) (node (node (lf 10773348927598900822020) (lf 1144046257687216240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 131955220676686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 104465013653546) (lf 66528037642281) (lf 66528037642281)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884139) (lf 810742501530304542) (lf 130304812884139) (lf 130304812884139)) (node (lf 100948774286038799349235726) (lf 9372026976508780085344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943823)) (node (node (lf 2080497671) (lf 1080971123556745246) (lf 2080497671) (lf 2080497671)) (node (lf 133603213615283) (lf 7379562412976084877352) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023623) (lf 10738565132) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 2080612379) (lf 16912449571) (lf 2080612379) (lf 2080612379)) (node (lf 864795044787683500) (lf 9150422829054728552500) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1892581) (lf 1540256) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 10847144904496058220550) (lf 1134993975837704220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 138555109113976) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 8707800048277673082928) (lf 132506789159081) (lf 132506789159081)) (lf 3309881))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 102265185058846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 1728700) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510795824)) (node (node (lf 5436219407) (lf 136350985904248) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864341) (lf 1008905284121002036) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 846773496498749454) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615731)) (node (node (lf 10551960965571011592206) (lf 1080969474624847936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 9298167918430513791028) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 96768029491236) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 57728185999399) (lf 864790088797028380) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 9371954898024021098554) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 1540152) (lf 16846282987) (lf 16846282987)) (lf 3195205))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 16040583339) (lf 7600923336363444011038) (lf 16040583339) (lf 16040583339)) (node (lf 1080987069898670280) (lf 666607515399782408) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085497268139327664)) (node (node (lf 46731190509587) (lf 1116991671687995444) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405189058732695604) (lf 1008908582655885370) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510321693) (lf 93468420816916) (lf 6510321693) (lf 6510321693)) (lf 2072701)) (node (node (lf 123708011454623) (lf 1008922871206674499) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 109964048269376) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 96768163708966) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 97318121824393) (lf 927843783054671900) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214667) (lf 9298086860234290741312) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 1062977068025610344) (lf 139104127639725) (lf 139104127639725)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 102815948431499) (lf 1144046255204073500) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906414733) (lf 9150593980134220103758) (lf 15906414733) (lf 15906414733)) (node (lf 13503584177088541573222) (lf 129757942218856) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476885643) (lf 116561319460892) (lf 11476885643) (lf 11476885643)) (node (lf 12953460905) (lf 105564391079976) (lf 12953460905) (lf 12953460905)) (node (lf 679959) (lf 12617580552) (lf 679959) (lf 679959)) (lf 112434528969722038816768052)) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 102266661453876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 792727003643379754) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 99517145063557) (lf 1144050657881211000) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 801737498480230448) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 954857689606422558) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 116009215295500) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762366017742)) (node (node (lf 113810124955787) (lf 13087604776) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089973376486105250) (lf 9150449844055423057960) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510288981) (lf 96766418878476) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164312)) (node (node (lf 10671579283) (lf 17046683683) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1071971071261786192) (lf 1990887) (lf 1990887)) (lf 3424519)) (node (node (lf 15503532199) (lf 864783491727163420) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 8781695110963702595632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211583))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 11879669903) (lf 116558836432926) (lf 11879669903) (lf 11879669903)) (node (lf 7583965257) (lf 1728628) (lf 7583965257) (lf 7583965257)) (lf 132507192107217)) (node (node (lf 5436219401) (lf 12080021539) (lf 5436219401) (lf 5436219401)) (node (lf 103915996995749) (lf 12483657786) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810587) (lf 855761998687174670) (lf 1810587) (lf 1810587)) (lf 8523833451)) (node (node (lf 86441664369572064459407374) (lf 1135012667535654947) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 9298276004821570879540) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 11006312484) (lf 7315693605) (lf 7315693605)) (lf 3293461)) (node (node (lf 57727649128485) (lf 1144013269854748700) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 9372062984415078187066) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 15570108472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 16040386703) (lf 7600959365160463040542) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (lf 16577880243)) (node (node (lf 10182981059645083369476) (lf 12482723875) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576115755) (lf 954873083708735560) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 792714906062684180) (lf 15101305045) (lf 15101305045)) (lf 1711436586065756252)) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 131954281152576) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 882808892198256678) (lf 16577798375) (lf 16577798375)) (lf 3227941)) (node (node (lf 128104984289445) (lf 1135009369000722460) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663115) (lf 9150539929242110165056) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 15839232108) (lf 132507057823917) (lf 132507057823917)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 8560081976655523119240) (lf 954876376337989660) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906463941) (lf 9150666030031676768320) (lf 15906463941) (lf 15906463941)) (node (lf 139104127590573) (lf 127556503011396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369614) (lf 9298113863140357341214) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 102762974726248130400632900) (lf 792708304966385672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415253)) (node (node (lf 14295408773) (lf 12886237248) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 1117005968829251662) (lf 105016045559987) (lf 105016045559987)) (node (lf 2072797) (lf 103364026073108) (lf 2072797) (lf 2072797)) (lf 139104999932092)) (node (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 6862945487022662680606) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791052) (lf 9298239993616737894484) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 140203907735783)) (node (node (lf 1946263557) (lf 10940039198) (lf 1946263557) (lf 1946263557)) (node (lf 132504104607917) (lf 131952670539816) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038938879508502) (lf 6493893502061884063756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147495)) (node (node (lf 10805747849) (lf 16107462768) (lf 10805747849) (lf 10805747849)) (node (lf 103916399665325) (lf 123157382692916) (lf 103916399665325) (lf 103916399665325)) (node (lf 1013431976714698912) (lf 11946688562) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9408965512754617893054)) (node (node (lf 8412526040113757855906) (lf 837756396002066460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915945) (lf 11811618864) (lf 136904835915945) (lf 136904835915945)) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 14161313828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856913489)) (node (node (lf 13892837519) (lf 1409059) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579237) (lf 9150593959243499175976) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901705) (lf 12617613324) (lf 8120901705) (lf 8120901705)) (lf 16712122600)) (node (node (lf 837756402512576650) (lf 1116994970222805027) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1432213955031851066) (lf 9371846808334429126708) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1925283) (lf 6494001601647080685604) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 31338833174565) (lf 1134999473395925020) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 9371810782835944980538) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 11812110384) (lf 7315742795) (lf 7315742795)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 12819243151) (lf 139648580960286) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573321) (lf 7010393326728413020168) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856689)) (node (node (lf 1543675923) (lf 864790095440904244) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 15033794656) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728667) (lf 104463134605326) (lf 1728667) (lf 1728667)) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 1144021520621748288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 113262180548666) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 104464611000356) (lf 15638241477) (lf 15638241477)) (lf 3473693)) (node (node (lf 57728186064937) (lf 14227767324) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044949476249747652) (lf 8855337980866691924032) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639371844329750628) (lf 12752224318) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 1342104577679573002) (lf 1135020364117164060) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15906513093) (lf 9372062987713613070400) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 8781695128555888640080) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 92369915805724) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 9372026940224896368670) (lf 62126769446953) (lf 62126769446953)) (node (lf 990909030104334484) (lf 801715504221143048) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727597867093)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1144030865128407124) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 129752305074196) (lf 778271) (lf 778271)) (lf 2089087)) (node (node (lf 10773348927599102173218) (lf 1144037463741677664) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 8560081977201117233194) (lf 62129454243913) (lf 62129454243913)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 9150341752166807830558) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 9372081013107238862932) (lf 61028331806735) (lf 61028331806735)) (lf 17114734831)) (node (node (lf 94567463469188) (lf 900809546275553310) (lf 94567463469188) (lf 94567463469188)) (node (lf 32439150206995) (lf 7084387486198430908456) (lf 32439150206995) (lf 32439150206995)) (node (lf 1827015) (lf 7674485122781442850828) (lf 1827015) (lf 1827015)) (lf 17114800375)) (node (node (lf 10738647176) (lf 16644333688) (lf 10738647176) (lf 10738647176)) (node (lf 139101174472885) (lf 139650057355316) (lf 139101174472885) (lf 139101174472885)) (node (lf 876645) (lf 104466222415934) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 1368103) (lf 1008893184392282140) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 136355548954736) (lf 6912860231) (lf 6912860231)) (node (lf 128108474212521) (lf 12617908272) (lf 128108474212521) (lf 128108474212521)) (lf 3211577))) (node (node (node (lf 1006706695) (lf 3441009) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 9150395795362336374814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434569) (lf 116011094638640) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729)) (node (node (lf 5435940877) (lf 123156846370912) (lf 5435940877) (lf 5435940877)) (node (lf 64324987412501) (lf 12081004596) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 10738581518) (lf 1007691) (lf 1007691)) (lf 2040040)) (node (node (lf 1279072873654468620) (lf 954868685058244672) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200686117051) (lf 8855392017465150701620) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 91270471270436) (lf 1876069) (lf 1876069)) (lf 3408145)) (node (node (lf 26940786663433) (lf 139649520484380) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754491495030974873608) (lf 9371900854828492554298) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7181262891) (lf 114361826410552) (lf 7181262891) (lf 7181262891)) (lf 3522881))) (node (node (node (lf 2751537157) (lf 3375485) (lf 2751537157) (lf 2751537157)) (node (lf 11476983951) (lf 9297996769550045495326) (lf 11476983951) (lf 11476983951)) (node (lf 16174948553) (lf 7010402333927667777544) (lf 16174948553) (lf 16174948553)) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 17047060606) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956932425629850) (lf 10738630676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16846315707)) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926222979120) (lf 136351925076026) (lf 175926222979120) (lf 175926222979120)) (node (lf 15369543845) (lf 792724797640802342) (lf 15369543845) (lf 15369543845)) (lf 3408159)) (node (node (lf 97318121824421) (lf 16912449564) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249731208) (lf 8265069192104676802624) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177963) (lf 1071971073140834384) (lf 16175177963) (lf 16175177963)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 1135030259721961500) (lf 12550774955) (lf 12550774955)) (node (lf 15906513037) (lf 9371954905720602493000) (lf 15906513037) (lf 15906513037)) (node (lf 69826572574799) (lf 130855843250256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403045515) (lf 1335324) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 98967321215016) (lf 11879686313) (lf 11879686313)) (node (lf 974937) (lf 9127264264) (lf 974937) (lf 974937)) (lf 68727329300565)) (node (node (lf 1237139) (lf 14228414548) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 1117024660526923888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 11007164452) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550)) (node (node (lf 99517413531813) (lf 1144046259834699888) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 136353267253326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129453998121) (lf 114360618450986) (lf 62129453998121) (lf 62129453998121)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 11544018974) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 9372063005305799114848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 5301723143) (lf 1135014319085289502) (lf 5301723143) (lf 5301723143)) (node (lf 133602810945683) (lf 7822284270745919422504) (lf 133602810945683) (lf 133602810945683)) (node (lf 1630359) (lf 792710503989641228) (lf 1630359) (lf 1630359)) (lf 1144050661371822310)) (node (node (lf 1946378259) (lf 16912769148) (lf 1946378259) (lf 1946378259)) (node (lf 1135012671898730676) (lf 9371783757939645825076) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1925349) (lf 1044939577892864062) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 10847144904496058220550) (lf 1144001175226662940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512007) (lf 139654620758136) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 8781587024572645507120) (lf 136904835670185) (lf 136904835670185)) (lf 3359035))) (node (node (node (lf 79187223900077411688054791) (lf 3228021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8707709976289488437388) (lf 105563719991326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 1827004) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368)) (node (node (lf 3288440841) (lf 136352529481848) (lf 3288440841) (lf 3288440841)) (node (lf 64324987297813) (lf 1080962878159061044) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 7674638246268285353998) (lf 1810643) (lf 1810643)) (lf 8389615723)) (node (node (lf 10551960982613777399830) (lf 1080969471201927232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 9371954894725486215220) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 97867541135396) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 57727112241161) (lf 1008905279020367900) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 9150666026733141884986) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 12751192120) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 13490004103) (lf 3506557) (lf 13490004103) (lf 13490004103)) (node (lf 16040419471) (lf 8855301933377975222302) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 666607519426314248) (lf 696403) (lf 696403)) (lf 7852679219)) (node (node (lf 46731190509573) (lf 1116999922052169780) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405189058262892584) (lf 1080966176693944378) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389369941) (lf 6567833605142233874452) (lf 8389369941) (lf 8389369941)) (lf 68727732084845)) (node (node (lf 15101075617) (lf 1008922877850550356) (lf 15101075617) (lf 15101075617)) (node (lf 106115557105825) (lf 113262583201856) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 103365233541158) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 128104984289447) (lf 1008908577555300380) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328513094792527882) (lf 9371873836529263165504) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 1071984267280367720) (lf 15906726061) (lf 15906726061)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 1135043453861691420) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906611341) (lf 9371954909019137376334) (lf 15906611341) (lf 15906611341)) (node (lf 13503521126143666995278) (lf 130857453863016) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624500363) (lf 123158389325852) (lf 13624500363) (lf 13624500363)) (node (lf 16174686377) (lf 109962437656616) (lf 16174686377) (lf 16174686377)) (node (lf 778263) (lf 7674701293364533772296) (lf 778263) (lf 778263)) (lf 112434676557187076642734132)) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 105565196386356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 103365502828586) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 97868346441776) (lf 136905372803303) (lf 136905372803303)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 1008900885134966814) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 116009215361044) (lf 131405532684431) (lf 131405532684431)) (lf 1974385)) (node (node (lf 13892706443) (lf 878307491728326696) (lf 13892706443) (lf 13892706443)) (node (lf 1089970077883973778) (lf 9298023796645367906344) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 97865930522636) (lf 5973385289) (lf 5973385289)) (lf 13872496543863466164280)) (node (node (lf 10671579275) (lf 17046986878) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 8855301945472603127860) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 15570567272) (lf 1892547) (lf 1892547)) (lf 3457287)) (node (node (lf 15503515783) (lf 927833887449874460) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 127555160834096) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244351))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 16040468651) (lf 123155906297886) (lf 16040468651) (lf 16040468651)) (node (lf 7584096337) (lf 1826932) (lf 7584096337) (lf 7584096337)) (lf 132507192107185)) (node (node (lf 1225023080049508360) (lf 12080930868) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 99517816152213) (lf 12886310976) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 936826793187803150) (lf 2056415) (lf 2056415)) (lf 8523833403)) (node (node (lf 88521357615255) (lf 1135012670153392192) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019871287689374) (lf 9372062981116543303732) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852564549) (lf 936852087592583204) (lf 7852564549) (lf 7852564549)) (lf 3293463)) (node (node (lf 31338833158153) (lf 12482723868) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 9372080998813587701818) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 15838576696) (lf 1941613) (lf 1941613)) (lf 3375433))) (node (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (node (lf 16040583311) (lf 8855337962174994251806) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 747672308692598792) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 12147925139) (lf 12483584058) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957909018) (lf 1080973873275338824) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843421) (lf 96766955749396) (lf 1843421) (lf 1843421)) (lf 1711436586065690716)) (node (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 136352327729216) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257863) (lf 936852087726800934) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 128104447385737) (lf 1144016568389681180) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 9298113881832055013440) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 15973449838) (lf 16980517101) (lf 16980517101)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 1008919572671741980) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13624713357) (lf 9298239982621621616704) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 129755526299716) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 1597475) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731336846) (lf 9371900839435329765406) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762089264516544363790356) (lf 846773496096096264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329415221)) (node (node (lf 14295670933) (lf 12885450816) (lf 14295670933) (lf 14295670933)) (node (lf 103916399648939) (lf 1008922876307046484) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 12617678868) (lf 794719) (lf 794719)) (lf 1139548160517701820)) (node (node (lf 1466531) (lf 1117015865977405536) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 131954818023496) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 129753513033766) (lf 16577781927) (lf 16577781927)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 7084306415907579953182) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970471896088716) (lf 9372026969911710318676) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 132507192058063)) (node (node (lf 1206980094170578948) (lf 13087522846) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132504104607913) (lf 136350717116456) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728711) (lf 639588116658765836) (lf 1728711) (lf 1728711)) (lf 8523800691)) (node (node (lf 87970997764232) (lf 16107044931) (lf 87970997764232) (lf 87970997764232)) (node (lf 139100906021045) (lf 131953475846196) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709958095008) (lf 12617777208) (lf 123709958095008) (lf 123709958095008)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 900806791724777500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 882808892869345328) (lf 136905372803301) (lf 136905372803301)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 6862999530218191224862) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 14966620196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913457)) (node (node (lf 927828394254614662) (lf 1409187) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579221) (lf 9298167911833444024360) (lf 31339638579221) (lf 31339638579221)) (node (lf 761931) (lf 7674701295563557027852) (lf 761931) (lf 761931)) (lf 2040054)) (node (node (lf 1279038238836817932) (lf 1144016570873266234) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432213954964701214) (lf 8855364995867386429492) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1990851) (lf 747687701855387684) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 22542605918217) (lf 1144006672784883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9150512904345811009594) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 11945836594) (lf 7315742763) (lf 7315742763)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 8264979101420431556638) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595529) (lf 76974940848136) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 3422724115) (lf 1008905279020367907) (lf 3422724115) (lf 3422724115)) (node (lf 103366241058964) (lf 16107536496) (lf 103366241058964) (lf 103366241058964)) (node (lf 2056395) (lf 127552879132686) (lf 2056395) (lf 2056395)) (lf 17114816755)) (node (node (lf 8191210140627843104918) (lf 1008916280780783688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028280) (lf 116560715481146) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 114360215797796) (lf 15638241445) (lf 15638241445)) (lf 3490077)) (node (node (lf 57727649128457) (lf 15033171996) (lf 57727649128457) (lf 57727649128457)) (node (lf 936859236700815496) (lf 9298059838636526469184) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639378441399517284) (lf 13154877508) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 1342130966965346338) (lf 1144027563506122780) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14027366541) (lf 9372081002112122585152) (lf 14027366541) (lf 14027366541)) (node (lf 69826572574827) (lf 127557308317776) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403029131) (lf 107213658325020) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 9298275992726942973982) (lf 7583703081) (lf 7583703081)) (node (lf 120960574963860) (lf 801715508247674888) (lf 120960574963860) (lf 120960574963860)) (lf 68727597867061)) (node (node (lf 2080563219) (lf 13825761358) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610987) (lf 1080987067414872160) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 9933062164) (lf 1843423) (lf 1843423)) (lf 14093884496544902529118)) (node (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 116562057658446) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 11408965674) (lf 66527500738601) (lf 66527500738601)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 9297915704756752678942) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 9150666047623862812768) (lf 61028197556239) (lf 61028197556239)) (lf 16175194319)) (node (node (lf 1171471) (lf 900827138461597726) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 9150422822457658785832) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 78074720927756) (lf 2023647) (lf 2023647)) (lf 16712130791)) (node (node (lf 10738630792) (lf 16643981379) (lf 10738630792) (lf 10738630792)) (node (lf 139101174472877) (lf 7084387492795500675124) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 127555966599272) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 1324080283297005574) (lf 1080950779503951900) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 6912794631) (lf 138554572243056) (lf 6912794631) (lf 6912794631)) (node (lf 136905372803273) (lf 104465416306736) (lf 136905372803273) (lf 136905372803273)) (lf 3227961))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 9297969747952281223198) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465225) (lf 1826872) (lf 5436465225) (lf 5436465225)) (lf 62129722499121)) (node (node (lf 3288457225) (lf 123158389948512) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 900818893063913524) (lf 31339638464533) (lf 31339638464533)) (node (lf 614427) (lf 7010510423617259749390) (lf 614427) (lf 614427)) (lf 2056315)) (node (node (lf 1279072873654419468) (lf 954870336271843392) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 792723698129174564) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 57727649128487) (lf 12080021532) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 9150593969139103825978) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 127555966140472) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 16040419495) (lf 9371783745845017919518) (lf 16040419495) (lf 16040419495)) (node (lf 16175079633) (lf 78074452492296) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 7748434236364146507923) (lf 1080971125033140276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 900822191598796858) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 846766899831537684) (lf 6510321749) (lf 6510321749)) (lf 16846250171)) (node (node (lf 12953329823) (lf 1144024269602144328) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 138550948364346) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062977070777794724) (lf 7674638259462424887334) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440927)) (node (node (lf 92919941079177) (lf 17046683676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 114361826705488) (lf 132507057873069) (lf 132507057873069)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1144037459110920220) (lf 11611234443) (lf 11611234443)) (node (lf 15906611397) (lf 9372026963314640552008) (lf 15906611397) (lf 15906611397)) (node (lf 69826438324303) (lf 13959594064) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 12953460909) (lf 7084360464600666636328) (lf 12953460909) (lf 12953460909)) (node (lf 729111) (lf 936852085713534984) (lf 729111) (lf 729111)) (lf 68727329169461)) (node (node (lf 1302679) (lf 14227767363) (lf 1302679) (lf 1302679)) (node (lf 9224227824150620029082) (lf 1144046258291196016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 103365234393126) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718)) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295834821) (lf 138552290541646) (lf 14295834821) (lf 14295834821)) (node (lf 66527500509225) (lf 11409457194) (lf 66527500509225) (lf 66527500509225)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 837764099294576670) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929432590) (lf 9372081019704308629600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040911055)) (node (node (lf 5301854223) (lf 1144021518340046878) (lf 5301854223) (lf 5301854223)) (node (lf 133603213598867) (lf 8265006128515753967656) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023575) (lf 846773496364531724) (lf 2023575) (lf 2023575)) (lf 2039929)) (node (node (lf 3959660571) (lf 16912449603) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730668) (lf 7379562419573154644020) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990885) (lf 12751994942) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1324114368157466630) (lf 11274616860) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15503843527) (lf 139654889193596) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063176) (lf 114361021104176) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 11879669927) (lf 109961766567966) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192777) (lf 14966833214) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592)) (node (node (lf 5435924489) (lf 139649520787582) (lf 5435924489) (lf 5435924489)) (node (lf 11363716797751741530148) (lf 1116991675178090548) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810635) (lf 96766553096206) (lf 1810635) (lf 1810635)) (lf 8389615675)) (node (node (lf 10551960982613777399822) (lf 1116998268757737507) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 103365099323428) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 31339370061861) (lf 1080962874132037660) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 9298239979323086733370) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 13153894456) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 110512261111943) (lf 3539325) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819161231) (lf 9298023791147809767454) (lf 12819161231) (lf 12819161231)) (node (lf 680003) (lf 10738532360) (lf 680003) (lf 680003)) (lf 7986896947)) (node (node (lf 46732801187861) (lf 1144013272338382900) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695592) (lf 1116994973712973882) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 6241820701) (lf 792714902036152340) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347548)) (node (node (lf 123158188531870) (lf 1080980466318344227) (lf 123158188531870) (lf 123158188531870)) (node (lf 869299194305052832) (lf 116561118134336) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449927719) (lf 1044926379994841126) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 128104447402121) (lf 1080966172666970140) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695947) (lf 8265096213702441074752) (lf 1695947) (lf 1695947)) (node (lf 139104396091621) (lf 15570796648) (lf 139104396091621) (lf 139104396091621)) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1144050653250650140) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472298791108) (lf 9372081009808703979598) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140203907735787) (lf 15570206824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 131952334995484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 113260972589096) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 104462731952136) (lf 974919) (lf 974919)) (lf 2023543)) (node (node (lf 10805764245) (lf 15033172035) (lf 10805764245) (lf 10805764245)) (node (lf 106115557187765) (lf 109963242962996) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457348688) (lf 11409817642) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443547838)) (node (node (lf 125906229502117) (lf 756691601501437980) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 136353669906516) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404873) (lf 936845484885475376) (lf 132506789404873) (lf 132506789404873)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 130304812916909) (lf 1080958479173025822) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297862) (lf 116011631378500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946281)) (node (node (lf 10671480967) (lf 1080956277062393896) (lf 10671480967) (lf 10671480967)) (node (lf 8929061900174174208146) (lf 9371810772940340330536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901717) (lf 936825693676175372) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466033208)) (node (node (lf 12550660251) (lf 17046683715) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 9150449850652492824628) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 15839002732) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 1035920284480454790) (lf 1008898681950502940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 8855301948771138011194) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 8781713125362212110384) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309887))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 12819243175) (lf 131951999451166) (lf 12819243175) (lf 12819243175)) (node (lf 14027448521) (lf 5239505895649074839560) (lf 14027448521) (lf 14027448521)) (lf 132507192074449)) (node (node (lf 1225023082331226124) (lf 12080144436) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 103915996881045) (lf 13423181896) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 936852086116188174) (lf 1826971) (lf 1826971)) (lf 17114833147)) (node (node (lf 88521357615247) (lf 1135012667535679552) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 9372080995515052818484) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044938478649671716) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 57728185999397) (lf 12885426204) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 7600959383852160712768) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 15972810808) (lf 68727060930667) (lf 68727060930667)) (lf 3408201))) (node (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697633505422) (lf 9150485867354883948574) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728659) (lf 846767998537875464) (lf 1728659) (lf 1728659)) (lf 1126035163082014898)) (node (node (lf 14295408787) (lf 12482797626) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 1117002670294368328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980386013) (lf 103364025581588) (lf 16980386013) (lf 16980386013)) (lf 1711436585663037532)) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 106115624206496) (lf 138551351017536) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257831) (lf 1044938478783889446) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 128104984289417) (lf 954868679756480540) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 9371900858127027437632) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 1540212) (lf 139104396091565) (lf 139104396091565)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p33560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa441b64f958d1e1afa7c9c4c309e614727c8c7111e621472717c51506b238ba247c107091d3e3e26285910d81146626084570a313e3623e84ec9f1715fc2dd408f811e00827c4c49f079d3e1e27e8f8588de148a7c1c5a70a963e062f586e30e0106962b381a49e0b04cc36883431dbf052c76f8f049eff052c76f8878869714541a54f7d8982116428d434b869638ba7bdc503091d3d163e187cb10f620743b5881b1e8a0552765c4791d951dd63e787749ef31abc355854a9eef13fc7bac6e50e093dce3e187cb10f620743b5881b02aa132c28e4eeb9dd60552773cee710f10d963e183649ee314547b7c3551db93db6289835302ce13ac38f4f3d9e7a1daa7b5c6e90dce152a33fc47d0dce19fa7b4c5130dd60d643924f6788f214042474f6588f2123a7b1c39709153d861fb84209ebf13c428387c3102621b41b4851f0c9e1bf27aec0a102993d6e23c848a9eb3207440d42b981d60ae27abc13702953d5619d83689ea7144c1ad862d0e453d4608e83b509713d3e27f87049e9b1dac7a5c87b1e931f0c1b44eb78af2158c75b4f478c1a19527a2c4970a393d0e6e48d63058a374a7a0c6310c6a152a79fc62d0e393bfe23a8efe8c4b1b5c37d461f8c3e18942a54f3b8a163cea79ec87b10253c162858f049e771474409887b1e0b1dac43c8f049e43142c7904f0789f23c1a792c50f1e493ce67148f3786ce3cd640d881d0f953cce2d786ca9e63204c797c87b10f13cb606481489e571b94794c5050bfa1c1a793c0f71e193c1e1a08f069e23052c78887669e4b13ec2934f238e2221e443d87c306cd3c862788ee51e1221bc24a8871102a147278fc50f1ddd3c761d883ea9e3721c44374f198a1a0cf409c81549e2f21cc3ff84889e2b20547144f1390063c4640e88750df53c3e37d8e4f1c511ffe43087fe9e1b13dc785c4750976122472b8e289e13142c3688ee50e2221bc438887c9e0f142c3688ee510de21c43b6887d1e0b055425187109e070d5c38f4f018dd61ab4289834d0e3d3bfe24487ff10c21d8c0a54efd82de3bee08b81289df315e438e4ef78df61474727ce4f10dd3bd605b80e08ee720743b94ef39ca2052a778c8710ec13bbe27f85269ddb01a40704865903620744324eeb86ce3ba63b58ee790f61f0a772c6d10df53b8e0a58ee18ed63b7e43d875e9dbb045c7174e758a1e39d276dc6ad0d8d063e01a818e9db314041cb848c8b1316242c384b89d6b060c2c48eb49daf08642a54ed5842a0ce2769c5630b7117462e88091046a088a75dc1870cf63aec0df4ed18b963b3202ec05d09713b3e3bc886b0f593b3604482108c3715dc30d4ecb89f6123a764c5b50d910e561c283949d8f10a43bb47d990221f62762c7810eed3b0e20c84ec9d83171c2f34ebf876a008275ec085014d0e4e1c2848307253aee00a82c09d730cf45224e27830e389a75bc6590b753ad603281be906321644184eb3828605040104eb186920c4a3a1c86b0e853abe28287049d5b1e443c281b28e4f1c9c00341b182f615dc0d84eab82820c5a42ac8551d53216441d4ea7870a157424183949d4b105c20284ec8f3f21a43cf4ea389ce1092750c7a110b21e42385c531106e21a441047038e0613643854e9f80ca12e274ec5790b75215e2bc85b88faf1f5c41fc84510ad1cb604282110f221cb43d082ae8e53171c0be87288f1b1e3443487d08e5302142f288370e521e3410847378e6e20fa3c0c8690f013a6e0c080490ada06a274cc8370bc91e1639687849d2f3a5c2e38795105714c439b882a887b0e2c030843d0b060eea74bc5c7041d3a561498e938f0221a43cb4e91810a08323d1c7830f1f21ac3c7472f8e5e1e8a747c79f10d21eaa746c4290e813a2e1c480490ada0e923adc17b03611cce07d87330eb510a6434878c884710a426b84229d130fec2124e87814e3a1641e874790221d1a741c7451d0321643ea4e7f830201242b681a69cfb20ec3bdc8590ef5064e2ad8031032539ee3a087d1014e03dc1ca48258e5a20942984e798bca39de3c68869106d39d627d8524836705f402981b29ce703840ab874b1ce321ec3b54e6f8aca16da736c5690e0139660278e589513081c10085670b6d027604e84ec945b025404c84ec94571a8c3608a2986d6217c43087c68b8317045148a7f0b2629f23f1c8510fc517062e08a2d0b2228aa2e0c5950b2e2a222dfc5c10a6616fa735c479097139a628785269ccf143c23083f7088139962888e429cc7024411480ac9cc3175431d4e5f8dde1bb42a54e5d8c0a05b472dc13d004139662ba81b48bab17542e984ec9caf20543fec8710ff9395609e809e9ca713cc0a4851b1ca31d84727c87110291fde1ff84468e731ce43fb4e4d820e04aa24ec4a3093a1c42725c51107620fdc22f84409c93085414a82849c8f1b9410a83290631391628784651c870ec42224e418dd61c8271fc50f08d613f42914e3d8dca1c2271dc3f7083d38e613a831898f731ec64281d3191138de28681390dba055c71ac7111c671dcc40e8882862b04dc17e4313862a13ac1894e318ae6172c30e4605823604ec0b6460385d60d9a2f8c5f10c06152a2f9c5f30c0a152a717c13f02cd38b62598e2b80fa0fa26f9c6450c8237ca714c507097613bc28e40938a0e142460d408f811e024c2764e2781d60af2712c179031d) (ReplayFast.packedGroup 6 0x2b6c7f78f8515d93fbe19f8aec9f0b1b7433b84951e452c2e817836295ff207c7ab87698f9e1da2396cadd06ca2a4c3968aff1f0a2c2c5724f8595d2141c36f85131fdd2bfe57f8a928a4f18bc2934aff95fe2c2e27f8f9e95ff2bfc5888af716321b7419f8677092a12ec7918b0b05d2123c56b4aff85de2bfc5798fb116252bfe1778ff08e5b2bfc2898f850e593cfe36f8f3e8e5b2a4c1b28add0e5a2b927e8c6df1cc92bfe549836515ba1cb47e88aff16022bbc1778fb18a163ec27e8ca9306ca2b747e8901d20793e1627f8f849f631b747d84fd195ee2be47e882ef0b2e13141a0828b145540f65888b130b2e131417786a30dba0cfc81dc6c110b6405e43d850b10f21c427e8caf3091628da396c5070e5a144c36f8fd115fe3fbe1778f93103620743e58fef06cd3f4628384c11e7e1a7c57482ef1f26165c81c4e658a2618b47324f3f8a263cfa396c72d15fe2c0457784c30ced1cb628384c1207619dc58c82ef1fa119de09b84f30a0e1b7419f851d1026205440d887b10e220743da88790ec21f2c17e82ff0e221c4c7ab814d202e05fc07386770b961cb23d0c8590f4140ee260850715ee2be41778f930b2e1a8c81cc8650d8140de36f90358a261ab479f503389e61b74812c13706863cee79d8e35892e125471a4e7389861b741a18f3a9ccb0d6c3904e438a2a136c1ad816695a3037c0f180dc8a4f14540628e42890f11d4243448b8a2a13fc0b8852686cb2b7473284ff09162a4c8128ffd06ca2b4454986e51ce6143c27f852305160d8c099850d0f8621ec3b58157016e11845704e7386763f84576436595262b7473284ff1ffa122c1b282a905163694568c2e9159911a60378c8a86cb0d0427f850f0a4611247fe81330a1a3e7c234828b06ca0ba45678ad100de02dc7394365826614341b2887b0ed6055c05b8ae09dd3143477450318a1a0dac3e187c710f621843b5885f02aa128c360502f9de21f12816c8490ca940ae177828b06d540965748e650a1e13fc291902505522a4c56e902985160bbc6d24afd95260bbc14585bf204e2bf42cb8da0a04f164c6de502588de3992811c5951b79407627f850f1f0940361d483ce9ccb39945724eff89ee3bfa732d00d1cca12ec549848b15ba4074566848f15c53996806848b15ba3994549502183020b8280fc6cb0afa12e2732d01d0dca2b341938e651fb33b6c5764e6589e6143446388c91fb22b9c28e881b103a214c409887b10f21dac1468133068205540ab84a3015e1c54306861515c21444732901f09660fdc223501f918e23247ec8ae70d92162c80f4e658892115c732501f8cae17747eb501da03a1b9457683571fc1407627981330a1a0d047a29016a03703dc0a5500585c24014171501981ee3bfa398c00710221cc2808c6e5202140368068ae8a02f0ba41b3501586820d9a809c14307f613b2806c48b15ba05440bb900ca0230d5c7ed4fef86763fba807c6590e05403654982ef1a55402e0f48c78a0132054803c8710ec20532802c045034d400e07880a1029140061938d329fff217c4308fe48917122c7b78a34900720744014a39948228e42878a930a460a2c2378a3f0552164c6de8e3f0b7d1d563e787548fdf21ec3f74ffd8dca0c9c3824ffb85de2ba27b7c50f02e23dba245c48b14693f6e2898fee89173f6c1938acd09162b927fcc4d10992052a245c48b15b92c0e166814a891713cc2838a9305d204fc28a811706aa05b406280b9017e0a2c1b687cb103a206c28f8e29160611e4281848b1ef60e2402380ff118e0082581c45316053dee23c8f7a9fef11d425f80f70d2613dc2444f6388f23d8a76cc4791db13fd62cb84c500de0ea422783ce9fe7141c7c98f350c053f7e28384f31fbe3fc62838fd09fdf18b43904fed8caa213e428884e9fd712dc3634fe98a0a17f43804fe78d5e16762ce86c49fc714143804fdb9fb63f8c51a4fe58f8e0db27f1c6e506b204fc18c813f06b2144c08b816d04ea39027f0c5130d5a1c7a7edcaed15ba3f6c51a4fd98e063f643634fdf85160db43e5881d1036147c7148f7d089211742298b0b15fe2c545828503072e17f471d4fdb86aa2b94372813f06320c5c0c3851515263f6c17488c9159a045c158816d091e02bc04b8ae3051638a440f87cf0eaa02fc062802115c2040c7eec4531ddb3bb40954fdb827e14542858a93022e05b406284f315c20a2c2298fd30a3d123e23c8503091d39967328ade98f735c40f48c7a9fb317dc2f58f789faf14143834fd585162a4a7e9c81b103a1f2c1b64fd19f26206c40e87cb1f9f0a2c1b64eeb8a1a3baa7e6c479091d3f2e78d87c49c6b142c71a4fc99f521afa791c50b1e4504263688fc68203042408080209f8f1a3c7d24fc58b220f3a7e1c29f06f13f061fb84ec9f7f13a42134f918a0e13c43688f909f7b03dc27b86931dfd3c463478f109f771d9c40e88749f731b5c7dbc68f0df53e267c486ba9c6b38d40aa4f998a263e627dac4750d1a12227d9c3b900fd3ec6351833f1e453ba60aa8ee906d53b9e77383689f5f032c1b44fad81e2052a7d5c8710ec2052a7d4c7fd10b93e9e3518f089f4b141c26184f11ded1ede43887b69f4718c47d048078752129643d880709493e8635886b30a953e7e28784710a453e763e787cc9f3722043fac8510fe93e6636f871e9f2f)) (q (ReplayFast.packedGroup 6 0x1a4c7e45089899a1c3a843c4d10e21087e10f83188c43152c1fe8621087d42162e1854f0b361794410882ea1071b44840c6a30e1d41fe09f816ca0fb1774329507b8dba41e63518710a0ef1a8c7c85075875210ca839c5990fda20ba838c68d0b223e22837c3f909d941b63178442a0d713bc3468e291cae1212834c4f30a3a04cc40990679ce2054a832cee102a5418e798851ca0c31ff440a851ca0bf121c3fe88150a351ce639c8852a0a34144392505d8236008282dc6a320b31b44388505789d2111a82acff90df5414e1ad8fe0a0a3183421b4f0f9e1e0fa2827c58b0d9141361fb843ea0970ea421b5049899e10ca823c51b1cae1222822c11b01dd40c636f8720a0331cc44044f9389f218927bec6bb093e0f227b9ce71102614827a8c6df0e393d162c582089e1f12cc3644f0b8d920e3c2c583c89e0b1d7c0a54ecd8d3e1b2274bc3b107c93a460788f669cf700e401e848c9ce7016c25c4e5d873e3d6a72cc4fb0a45394e1c28e7a9c6f1424818487b82fa3a5a438c4f7203121ae2788f0e90d313e478248618a0e3dca42fc5071e89216628a8e5c90a3141c7294847827239ca422c4ef1e1521061a18e369073141c7be418f8ac2063a41ac5071f2520a628a8f50904f05ec76648238ab20e5240ec1d51cb11f3e0be8e90832705e40c941578a1a055a0d7c17b035d14862838520855f05fc15741b782f606da108c17d042108360be820c841f05f4107421382fa084a1c8c385072106360bc818c88671424219448988ea1222242c4750909147e283851e8e23142c388415b8a1a056a0a9c50d02a5056628681588e27142c389470f8a161c3a38bc50b0e2d10e62848438886f142421b44318a1210c221ac509086906460bc8190831705e40c5478b8f9e1e2a3d4c7cf0f511fae40e87ea8ea720743a94767903a1d9a3f2c81d0fc91cae42c872a8eb321643ac47af90b21eba3f6c86b0fd91f4e43587d28ef321ac3bc482190d620e202ac85100a91d4642887508e6b218439a47e990c2217a3f3c8710fcd1e9e43887a68f8321ec3f447b590f61ed239dc7c10e7520463e08846901f1f0441a47db8f821f6a3aec8110eb9044e40881128f6321143d8480b90d2202a1fac86907e91c9e4348726901b21a44204531904e14c2405c8210a61202641485308fdb208c29844d3901e134a3f5c80d09a51fa640484d28fcf202c26943f58fce0fd23aec7eb07e91cf63f483f48e771fb41fa41138eba044a02ac73d00a91cd639d8054800f1cd4003472b8e56001a821c575036b05ec0da45198a0e14620aac50d02a9146e283851a9ec714047b15041822e059a38ac50b0e293be62898ef88a4f119c2934edd8dbe3f6a15cc18705713aee28a8edc8b0f161c75d4ea780663a9a768c17d1da139062898e408fef14443fb41ab830206aa0d4c18103510e961c483a481df11fc07741a78302069a0d1c181034506fe0c181be8a4b143c29245238a1e148a246c4790919124623c84908883144422045298a1e14a21ddc38b0775088e0c2822288871444221443f8a2210fa222c5110889111e28884468e4b144c392471d8a261c72390c5130e410afe0c382be8583061c16042bd830e0af215dc187057505ae28a816a82cb14540b241678a2a059a0b4c51502d11c7e289871e8e47144c3914fe18dbe3f8233fc6b10cfd17460c285d08c0b1454302503f8b161b327c1c6c70d9a3f9c3558f8282db14540b6503d876612e2818c153099e10ca80ec3f70849403e29d85b88ed713c436886a30ed53be63598ef89ff717ac7d04fdf8b160f427c3c2d305aa355a7c2c7b70ed92be634b8af89e97143c27e846b0a493c5e14786549d5317943eacea90fa93c0e27c8f5695e71a5c5794af988ea13e457c4ef7900621d2777c50f1f0d38be099814a962f159c2dd4b0f8d5a2bd2586c6d109f21bea57ec5071ded2be637d80f71e2d2bd628986eb1e052bce27c901895e3045c717451d8a0e14723b5c4c30ed52bbe36b8fa49473143c0b88edc90f31a8c36884f90d1e1daa437c6a30da213e425f868d0ed71afc42e872d90e221bc37d467790ba1aea1b2c44b201906960c081a486c719dc76d8add15263fec56e8365026e19dc43c851315261cb41468ae509fe3bbc0b88a39067a0d8c3e1887b0ed63c6424b8ae90b2640c2396cadd0e5a21e458a8aef161d0d961b28add0e5a21e457b8af315df0aa471f8afc90f32a4c7fd8fde8f9b03c47b246778cee1cb456e8365152621e4572848b05160aa4576833f0f9921e65498af515f22bcc146848b146e0aa41a087cd86ba36ba3b0c0f1025119de56e872d06ca2a4c3b082e915b61f342478aed0a0e1b7419f8677092a12ec3888b0910f20a347a547cd8a0e2b5456c828d0dba0cfc33b8369092a1f3438887cf1109206e37186e10a951d862798add0e5a0d945498aef15e23e1458b828d06da1f143e58871103a1d8440d8f571c5203c45864af195ea0a341b687cb103a206c7148af11603140c7b14aef89e62b74283872d06ca2a4c5778f85162e403c5804aef89e6141c57a8aef201f0a347e985189fe3136c27587088fc321843f04afba01e1b32396c72d206e2bec3968fef8b5e1b32586cf7b16193e1619f8f8495f72a4c1b28add15f640745724afb95b63fbc1748afb0cee2bb257dc4bb09822bec2478ace9fdf) (ReplayFast.packedGroup 6 0x448a906c50f0a2a05da905c80f0f11482602b80c6a40f3b1c1084d61859e3582902c0271c49480e2ad91ff240339f42f251ff805a3892295c52b0a5e17928fec08504213dce05b84531ee6055a8fdc3a9089610ca676cced1a2a0b3c69551f98a063d6a313c62723ef0edc21f4e558a020fdc23185f9073e107a05dc0bb1ca947d61f08565007a0e92074c4c10896146a04ac0e9012a00828e1c4c1238547ce2608520a183114430a91f30e1e125424f851b218210c28f9c88111061fd47ac84310926146a79bc4f31e6e14728f8c84f103147be1de85b6a3db15a438151eb85ce47a607582c092cf261c2c88966a3cf15ac0d351e585420de28f1c29706f1411e25d9046a3c30bec6c851df8eaa207a153c505054d47760b78166a32f1184291514f82ea3c7a153c2a7232d39b62818e6d1eb50a9e153832f229e05d457251db826e21c28a7c32f1fc22ba419789c90986453c191832f09e6147440a8ef10ffa3fdc8ed813715b5476e197814b01e23dec571514f865e453a8ecc2fb1a3d475e1628d1490cb219436051d580fa11ca153c323065e2b6c8eb832f1f323c7c36f8721065a475457284c3139204dc27988c711922b34358869f054e2a4c176903915ce187c2fb8fbd15c540e6261859320721472153c9c9026e0dfc26184f3054e2b9c22e851b1a5620541638faaa3af0cbc7f08ae8834707e40d1401b8036042a8eac323065a46f4692414f807e042a007c00f00223e820a3c1470996053a8e9c4c30a3917de28185f70e01474621a91cf898e146a8e6c0f11db1030606080bb0041472e0678ccca3930114024848ca38f0cec3068e40a38b10a410751c389e2146a8e0c4cd086146fe7a58b1ea37b0aec33e867b0e3d46ee26c84db063146e6316872109b23d928dbced908e511162228443096a13a40b650a78b161b0272dc03f008612320b4c319214e0c4a08ec11b02d605a408e8e5aa36b3e8439151b39ed63e8e38f8fa30e4146c636e917ca35f139c20f51ad827e05a28d5c4b507d13e167c282fc823704ec08d8166a3531a5c422506189de41828d3d1090721411609d9044a34b085412851a38a0a46863048706a33f18242134007814a001a7e4c4bf1f91467625f8fbca3370854189519982820af28cbc6df0e09465633e82bca0bb047482e519397661a5c59451919cd2136c26c835321460d4c38f515d8b1645728c7c34f02d545762ee915c900f1424403516d89fa45b25accb590b222d128bac32122e946363f486c0a27317fc381447188e214a20add13902b5462e3478aee9e273c4c24451898ef61d123b5c68f0ed5461e2ff824ca30b132428e51838c1209522bec57d0af612e28c0c44104fa10fa8bfc17d031d45f68ad851aa2f73bdc772486590ca146a8bcc6a3175545de33d8e26a2eb0d248b9c215063145c61508254a2df08742a5516d88de14928b5cb290d1a2caa8b4c13709f205328b3c45d0a3d459626188509c5f13cc717513b89e644ec41a4ffb8e3e3fec38151638e6e17928b0c5e51cee08428afc137029938ee2fe8e3aa2bb1834335515ba02e204a8acc7670f71395e72b8ff69e2b3bc478a47a98a0a17f420f42d9891220143d482d8a2af1a3435f51558b5e0f928a9c4f7227638a28a8c68d0df5453e1968acca0cf02dc833400781460e443ed8006a29b0104056514b812e00828a4c8250e79451e2b18702a28b0fdc8a1c0c5088d45063ca8210a27f10ec239513d8da22be289dc8151de238ba89cd095086d44de18f9124a26b0acc2a55133871a13b2898c06907d944be3168722a25b0d34895c62d1c8144a603780e0a24f0ea405b8436a24b0a7c1a48378a24713bc28d51218d2e189288fc13906861b7479d511d808206aa88dc1b9040144661a8871ea22f20243ec8390a22b0fdc134843ea16b02dc85a8434a22702dc0a9511185360de2887cf1b09ea1bea886c1a70afe00240df510b83b23692884c7db0efd43fe38e871f0c1a0cec87f8436a20f18543688f2f21621c4c057833b02d544160998154a2070eec25c4fa99f521aea880c6d70f8143fe3fc877502ad42f685e81529ccf0ee40618e66a1fb120c1e850fb897e1a3477f50f99c5e43de728851ca1eb3d6428e50f38a063e0a878c08d015943be3f486bea1db1bac39250eb876210fa2f8c5f121d3206c38050559de23c6c82a50e780e604640954ffb8bee3fea393c727106d439625b8128a1c713a421250e1816e055a86fc5b10d9543762d886cca0c3418424450db874a15a421250d982da435e05c80bf004141b623183f720d9435684f8708a1a71b9419387089c77118c71d4e9990163a62868c5c50f813e2603785971f11433e35686caa19b1c9c4168598a197183484950c98d5a1c72863c437019e1952862c5ab0a953d1e05780cf1e8e111a838c7e10fd241c2861c4b7025943063fa8818a17f045c09650bd894210ca85dc6ab057542e630a90b7886e10d425090b5899e054a859c33b0e3d42c679787ef0da21854387849f086d42be1c78f5aa15b12cc22350ab816e2102854c60d0e1d429e33e8e26a14b18b439250a3896e059a850c7e10795427e273842687370e6c7ad509d815e05b284dc6d1211b1a8c846509986b6425e375871ea12b1fd43b850938da21c3a848c6050041423e25186bea11b1854387508b807a00dc2114fc99fee))) (q (q (ReplayFast.packedGroup 6 0xcd4699533782662c9494b8b2ca66b3eec0a65333842a347a998cd2318ee076468a532f842a093a988c7c7092e4c42996d0e515e94cae2c884c50fd242bc24f8f8ea6530a341b65325897e1a4c9925327842a46ea992c13310e14c8e1758b22a0730bbc81c5321867a180a98fc6a320714c7619e8b1a9567164c2c88ab294530d0451452e982324ba265dccbb1916032466b4a298d463ba424b8a2895870a2c561531b85de2a8a42ec4c510b943be1a086a325620d9c24b90ef0f8d4c662ee90d2a62f0bac09c833d262e125c7755317867a04e417586031dd64c443e3503b8d4604e41a186dd207641e443e887f0f6e1fa435d82c905f93df61758fb090bb121440087fd0fc621747be53158b261af2514ca290d7d4c4e72f84eca0b70d0482d53118fd2423a987c6572612212a986c20b05fd44ae1ab912aa617067c1264ebf87163afa984cf1b0df12d3e3478b4ea60f1d2c070530584ca1c82857c7e1215e0f22981c5910cad4c063a880e0a5ff0a5456e52fd8b6619b297dc6d10dae2f1297cc5630b6d300e1a08baa97a70cf45b44bbd98062ef41a08bd298070cf41a18c02a5ef16240df52f58a7214f42dc52f38a7a151c35a92a69c1b151c2a1838d1c194bc629c853d0b6d2d3e3468b4ea5df01f4103503b8d461b741a1903aa5db0f8c2df430382fa05fc18141ab808a06aa975c19505cd47ae8f582e0857f03ac15f52e9876a39aa973c181030a092a972cb6906862eaa971c195049545c60ca91709f6b12fc7da52e18ad606a296fc63921d9472e63b91cb1a454b7605b8432a5b706e410351018a1a4402609c4bf098a304a0d5c56b03554b6610d8318a5af177412852d585560b8a969c3b9088d4b4628883b11cd54b3e10a8280a59b0d34720512f9c9e189230fc61f225d4b2e1528378a5931a343478b22a58f067412a45ef8bde152a962c1e503d20382961c351225d4b061a1907aa57f0a7c1be52bd86a20de295dc34d06f14ae63518bb0a56f24944948020a56b054c0578446a46339ec09351e5867a2dc2537d23123ca29ba7e5c3671dd61f142688f1b1f6d3c767e5836888cb119478e4a2b86823ba424b8a2aa5670a3454952b186823bac2688f229dd31a8c1a0836b1dd21f0c2689016a55f39c4797815709a241e2956c13925570cf494a4f6b8b4216a47b552a98d462e0259dd2a90d1e1a3459d52a996821a4c5fe52a7871611ec25c4dab856203be08a80ee9b4f04640334cf99b4e36ac2418cf8a3cb0cf48f2489b80ae00dc03f48999132226c01052a5912e2254010472f8e5e14c235ec6bd092a1b0a880c13922011fde05e87f6a54722944538020a35b0d548d652a18dbe39b47d1529f8d620af22a2c33f13dd14fe29f8183030a151431d8280a3cb0cfc532486b8d2e21aa0dec1830379477619591e4a08f13bc8234d6185a63582835c4bb20d51d761c3875c87eb0e1c1fa473d870e1cf239dc3870e753c1e0998f069bc7144c6f15197865a1c0a8c8c4fd232d0ffe08b91dc81770ffc05d41a38076068a0c7c179031d208e0178822a0bf12ec277905e8697045c1a5417382e6464294ec6dd067e41e294dc2b30cfd0b6e15583010416094416d824ea53312fc946515381ee454a94bc6d106823cea93cc2fd0f721edc3b9887d24f14a567a68156a527146422b8819109e195a948c1751e490d2e0b7834a8c3f1acc3588f6b0c3e1c82947c44b075210c224dce710a1a1b5c78c813909361f02946caf309a22be2945c13f0a2a1b9428284ec9bc711ec1c586ad097137366f183611b994a261a882a69e271a5c789528789f63d6a942c68d1c3d4a0e1958380a50313f4734527f87123d6a706c6f109d9382e7058db10c8638328d8c6a3236149f60fc81a692cf259c4c2527b87120e2c1f45279827249de1a192758e2249ce2518154861b0c342764e2b87120e2c2d98e2aa1c30d0c87047a988c61ea2938c4490f530e241c687a8a4df0e241c685050bfa109a936c5ff24d70cc4381515587120e2c8aa500989de4024891526983f6496a933c32524cb0654170446788ce3a5a862c5a521891bfe2bc85d30a951be637c84c90dfd3cf628f8f3d02ad498e31486230a95498655d8ab50d1a2af292fc2dd062d49760c38185063520760bd881ca3cf01048f3525b8ace01040d3525982ee04a292bcfd31c5148ae9158790a41b172c1074c43a41a310a92ac7590f21494e2b381fd0076069a920c1f7248148361af920c89bf199415444dd89be13748b952518b0a06fa927c3e300fd06f629e81bd004148be02c80570505315e62a832b064a315c91785130a2a493652a924b970249261a18b6098af0c941958c56a48f1dec0c952458f3e0aba394c5590e51490e75082aea48315fc91fc059037d48f62e38210a4771f8480652398b86179291bc03900fd48d6762922297c313045f0523389e2447a917c515245e48c61a0833f14a548be289851516e20cf45324c5798ae144c28a835ca45b0a4c3cd922b8f0a1d6a3d0c6750f420aba812c4f90dae4092914c04f2431489e0448210a44b013c0da52098a22145404692089d8f172c108418b9d8e062a911c0532431488602981aea43f014c0da51c58b8e47143bb521d8eee486e3c081aea43315dc0da52178bea152a90ac0532085484e09984f3029148464099122a41f0b7409551238976) (ReplayFast.packedGroup 6 0x11e428883f708c6189c72a4fc18a223f029e4c453016e42f63f78e7109a2133485e43a1874212329e0c2a5257542e605b90b880cf12cc03350b5a78242d29e3c7d3105d4f1631c8b8ea16b114c85a53c3816e42da83ec3f708be4eec212860d20f94f06250843690571a0441553bf8d1a1aea9dec63927770fdc22f90eaa7730d5c7d151cf8ee239c43fa8813239e10ca989c06f0b2e0f3a72ace5526253e362a58e5f1f194ede265851aa76b02dc85e51d18ee239c43fa881323a142865548593175d03a622590a101d14ece27993670a354a4e2c89292a7434e8443e50f789e643dc9094fa99f521222047c4ab0232023a9d8c3b70971395e72b8e28a75f15f42dc50f981e243e210fceb3043e00829d6c6df1e514eae0508146a75318347d08724a74f0cc497553a584f6081a9d1c33115b94e863db82fea7033c8c9c08366a73f0114085539d9df24be4380539b90be0da29ccc4570a414e5e2b683a49d273a4c0d7539590221e229c9c0f11ead46368c68366a72343d43e5518d9dd646343e3538f867a0d044fe538d8f8a0db29c5cc771a2a071c68c4dab81fa36aa9c4d32516494e1e1a089ee942b130c50a538585d6273a025c10500954e0e7d68f64942b1f0c3e58f2f1eb228529c0c7c51de23fe29bfc2eb164947961a091e4a6fb0a342c98a2aa3e347c432a537b90be0d9a9bcc3311a654dde0ce824aa6eb0734914537386c234829b8c187030a0c4a9b7c6df1fd14db63f18818a21f1b5c887536ba6c23d9a9b4c4c326824d9e40a8ef11c5d4d961768878a6c70a1402fc05f037d15a62b48f5aa6c303c471747f98ff21dd40a9535f80d240329aec195042a0c94126535b9f761bf29acc5910b2e2ae29abc8751eb22f429aace9b084d4d4e3468aee80bb018402e533380ae00828abc4bf22ad40be1b4902f02994c46773929c942b461483c46c3942a4c44361870d06be05441a08d3706ba466c5754dab828236aa988d333142a1b0c988833d02720da43e187c51ce23bc478c810d025227b40788107029613dc5d0535185de2aa2988d311142a45b41488baea1b7436c2105333a62228545db9351142a1b0c57593331cd14d4650a8b6ea6234c449a2ca1517514c4650a8bb7268a04e419e931109e620d442f8813102a0da47388ef1269f055c9a6c0cb02994d1650a931116de2bd4996d30121c94c4650a89eca1f70aac17e505b867a3cda50ad281142a416c4418f5917a2279c877d05b110a3e74441877310fa3bc41a090ee9f6b04e493c4bd389ea1a343124a15a50228545d58a1525021b0c7da813317a603c408390fb17352f4e36182c3250228547da932d17a54ab6988836697a72f4c5b492ad1ece2e6c3468f9310da21dc7388f9d21dd3ed650a928113cd285636182c3142a3ed45b893379a6642ce1928aec9f6b3ed489d80f121651cce07387329f6b1b0c2619341102a1ff427890b301e2041c7da89e4a1674cb4859533386ae3a82859c6c3058628542619341103e3e7440a8f1b1de2204c73884f113ba44ec078933316ce1a3437d86cf21ca42cc87753338d860b0c50a89dd1d2244ea993c5c50bc93a861929326873f0e7c2464a1589864d0440a8f1b10261ed473884f102723a82072c0e501ce2852984d30910294c5e14a8d22a55b1da443b875f0f6a39c427c81331d430cf436b862509363c6417f815705fa1bf434085c5021e022475052ab9f3a0da28e4c33d05220da28cdc3251a651e961ab839c8e671ccc3d250e182724382877c13309f205347d7cfaf02ad3e1605b8291255939ee14880b72555396e19e8f1c873b0c948cd404b873a39ec72d91c900953d367a68154942b3e1478c46c3942a2cac50a86c32502416c4418f59164a2f462619340969f13d47da46c38d8628545e886c31e4a2d3c6a14bd196aa13c499b89da942b4a049998341262e4d341a08d3705d63ec43518bd1142a04cc3018d3321de3c8c3e2830509923bc45818d24a6671b0c5db93178d1e1b0c1af928105d634cc98b833506724d1426193411f4a205440b881f0daa3c6c3f48f9d0df21af41b6854f0c9a179441b8429041e4cca9a2cc031f9546fe1cb83ec880310042764e7589ea1892361d34516564d1436191bf263a2c9426184f12682204c40a8e711de239d44e7530181e244ea8dfcf252592350a893cfab16413c7636b8f1d0df53eae14880b7252939d6099815502962c7e08687608d871b0c1ab8d368fbf118429246c38dd64d1419d86c32592238446e85011eb60e7c7d146c38d864d1459284c309e24d0457a88151de23e9487284d101e2052c4e746c38dd64d1428986c325923d2c27e84791cea4a1c7b3912b163e1124230838f080203c459384c50b222c8427683a902620f244e787df09f23eaa431c7f3224d1b0e19d9345237e131427e912b164e164436183610a4a11242308b21075202dc39c860d21da12dc34f812d0d7601a498088628d8744ac59386c310ce3e747cb51bfa68a46fa850d0a1102d4d367f989eca697152c2f6934987f208842ed53478d9e3e929a2c2eb1a554d0e26684c71f6d4d06278851ca67f1f1c3f486bc8e73195439c8436a67b3e744024fcb8d1e0bac1b387c70fd2423c7e584cb1dd5423e24b908ea6234c447754fe5a6560a447f24ea1855e3a84108518d8946463299cc35f26714cee19e8b6ea673)) (q (ReplayFast.packedGroup 6 0x285650a83689bd337b46f98de90c7e37aa6f6cded1bea192c6fc4ef78d1a3e4c77b8b4ea94b374c6b181c51b013e1e09e81648d7337fc35c8df69afb07740e88d489abb35f40e28d5c99ff3e1c67f54a39ac23e1e7c38dd0834b07ec0d254a1869a0a9aa4fc07500f652760108eb325b1056e1d4844f016e056a80dc4f72035526e22a9420a1a7141430490d2a9331ab408b851502e239a426a84d909b612e4864843d02c93a3e17a8e8f055d068e11b81a2a88f156c8ff51118c2a511c84d4da7863e0d24888458380e606e46d382870b062a22a4bc10303360b9a3efc4fd0fbd52562bf86c8a57f0d3c95f549386a652460b7811707fe51540b5548f8dba04e41a19278a91b1b5c18a5487827e521a83bc4c320ed4e469c88368a1eb125487a548b81e20aac172537d85de4df2721c171022e390c7345489a0de152aa43c3551c8d515e23093e0a86705c4a2b9432a90b082c127532985d24ca2843d43d1025418e2619063253921863e1886110be3cbc24a90868af71c1436686c70af6206aa41c11900ea04b271ace3524ee204aa40c6e506521c1aa3fc7310f2551f61a087151e9151ee255812a8bf317e42a540e989820ea407454798ac61b329b9c0a90156008288bc385222d489e69693731a4d3ab6149879b0f0a488a3ebcead104d15763568722872715741c9469d8b8e489a1c9c48307261f5c34e54778f3e0abaa3ac0850b8e084a031ceb5037e018c25c546b86920e7291ac3e128d5064691a81908027004c005807ea8e7190c91c54718c8248e2a37c0e701f50abe33a82ae8f131e243ca946d836a0014108436f9a6634dc1b78d22a8d715942de4ebf9d7e008403a83e6a8d30d4c153546782ea39a28eccd3723b23492a32cc9b078a379a1fec3fd088d3886323864d1c4150d61a49434a427204c87bc6152879419687b849720c921962618864a0cb04cc8329212a8c73bc440a851ea767130c9d95461898641a279ec1331e79517e1908380a8bb477c06f545b9ca23c0aa2cc8751eb2448a7b6c16f022e1ab47b6545782ce5156096812900ae00e404a5453807651462b381a8a89f11fc23c810aa89b0d3c1bf544b9b7a1ae46e25449a89236f43228db6a89319243238e0ea31f045c0b7918ea463041491854479f3610da1e3c54f0aea0f1c325859aa88b154c40e9443872251063e98782a87f114ca0f525f892e12841e74e39827e1bac71c8f6885bf0b7c92f50178da20d040998f4d06d2128c80b543d8fde3cbc84454399de250e2a1dc75f28733c0ca1bc0f11d95393e7148e4f1f254fce35786ab27e6152a6acc1db23fd353e6a78d59039e351a881c58922053d3e36f8f4ea86b0a5c1908376a76b1fbc73893b49d2f117c74b54159c9602bc14894148e03140c36f87009a1f343c6f082cf1ad550462da807d08c9422621b8435093e42223fcc4532842204ca0887f882b305640ab84a10946133c26884391f361c5a9dbc813276d50ce08b817102d5394e2ac8e5298030f141c84be3a7d22f8c22d8c00a86304cc7a6542f8d5a437aa16c2911fa6459aa15c4bd15f150a624a8f08a84f13cc28e542582720cf40ab4bc986822f2295ac10d096a4ad2a11c0c325a5501e8fa8426a28301ec2394e3582721b7471a85208e771cec8a04bc99e5e39c4a034bb997720d0c19e8bf497732ee41a08bc8a76f05640ab8497276d50863f78e71278544a61459128a3a31dc48e887f5092610da3fcc51f0a42131c3fc541f89e2147a85bc0b71ce21fbc9f8833b0e46183485b541d88a642569f88813212929be8f28a6e9e570c8c7954fdb86a23f6a9edc4bb27b5304e2618c12a18f11548634f4781a23d1a7c4c4c51f1141c625e90709ca700bc729529789e24a5a961c6ad258542b631c90ad0e45473e2608459016e473aa0dc3f90bb544be278912f268142a6147859501c20f3c05783a7093e42a4223541989e24f7a93bc1391e5e39c436e9276a82f0d5c7f0541581be028483e521188a65024908541386822e8a84ac0b708a6501429084cb098e124c0ab909525b91fe624b87f8a823132c28f47f9816e1fe421a540f871e17749f3540d8c72461285ac0b708a6501428f833b10261c9473887ef0c1a42d2955d2ab103d473e1d491cea81701bc806540988a64fc2a03c15702b2134424e51f388b247caa02c4530a3e4fc440954038c6e111a8c2c35721d91cb639687c4a02f405c3e147159ce23cbc389871509a249ca430c3410f861f2c4308f2f1eb2461424e54019026147a8d0c6e523414ffe8628208a7fb1bb437790c51cbe4fee35786c8a7f30e341c4842699ab1b4437e4cad995a035466a53f788fe11f415e53f59c9609a49dd52d387ee4b4a614c4f109de30a2404c6850d2a20229f9c5a70d994fc63f78e71016e41260ac8157094241229f7c6850d2a406279ac45d1e6946ae03e91aa9e6b3cd429051aba35604aa9f6c0af23f544ce23d9132a62b0bbc98a53eb8d1a2f325efc45317bd4fa622c845d17c94f9e213842307ee11ca9f2c4f11dc938de05b84531c6d4f8e03a812aa7c30fdc22153df9c9e1bf27e5c33d1f954f769648ba10d262caa9edc4ef09094f6623f847d05814f5e1488ae6a7ab11742298b92a7a706e46d34f9585d63e529e8c3f708c610929e7c07d02554f36034812aa79711b43364e5588c614441c5904c8a23) (q (ReplayFast.packedGroup 6 0x5184086807d26c204aa102cda7164d05ce4f4834b14be130c057946109e6147440b87e109420d24552820505da2c9c18f8173170e1164989417385da2c9c6d589e909e6130c02a851d103e1d5440b87e9015e518408692b9124a24a41de858f0d76186c0b9812b00ea01ec10f417393d25184088810f098603c408381730d222e7230dc4d90dca3f3430d8bae8b1f02bc2c581e903ca038422493d50762030c05e8e9707d600f495b4205954a27a41a58a5f098601545d880af28c213cc28e88170fd20444087810d25720d2449289290d82423c2c78597170e05cc078812b00ea01ec1028baf10f21a345938b9d063e36ac7e684d9043d081649489251d660d247238ae682e72e1c4f484f30a3a20543fe8927124641940038f63090e2e7202ac055022e08145bd816f06960d4ca3481731eda059c5b58baf174a2eb426d93571b99081602a811713d21fac5d28faf16d604fc1ac909902da390435680af0c1a2eb441a88130fde08145c38459018a412c5c943bf93d220d440f87551f3a20543fe84f31fae0384050806915ce0db477682eb077e03c45938b9d20be0c945a7838f21aa2eba102c9e90fd62e9402a8faf16d642643568bad215a08147e98aa4840b01547d78b6b2132045c1ac813f02da390413d8925125201f437593b904d216b4102856d1c5942b602a81171f5e2dac1ac813f02da390413d86eb124a24a4144828b27ae4ee455281990b5a01f41024faf93d21fac5d284f300aa045c09b8faf2876204c40a881f0fde3bc47ce8f57029a03c496e836d279e028406580d506b6530c1fb80c52159530e5d28b8708b227a42798b9308e603a41d491fb086e0e3c1f7860d0842136439052dd93d21fac5d284f3026e3ebca1d88151de2053402a92dd06c20d6c06580d901aa33947008c9f018a4752a1dc9e90fd62e94279883510722eb45c3932d8d5a3b2296ecfaf13d21fac5d284f300aa045c40a881f1de23c6c7ce8f5701e22b9c76d8bad05d60da4593833b279e0a545c38dad08b20cc46db8baf08e6373406284db02d93ebe4f487eb174a2a941458faf1fa720d41778fd29faf517428f4f4f95ce39d630483311fad39ce05780cb1eaa05b26e6c9e909f23e4c7dc868d265a2c9a3f5ce4300a9020636b84750d1a1fac43a8e7480ab02045d294c901022e9402a94c6902318e4a2b47dd93d221b4a1d8f930c371a345ce405593d2530c5bd87dd16d6297c7398081174a04cc38689271246373405280a308d611845c38b93075202dc9f894250ebe1db43b887b70fea10dc96e85c9099a131c17f82fd1eae084407387910f2a1cac408806b0222186c02a4dcd93d2530c5bd87dd16d6297c7398081174a04cc2308b93016e4fc4a12875f0ee205340a387f5098e13dc0788433173a3b641d48b868fbb27a452f8081174a249449486eb0fba2ebc57a93b90d5a39b47a78bad173a0c9c9928b268fbb297ca618b7b01021f745d247f7889e1fa43f08ff5098a2a947ca8295164e0c946e68da88fbb1bac3ee8b9306ae1fda3eec7dd29931124a63c4fd0a451f76375892512522c3c5d68af527720d5c34f87210c1a508442d87dd15ce181c71f8b871fea13145528f95052a4d7459354c381024da65d2930182ea4a023fbc6390e41020652f80810fee0d441538baf1db62eb49b48b2723162dac98090eca6d327a41a882a7175e3b6c5d68bd1102a3c6c27993010e4a136436786fb0d1a4cb67e68b9ca603183431c87f917251fde52f87f701e227a489d8faf9db62eb23fbc08114be1fdc4f484f316f604cc71488151de205344098e71103e3e744f4813326023eba3fbcb7b13d2020452f84f30a2e04cc2898b9d08f205dc980885f280a0da45c9828b0c7204bc0948aa5167612d408a80790fee4ada980c9e909e60cec73990ed0dd6530a3d9c1770d85020628b8a5f0d5a2eb40408b9d0f6605dc99647b39ece1ab45d689e901e24a249b48bae894b4c044f443bf85d604ac0838b26810312dc3568bad098627a452f8517298e2ebc346906101e21a7c5e888170fd2455c09590e50d7604cc5798b271c9e2dac6d586eb0fc2204c079906b006611d4286892712460d5c0bb835f063e53245c384591f120efc55282f1094a01cc03c87b302224adc0408730a99312dc0958dab124a24a4a4f8ae6a98f145c52f94c7251205daa63c6ad175a4cb699689e8a98b515c5c94f1389ea12f478954c3a16a18e45c954c1a77609f472550d58a0a182486a519f8a0a467aa19c11728654ebe2b393aea97f12e41ed812c9803154c60054bd827e1bac1ac8318a8db15dc2e5946c8a5f1e0421481b30a5e209a256c4ad096a129c2be81ff07b616ea905c1b524161662a5dc5ff290152e61ac8fe0a96f14041cb841e888f0d6c062872509ce13ac22384b502d93a3e1648e8ea96b1b447739078a96701f409654b1822a03f409454af84962b7278bc5931e2d52b67b184729eef0c9c7bb54ab867a2db2903c5c7288e021490354a9805a529e2e38085014e2a0e746821094932a0c5244e83830e061418e4a858c7e0f22527ca83149929265248a4e95072a14547869715052a163478693150939ce19e8b6a9beb3a0c0534a498d1a292259dc1191ce50eee59d8c0b17f61a5c59f405b87b2016c1dd408f822a023a6f9c34102661b447918ded89463baa6f5c2911b6d) (ReplayFast.packedGroup 6 0xcec19f8a3916d51f767dd8b0c8c3713e41a08133202e37cc783892301960b4c7718156888b111430d89e909e61f745ce892510722c045c349258fba2e744f484f3088a20547788f7b01e238bc7ab8a5f1ee22daa222c44502e22e943ee8b9d1ef603c42818479040a27a427981171ec62e1c41c8813102a207c3f78ef11f3a052c7ab81470262133c5b58e730dca47ec7e08b928fbb27a427980e5164e12ec71480f7102a3bc43fe8f57028e121c5b580a1071e2b9c19490d4888b08141af8a5f088a05da269c4ff0a4647e436386cd0d5e159420690e8888b13fc102805517620d040728b27124a24a422287c30c060da45d6828b27ae2a9436386cd0d5e1aac2d585f321d111164f48133040a01545d883411d2d0efe7389104827b1d7c7788f2f102a1c4424a851c81cb27a410283bf16d601545d886dd067e04dc492892909a611145d784f901ca297c08b94b1025204b407881031eae435c3af8ef102ca1ed479787c5027a0bfc3898369256e082c3068289245d111626984450c373c7c5d244d3888a2e940b88a5f01ca134c5d740e5840a27a41df8b6b00aa2ec436e833f026e11145d290171be63c1c434927724f20a2c07287dd1d1d134e102835f00aa0efc2228ba502e20d745b58bb1124a24a42698bad0d8e1abc3558ae70be649aa269c33f2622379419893d6877f0efc10284d305120a2c9eb8215154a0c940ca935d082a092a269c20500aa2ec44f484d314be405c5d790d315cd134e2228f6f1749111630d8b6b00aa2ec41df8449040a27a4279851f102611140578bc914be145c06280bf0172134c239461b80aa2ec41df8449040a27a4279851f1026207c7ce88151de21ed409b833f0dba0bfc7678369029a2b9c10582890662186a269c05517620efc224820513d213cc28f8813088a02bc5e48a5f022e36ac95b810300f604aa222c9e909e60efc224851f102a3bc42228a5f022e3d3c7678c5901e23d5c2698b6a9e9f045c102805517620cec19f907f16d53b3e02a8bb113d22ebc27983bf0892147c4098f2f20ee41645d68e018d3e1b1a62cc055176208144f484f3077e112428f88130f6a31645b58137067e1b7417e8ae705560cc41714c59888a297c294c11709a70d5483f444580aa2ec410289e909e611121dfc20500aa2ec44f484d3174a13cc1df8a5f088b0d040998f3b252e11121dfc4d3174a14a406283bf094b129422c8b868a53134c5d293d5077f01545d8820509a62e944f484f30a3e207c7ce88151de2204c79787b5077e1adc161852906760d545b581370dba0bfc389836706d205342e580850fef084414587910f5e0bd2294c055176208142948b6b067e3802294c20509a62e944f484f30a3e207c3aa8117124a24a46d5907f015e435c081812b00d201e43fb80e0877f27a42698ba500aa2ec45d688352572204c79783bf21061c3c222cbaf0d9e3d3a1dfc9e909a62e942798055176208145d6906316d604fc6d58117124a24a42228b9327aa31641aa816d015e435c0818529170e4f3c1df87f785162a92294c11713d213cc02a8bb1040a418c5b5813f06aa05b4057883510261fbc40b92b923f60fbc9458baf0fee2b9a222c60d13d2134c5d284f300aa2ec41028bad20c62dac06283550889134e1028055176227a4294817114be0d0409984fd09a63a5e738871502ae183405780b72989134e4f48133040a01545d883410a161f0c3af886d06d20a2414593d7154a065474b8baf09f21b444918cd50142032c2ee8fcd084a055c5ce83ef0eea11d42694e9793d2123c3048331173a095427b8f5c924704cc1a0814d0ebe39c47979105094641622c7c18d1d9e0bd2102cb7b26d205ce5bd81730b1e3bc44f484f3040a248c0a64dcd80f204aa491cdcd12462daa6e6c055176237348c78a5e9b9b40cc4f4492393d22b9c05084f30b1e3c6c02a8bb106420a5c10a82510c36177466a8bae8fd70a5c8d246f79f5a3b622c7c9e909e6205441c8b870a3e129672593d4840b27a4099813714be0d2c5b5417393d22dec02a8bb102e62dac49289292066297c08b816f069e51541ff417396f602bc02a8bb113d20d2c1a48a5f02e608142c78baf0fd6129405080a501462b9c19082150496094418991bb0bba181c2fa86f7173a3d6c7e68e9a8def1b444f4813309e6142c49289271252248c23a84bb15f238a48348b2710262054251810f02220acc79787c11e361cc42a5870f0dee15c42e48808894b01545d886d113d2419407884a5268241a4409881f021a128c797875502561c3c034860d01ba11649ea93bb170d1fae14b8ae68b1f0d24372832306f2096c8dd8704840b0d2414d8205175e0c8c1bc420585360d2c52f80af13d213cc02a8bb10da20814078906501422b9c10a832104a238bc2ee935a840b27a4252934120d2081440b810d0fc204ac034807d170e116492f44a5898212ec5c38ed91739081602a8bb10da2070435b89e9124e248c9a090691026205c40f810d0942128c08781111e5e1f843aa812b0e1e01a403e8573170e11641e580dd005e154c05190cc82e727a45bd834b14be02bc279805517622eb4261851d28c2205440f810d1de21d540b9858f170e116425287eb175e1b447e382048fd70a6c6e680af06461faa6e6c21515cd1fae30d93cd01b9186e0508ae70c1209422c7c9e9015e))))) (q (q (q (ReplayFast.packedGroup 6 0x250431d94b30c2a11cc69d4ccfa2b6455466d853d003222ec0df8cce99b705bc8514ccf913224844888011003e007400c80c72546333c1a192c31281333e05b845319b6333ca0481d103964c1a8aad15b11322444008801f003a006419d892108a6455425b81171e664a8c856890ca2ab456c44c892106762444008801924f601fc2369154a4f7114c008801f003a0064096816f254642b448685af24f5456e44c8921028a2444008801f003a00648ad817311761154147927125463db40b78117217e05ac4a08069015e1854a1e9306a4e342543fc83430c1a15744a0515b86762444008801f003a00640b984551c1b42541a792a2913b383444e84f909ee228a706c4f12995339609c8137111522660a29301121121561a783fe828b051442a850f11323bac19e835f05f2244400e8019127213fc83080c70dbe33920a2c85511320be400f801d028a3b6c379850f05f211ec27e8e0ca01b3a3491e485590aa248244cc855201a22645d28920a01b0cfc71ad4c51281226642a8921298a05c478f8515022e4a9c34f83890022007c00e8019128224e495290591e964a1c486900d123121568ad8011003e007400c92a322b6215471a89411bc6043478c8e71102638a4a6484f3113138d619e891122b6215471a911f08a249c427794c290ab1b5c27888551dd60cf409c8f3b12813bae008801f003a006495148559bc6043435b8011003e007400c92a309e21b5c19e81391dd63c643b68e710f6e3c6c4098f5f05fa0bfc37e86251c5219d416485c70aae1a6c42a85e4a2b75314488915b0dae145408b92a7287e204c79794aca2b7456c49c54cb89e613bc44c54c99222114c28f515b8a2a045c953869f071247e44a089190dba0cfc8ad8e28a98b045c6f152719222112c224927122aa25b2a61c38912f647e44c854bf8dba18543894ce5816e0d7467248a38712228aa56c69f12820cfc38848a3931247e44ba48998712004400f801d003222648fc88a29ea71ab47a954818022007c00e8019254951a637291338a2a04fc8994a5f8986297aa30c4fb24fd45c61959170a8a707f4a29545d897a2bca1b2c4c106c95166a2e851aa13b053406e813121393e0639587bc97b30cf45ec45fb8a063e047ad83890a9517be2fd85eea89b13fc291543b84e20de29dfc2251e914ede2e391fca73b032c670539b89e2516489043ab87520eac8a450c7897a16449df500d88b621f478d84f51102213c3fa887f0fc21edc36e850b097a11d409b948d1f260c0c3f386fd05fe19d434a83870b8a022c10887910f2620943ae83ab0c321634863900ca3a7041c0944f318dba41e479891d2a6d30e248fc5021a682125482c5005a0424012982c1d71ae54706228861517253f8639c848b15d51ce6575914f146a2bac39c8ba59dde015239cc9c915ba0a445d284ff0a46112457482910c7a464471f8ae115be0ea405b91a50b222bb439c86df2382183467393051b792e9609988c711922b7427f84d315c62e94566901b1de21f141b4833b1fc24d6a5d2cadd1ffa3b6c56d8aed26b62e929b0c357254140b630a902ca6b70d0457651c18dbe4e72840c3a9089a18548e09080a6af031483650078196401a989c1c51b414b7636e8fb4a5731a8c1759380a4fb1b7477352798522497e0818eeca44b52fc364520b820e12428efc1071ecd473e28e84971e31469622a91a49d8b3b1491451a586820562884c33f2621440e148836921d30ceca1941598c2a1dd405b81589dcf3b9c38950d5867e0da2762cec5240943367a58ade9dc3060c0c082028c4312cc35586209d3f3a7c8814155826638bc77081549c77141471d508789ea421a856c0b7239e50249db50a3853e5132847c6e11d5d30060148c00a11335dc0ed8d6ca10f12f4244506982a6204c24b851a8a231404288506586a63f6c7a984eb2145418600e801f028a44ca825c13315e53c862b186590c1506de02981b6878f0f1c790882ca09300dc8784fbb8f0248927d7c57500a6482a7c5c1f51f153d3e2ba920a9e9300ec93e4f378d560af2790c78110393c262ad8e771d813b8e86b88589d9f04cc279939a9d770a54125488586821c523bac775110a1dc43fa80b70c2a422224ec87d0eda1b7424e8f188fe31fc43b690489d2f0cfc79b4c59a212063a5d8c177022e41fa5d7d05d09712eb61a08ba5a4ee3d225cec3a9089e10da5c9d08722452e1e8ef912896d704cc7a6836909461f0c3e28f2f1de23fe43884b278a0a2b9e3049480954b13cc7ab4a5f8d1a418251cc6ad212d27a6155819505c9249e1c783ca924b113c83a44a58d5a4262222caff0a35081628184ec80ab27a402a8bb1040a0d7c0728b27088a2ebc27c8925174a24a452f8a39124e2dac19a8137067e3c846f28163094a147c40988150f6a3bc4581948c924f27a402a8bb1040a11145d78925174a24a452f80e5164e0d7c368886b173a045c27c892705f22a9483f80af018a2e4c9ea943f10262054a1e8f1b0c32335477285570d0e52b46f88339042a21ec6ca4aa593d201545d88205088a2ebc4928ba512520d5452f4a3986be34cc19a8ebb06760c147908d25059234aa494c133252d24964928b9d1e4a11145d780e5164e081402a8bb113d205c430d8a5e924b01545d88445175e1b4410289e909f203945938af90d2e12547838f0914be) (ReplayFast.packedGroup 6 0x5443d942a7924224440a2844b0a7a03940a8801d0032518406382a712c2253c3469196854f24e471580551c561adca30845505220f949788919121a1a3439c40e5828a14f407288b3054e5204405844b02a2244400e8019018e12844c488ed016e1a3c67544a1906a204c2508835102613cc39394052792183430a833b0ee6395c7e3915512fd1dce477829f050a085446144a1933a23e49e48fc681cb0394a4082a7124213cc225880b02a2244400e8019018e1c9ca02833b053e1dca072c8b3054e112ca4081330a7a0514488892101ca250449c8453094122ce459844b10162444966860d0ff122ce15389208ee718343b947759c1e384c31f8e14894302dc88887750942444a153c389250e246429e8939054e051239cc5911c3d14f6405853d0e72242446483230dca17fc7f891748e7314f440586f3089605444598739116b13fca5d48b388962444459892112820d0445a84cb280922d64598921028a112c48889410682130c7b948b39016404429ec53d08960544488801d0032031c05b8ccc8a7b1bcc405853d1242150e5938fe08a7b14f428b844b02a205da29ec44b028a24441af853d0986150c2298521102639c43f788b28a87202ca5089408a7b150c29e880b294218ec45b88b5229e263245bd14f130922d640589110c2a0c8c6fe48b388a642e40b9487f8b22339a3f9c7f310fe4202458c16f20c922260348f4488973bac405844b0a2a051435b90a2910f140ca34444b88962322143c68d0df105161438eeb111213f444381451211221ea338888828b22240a289110022007c00e801912023bbc95b8887234a25020acc45502b122860998156913b11543ba4287850e2484445c171250122261438920910f2c3c4984883a87a500206ec81f0eaa0372423cbb123590e0e8588812850f24c440585170706220c44389411106145c1c1884702ee006400e80c7122222243fc860d08a614f400c909506760a7c14390dd037d222648887f90c2a0152443cf0102ed220e1c189110022007c00e8019110602dc9514883803200741c180c71999211e00c801d0706004400f92a28707202c488838d08f64a2c49c83831c690eb61d691168707145408b92a70d3e0e0c1c489190e1714047ad43838da2114c28b889d0a3e204c797870f0c32185c30a88151e360e0c008801f003a0064952888719aa2c342ab85e50d0a1c2a405c14512011dce142821511911c9e279813308a602dc8e8942120d1112e375913306b204fc2a3801f1d42085415e831c828b0514225418d869e47720a2d481028a211c3934145828a4a244888727031a13cc26184510a36204c797877311b2205477881370a0a18247ae93f88ee71b74846418d831a0152393c92126020512153c68d02ea350a0c6c18d124205144888727112e1dcc19d880b054e211e49c915526a62462405c4f31dd6211c4a0477388a6130c17c880b09e6146c40993f10ee638348d888b6901733942618f7311151dce45a915526a622c21a9c35307fd1c9e66d8144831b05140ba916c828b112c0a2818d290204dc41a84f3102a3bc40a580f10ee61c9c48c4773871212420c6ce2b124105160c68909028a24443b9892100aa0a4422a83e5871200441c6838b003a13f4235842107ca0f9c20f80ad25ea07fc1248da88ee7112c0c68773290213cc41a88151de23d5c0788ed912311dce2258011003e007400c92a50e4f13bc09b883526a62054778814d01420e241c68939233e23222c6c4f91e061da443b8624831b1dcc393818d0a0a0e24008838d003a11cc7b6444b828a24c20c6c773028a1c9c9788911070645542258883130e22244b58c29132e25f422891c30dae4e6c40a88f51de23c6c31286fd0d2a1a142ef88d5114216542c6864d1182202c0ca8777031a0a546a948a1871238142418f031141220e3b981450e4e4554978888312ce2624942897491071dcc48881450e4e455422592f108a2220c4b6859108e6383a441c911028a1c9c3b991550896114460984f10a36205478d86250d1a2462225c969131e26144c8897b0896448c346910f10291dce0a2872725e21dcc02a9461126224342c88883250a2462441c2f920c224e23b9c1450e4e2424488896f131e265494e88830ee639ec87088b292df05144b789309cf7143c851496f921224444b7926f19ca39ec45b496f92121c9c0a292f105f2122c937896f0b2237dc19b829109fa36f411f823d27f149be19f829126211c9e7158726a32f02dc675515b8de63f82715c38900220e3400e8e2a8e4f243448881451242112c260863d0a120e0ca40813709e6148440a8ef11e363d5c0a6802b014249bc051915b1112265c46a86d70df61bf4300855727f214044be8475090603cc3f380e907e201ac39385e4a2b749bc49c84f30dae4d4c37e85dd27f2140448c51558a0249fa856c46d0c0252da851c11725e519de37d8f1b0ced418628984ff0dbe122c8304f6d8842107c30480ac9c5713f4237841f084218040564e0d8dbe144c28290609a7718248cb4ccf80de328244cc35123c505160a289091132333c19d89110022007c00e80191242114c7064ccf999e22644888011003e007400c892108a634eca178e2b19b6250448692a3068642b269dc9111132333c4908453028a00442a1801f003a14f400c817324e24a8c7b6816f022e)) (q (ReplayFast.packedGroup 6 0x2a4c51a811702e243341de949915da2e948668fe10b2a116c27e852508c22b84883902c9a8f0d046a2d27320b133fe4e48cff21ba3f847ec80551a2328d414890169a0b190c4bd4cffa1ba3f84379835f022e05c47b8812d066e4f5c6988d211a4e07fc0fc86c91a221aac16891eb159933be1aa90d899d71b7419f8ce586ce3c8c87a87ca8e63020c3a380a7016a03cc3984c9382c605da648c4e108f2135474583dd084932260e79214990b1ec43c34c81864a2b723d0c7a10f2108363bb8429041914c6298879090671f6441e88330a56166a63ed3c70b3531ee23c847f095631d6085812a985311e423f939e92fb15540e485750b350f161e2897c970f138423c84d521b511ee01b847b08fe0234999499d8aee488c9ca861c8e8720b441787810e86410c00080a6932f0bbc5114995833e094a4c8c13325291e8e67f8d6119de0b44682430f8b9648a43d18210861b0c3c186498d87821ef24c4d4190a4121861a08860872700cc1c949858dd64ee24bfc3591c7125f601494448f7b00d43de497b89f233524bac07327a525be2ad8ec091df141447743958ac20e524b6c5cf1e411b0e37986c292d708e49344969848e479a4b3c5011cb91ea63d480e492c313148574007870a001a4a7c455217124462808e5491eb12fc7d448ef8646468246cc4f52241230e260939891830d049244395806a0e5245bc70f1f362e722d2c6af0b4a1b2a459cd2b1a46078c459924118ed22ce6918d2b03963462432c16f06fd20fe5c3883890170a447a68369092e3cd23dec561234e063a3ddc55b1c490e8628083a08f6719046ef47738ee61ecc63d81e503c632023d9c77318fa35b40f38d768ee71dcc3d981cd039e32423d9c773190a07546d047738396074c0e88c888eb31dcc3ac8d4f0396074c6a847738ee642240eb81df1ae11dce6a38d4503ca352a3acc1c303924c4a3abcc95038e356a37acc9318ea0b1c64746538ab64812298c785035d111e29b900e87e313cc79e43e7852a4d7207dc4f3026e03ec52d833d223e217c5d183f106d2204c40a8e711de24d34a1240fb826e13cc1f38ba30dba0cfc09e8447171e114c28f8813103e1ed47978f9d05fe03ec2e58712888f13cc1f38ba30dba0cfc09e80c5067e1b7409b84f30a0e392c5c184c108b247cc8be8813103e12643da8f2f1f3a1f0407d85c90e250f9e1f383ed171d10ae31c844687e320d476d8b9e87cf114c279851f103e3e7409b88151de205341f880cb016e296c1ad836901423d5c0788819109e3c6c571842b0a2e0d7c48a8919022e39cc26d84e909d60f9c02a84350bba181c2fa93a90ca510d6213842508e60f7c09543e79fa22e841f38f9287e313cc229851f102a3bc47ab80f11e36204c738942514b6045c1f880551fa23d4c5d08b9f1f261b5c8c5868b0d361bf207dc1370dba0cfc7ab814d05fa0bfc1b3802b01ce028c163821124aa03ea1f8c4530a3e207c3aa82911dd90fb631c811706b60314223816d0966415a1f3c3e7173e4b24340868b06760fb441a881f0eaa205478d863d122a2464278862d07e21bf436786d70daa1c945b386b10d6614c457185ef064a37e21f8c11702a22e7c347868b06760fb4386883510261fbc27886f50eb21a6c5b3834720fe1eec05780c510422e3c229843507e2179234dc6f5102a3bc440987b5026e3d5c8b4802b01461a6c2e3830128de039ca3b87568eb32e7c41a88151e3613c437e92c90d1e1a0434583ed103e1d5477888130f6a170c2988b67026e3d5c8b4802b01461a6e2f28837107610a43ac821128de0c02298c11702a20cec3868b9f122a244c48b8b7712320be483f8dab15ea0d1c05780c521ae1a7c3de8b8f0206209422985731dda0d8443243ed96ee2e7c41a88151e36204c797891709e22e8c83b86d11252418c8418b0d19aa0cec29e8a5b16ce1a2c340811720fe03145c7861915c621ec10a83251b210f9e5bb8edb17460f9c1f683690a620a2c55045318b6201f43648b830d3e13047c843ed9252296c08b80690da213c419d833f16ce3dc483f8125015e03144058b8f0dfa114ca1f85dd1026205440f8ae3287a3bc43aa8299042a183484e8eed05020284145824f03de2a821f3cb771226245c35b84f10da224a452d88b300aa1ecc3b983e7102620547978f1b0dfa1bec2ab88b707da3e4438983670d3e1aa435385c30d9214c42d8883f15420ba434d43ed96ee22cc02a877307ce205477888130fde24a452d811709e20cec19f8b6720fe02bc062812b171e03c40a584cf07da47ec5c148b789822e0c2d78f0e916724a452d86d109e222cc3e187c50f963cbc78d8f590dfa4d04a0f84950c821c3a459c117025603c48b38291102a0da4778833b067e052c5b384cf20fe43040628b8e8f671f2c7ac934109821eca3b9c3ed0ee62e0c3e58f5923e5202e27888751eb220e43d9d43f1706149c5c7477396ee24a452d8117025603c427883ed170647cc22c8815103e3bc43aa814b028e04c408b8b77122a246409580471ce62b8c1f68b83272e0e9489485350a6e2a8415193fe87db11b42d78f3309660faa1f3d341283e13042248b8307da0f9c2d783b10e7301542288b8e8a7b2e7c7e38b22894305bc85f444b89762be21f2c75f20350a9e27b80a501ea05220a2c195040103960a2844b0a7a039415389090a2e) (ReplayFast.packedGroup 6 0xa2406d80cf195918d631a86b3230942e607892d4a15f117432b50a38626465418c509d89d2136c11c9354857f011415f8537035142567e58aa89c7b140c71e50898d5a0bec38f508582324f8a6a3c6e5064e087a2e2c6090a0a4f9a24cc34120b21a9c35484990da2142c27c81331e0e351c3b68f1b0fce25ec2e28e998aae3a626a3c1331a8d41a677e80f11e2a3c0a82bd491067604f47814fcb94461bcc0a8905715462a9c54c8fcb26a6477c550506586562262830c6ad05f6446282bc9b715462a6427c911f1db62aaa7e5c6b71f96415c5514fcb952a2aa454c89b7144613e47dc887510063fdc55084fb28ce3f2c54d5057954e2a5455484c30d1e44bc54c5055857619ec36350518daa434437e504381c20da4057833b10b1037606e9122a08304ac097811702ed40b6375831ca01f0da43e187cb1fb33cbc7ac90208bcf156477587d50bcd3ef6a558a609f532e9c4f58b9f1f3f13cc57fcaff1c513e6e5d38e29173d35ae16282c91ad53dce4db82ef13d53db61aa84b720fe02bc356869f027e0fb407286eb1d060d2c56e8ae115d2114ca1f84c3102e207c3f487551f2a2b346d590d702063bb46e68fd49ebb1a7c24f90509e8b04e419e937a9e7b12a42ea8f789e6b13e482a4efb82e23bea790ce8b05cd3c3e31f92389dd7156401783909d8318fc8424a81982202dc5404eb98aaa07847124e7b810a071c1874e5d8a0a10926efc5011f8136862b381fb0b7516e62b381fb0b7135b607291b30c752bce2799463028d1c8e37386e91f421c8a533c13709f24cd47c9469b8aea1f5a2b4cde523c237221dfc183030a0a021cdc75f092e0efa1a9c0a129090bee34d839b06a60bec5798d6d1b4204dc3678fc714ce377c961892d0ad22e7a6efd2c3126136861cd869b06a60bec5798d6d258604dc5948aef17a236849644d6d89b20beca338d6d164915a614f85689adb0bec57992c309b2519c34d8353174e35b45cd84d928ce248426c9467123a2b9415285689adb04dc8ce4bcf88ba2f3a579c39b0d360d4c17d8d6d0cea3b6c5794d6d9db635b4579c4d928ce2e9c26c8b2515e64a647b28b9a9adb136409b84f90a3e20547788f1b029618940788f65259213640788f651bbe2ca2579c4f901e23c0c3b4887715e52f3e27c8da10a3d2bce7dc8ba685f73b6c17d4a6789762bca17dc69b07360d4c17d8b1d09f213645be8fb9253221d43b38f0301e23d945bb45698dd213641a8862d0ad246d21a9cedb05f60d4c3758b6086a70d4c3758b1a86a70e6c34d84f90dd613ac36784d91ada0d4ca338bcf14ce1a3c09986fb10ea1d9c4018ff727062f2a6b6c6eb1ada2db234dc6eb0d36277272ad3df0a351a6e4e7869b07363b6c4f5918b13cd1a6e34d82fb13bd374614a8dac9adb1a3c9a345698ad21574335439b8dbe27b4275839b06a637421cdc6df07360bec5bf86df09b2519c5d4439b8dbe0e6c531455d8aca3d6a1cdcd6d073615746e84e3985120a122aec3510aba1b7c71c8ef1102a509c2618bb29c731b7c26c81331c5e406c0788f65174138d672885c89adb3b6c38d8dd109d60ffc6b6839b0dbe13645d484f314c62ecc09984c31f7a2e8487c8f649ba30bec36f8b7e9adb0bec36f8b7f0d371364a33467588ba01522e4c4f310710e6e36f8b2a85f71b7c1cd82fb165505fe0bf813709e2141c3db8f1b0fce0bfc37d86fd070e172404582110cea155c3c887930f2a20943ae87370c261792345c10501fe436217dc39b1ba2045c37586e705761b7c1af833509d63724345835b1bca05b458d82fb1b22015412d8d6c8d1718f4375839b1ba213647068b250d9e0fb47a98b1b09e2273c5948b211f4a20d426193530d16114c34d89889c1b05c47344dd18dd60e6c52386df06be0cd46e88e0d1c5705dc6994e0d8736273c5d281331bf33eac8c88b209ba30e6c5224da19aee2052523ceb9263a291a6b6c2911b591cce073802b0e660aba1cdcedb073535861638d06873735841cd8d6d0dbe1bac1af833513d6374c6ff86eb05a60b245b689bf9e064564a46453d933e05c44df439b867635b427584d90736368476d853d2082268c530868f253216343e68a5a8a7b3b6c6b6833b1b420e6c3678e0d1ba237e46ef853d01ee163229ec53d1735377e3478697173d374636f86eb06be0cd46b684eb09b249fc6ef8f6501fe041408f8e2b05d61a3c6e84e2ba1b22982706cedb1ada0cec6d0839b0d9e05c44d18a6109f20bac347872d2532163402a8a5b01e246e26fcc9e710d627926efc895114a24741f68137121e35dc40a943e82cf045c0b881668e5b1cb47cb4da187360cec6b686df0dd60d7c19a8a530dd623f448086e705761ba427586cf09b2045c0b3817116d221ac7e38b6716da1ab47b281050d923d0c862945087371bac1cd82eb1b410e6e375833d13ba04cc6b684d907362d8ca2e8b671eca04cc27c86eb0d9e03c40a5876910ee3edc6d0cedb295535de27c84d91de24e0a1cdc6eb067a23f4480833b0dce1b3c26c8d7716d221ac7e38b6729561ab41cd87239e821c8a6bbc13309f20cf437584d91f3e01547cb87c51de2406c0a587cd16cd35b676d8d6c9ae30114a284d6d8dbe2ecc6b0c6df0dd60d7c6a7c3351a9d35463e283689a9f0bac6e94d4b8f6a1f0a67fccff1fc23f546a589c9202e3f626a5ccff1faa))) (q (q (ReplayFast.packedGroup 6 0x10d4942c4db1ce549ee2728164a4f3406c5924ac79f962b1a517cfcb145d49ce5d49153165549c652e8a4514c649be07b91a88e7b1cf43e04f05a9363c127f1c6091fc549a69f786faa4931d7c77887690f6a1f1443b948d06ce0da49248624a4ab0cf4099814b0b1a26fc3af8ef11ce21f1478c836706d2043c924c28d1d1d48e6a46948b1e05415e37988b51fc13fee1938ffa9707015448acb9f20ae478491c89151ede296c55082ef26fa164c5d181331f2e1f0c3e38e710fd22e0c34f84a3230a444c9e24b839f1e1b045c18497277a444c5c74915a0ae48e48f089151ede296a48ac291122a2e8ca0991a523cf2e3c0998f99a8fa4a5430680af28ad24567cc891526453e661ab829106da1f1c3f4891523ce3e6471f869f1f1e2e0a8f3c29127ba2b8c48cc2951b89245648c891523cd48e682b91e116ce0a4491c910914b62e8c1ad83ed01ca2454a19523982660a445b3833d22123eac94a8ba3171e02bc408521586b2211a909d4871fc1479e89a8ae292ef2d9c4bb8b9aa3c342745bb51d1842a2b728e7c04f203130963db8c24a283046409650ff816e0ea422790fe8c4f118c71d91ed0c4d150e3798542a1f7139c2749174a0070b8c8018250a13b4c0482b43739b5a0dcc6f248b78c2a22da82bd0571735423610592d69cab13c436b8e54a0af05cc4f243538bba0d4a6a5cd4b05f930b608d90d702d52ec6134825d02da4274129486584323e8242fc4f322cd1ee603e904082e705cc3dc897687e304dc279833d10be0da4432814d01b2032c1f848658ebe3bc47388815239d1ee60b9886509e63b6c9448bb1185a1ee4571832b052e2e7c41a881521722e82616cf59106a2e7a5d8cb9f106a4f745d84c2785f63f6a5d8c8151e363e4c5d0486582e621945d89141174605bc08b86dd09e62e7c798883500aa0cec409816b1e5e03148468b8e976347440b94865a3a221945d884f321f6296c77e80f120ae309c616845d28c63c0a82bcefd01e213cc48a891920ae2e82432d14115c605bc69d8864a3a343ec66d8a5aa36b206c79451a185b60b9285ccef10dae3c0c85c8b4d826e2d3418051978c32170c74c514194b643ee8198ba2a19343ec1714f71902620543da8ef1184b3c6c3994bb18dba1b5c6164b4d841646524bbc0fb16ed05ce0b989e492270a44955916682e705cc5b348cb8c323a622edc5db04320cca39cc2fb2191075e0eb875882e705cc8cb84f30a2e244c4bb8a5b1ee20d545d880af018a1ce45a6851f103e1d544654b099eda2bd2465c0e506aa045c09f8dab184a232c584927921b130960728355022e04fc6d5832526e243640818df1228204aa5a6c73909e62fac8e889799d622b724bbc9130a2e296c7b88355176202bc0628b7723421ce41aa8117027e145427991b90a3e204c57187ef042a25dc356902d230a4fdc30684b9074e10dc5c749778e7213cc28f881f0eaa20547788117171e25dc1488eed01e23fe40a584cf21822e8a4bbc97712f22d3461391b5184947465fc8bff2426147a489c517122636ac52d8f7106aa2ec457185f9853203140728355064a47849b890d68bdb17b42fc4913a3a218f428b8a5b027e3dc41aa8bb1015e0314072891315ea47cc14c91e6a3e73db457551e78d621bac741862d0c6a085430092cf2692017c2a581990b5215bc127840f0cd94786192860101564b1a8e8ca5b2373521c5714917a90e2b72489cba31742245c4898b23171e46d6229941f102650f430c8617102a3c6c36884f327ca1bf48d9c6871d3146c63728fe8a35b0bac1b651a189e601545cf93232859465e0b981510a2e2ddc8cb91a1173e2e848d3c1770d8546865938ae2a32f465c587919f974624a45d05197a82e465ca098133101601528cbc50529762b8a8cacef11e36053437e8fc781424b5a0b9c1731f8e465289ac63507ce1e9430385f5226946565d1834d15c645f619091e2a24b11b497e4fc7a2fa2e845cf86d120ee3f1c19d8b23063e478c57141739e0205cc5d147eb8a96181c985434b81564dda0b9c34b14b644948be835f09e604cc0b98ba10da21174a0f88151de23c6c0a686fd15c602843f55125a24a0c84571517d91de2b8a8acc32b25954556228943ca26717d410c8250a2472054a1351218c0219aa3f5c5dd06421faa88cc4b721bd43a630083e69eeb103c12a4eb1864a0854a5e4e33842a0d248dd8f749b9738cc24c4733826e523427c8f931e0645a458187328ec31d8478146b5a1d23b9a2c4ce9f0b121ad26e3c171022e049a6b5c4fd1f81316662c839491c706140c38eb09123238c44848e980825142471c8e511d2238c47b84f319d5355615c82cb8596371c6aa82d11b9535866b08dc8859735ac6ad82cb1bc144460f8857f00bd442e687828083af442c0eb9241222236940e18d78a2230714982510b9ab6354c0f181cb18f249046a64c8b83ae356c6a981e318f1075e8858c9503ae322a885c1dd2215443e1c5838d087e0392755c2b11d55441e9728a5ca1f319bc687c62f01ca498a313c4e70c4e206a102c479040934069f986c680130054004810a823b435c08e4cf19ef21b1a432c34f1dfa128401c8117023605ac432810b00ae47e436681ff07c248da00dc2d31981002e005801a85ab343c16a82d105a633c216acd0105aa356a87ac16f1345436e02f8280a1a3) (ReplayFast.packedGroup 6 0x362e0e082c305220be427b84750ebe3bc43b487c510ee3e5c82882f50f5610a467f820f064a085414a8d8a9a6313f41298427084a11ac745473d818a4f8206fc0f71ed502ce00380b301be01540038ba91c52207c7ce8bb716de0a4486a40df80aa1cf406f4827867e2c6a39ece2910263cbc39e86c709661a7c82c9093067e29bc3068615228a2d9239ece29103e1d547ce88151e363bc4409850709ee11d4148891308ba29bc08b8b71026e1b5c7ab915f0f821bf407883ef0bba3bb43669285258d037e27b84751756142c368829116d2247c48d8137067e40bc78e927d06d2028c34286950c1e184430a87c3104a1cf2059c055000e037c69884f701662ea471488151de22cac07b915320363fe49388529099e03148608b96816734c400380df06be13dc1488ba91c52204c40a8e711de23ea40bb8d23126624dc531813306823cec5e49105054e34dc36d80b30162043c12f82590e56346468f8791104d3ea6714881f0eaa117414889351f513ed609f835522e53ea649c8d109f3703142944d31800e037c5db4d119b56045c09f852919de02bc92f40df81be015468882911a62405c9384d31822e34c49378e2908ba204c29480af018a42c45904d31964a0d5407b8697251a41fc79a8495018a21f48498615172134461af8d3102ee34cc1928d109a6336ac36882f909ee045c1488d31097638a4489845d1312204c40a881f067617847978f1b0eaa41fc58680af0d0a3bb436380f102061a7c82f9093070a184443d8f9b064a232446390d69f3736b47a3c25b1b2134c608b8dab06aa248448e907f21ae02bc0628103172204ac22a90b100d24c1a06fc05501be2eac09ad26f1659037e99b90b306be05dc08b84f7175612ec7148815103e206477887fd1e361d544278291122611746d6833b108e02bc77680e101be03c405280a31e6a3fe40a584870d0a1a5437e8135070a1b342ef858b04c219546c0817b0aee473a682c33f12252c7e5b78b0594c640cc5d44af79f6a03cc7474af18aca16ea547cf2f10ee3414389494589ee1a5ca14913c891345ec24448d1868204cc58f8b6a90e32cb45928093925249ca003c0070126234417d805186be0142003cf9b10e2001c4a2848b15e125167cd80f71db6024c4688481151e234476d809306be0cd44a28006951f293c547858d14d525160b891931a6123467cd80071db62514a26844911a204cc80d875f1ce21fbc1ab8e410c1a18e49e18b9495e33b6c530494591a23e6c438c13320361d8c3ff875f1ce203dc0498edb23262ecc4389087092e2e249de91131729234676d800715e22982382c3292271001e7cd8fa91db6001c2e2d15314c101462828fe306661c12003cf9b01ee045c7a38edb09ee3ea425d8e29108a204c40a881f0d321fbc77887fd1f3a1d5480d8f57028e121c09884cf026a02841c78e7311a2251457b936f0c1217145ea8423077a0a4422e845f000e03845e380510865234608b8e7306b23f441f68e47162a0a4458288d108ba03848fd843300a2001a7d4cedb174d3e6e76d809316513dae34b8f349e8f024c76d8f27a3262ca47938ba680db1d7c28684750ed221dc82887650ea239c405b949b222611549da80e1217a184c088810f01be021c03692689a97352c1b443bf9ce25092049c093077e35f636f86f3088739d47f043bf9db60efc5d98093174a3b6c5b686d7026e024c27b84751afa3ef453082911f564a541b48b95015e1f0c978863908c2110a6bec92d1af93ad677887b7247135f61ad83ed01ca50ca1dfc3bf01263b6c27b8f6f14c2261689580551b1218d4192835726e21e9415989311dae44d414886eb042a0c642748131130a36b40508239029a1d947788751109e1f147cb8aa701c6037c6be81e9016e3ad47a38b94930b0c9410a835726e226544c24ed78c0e485a578c17115e1362622d845517124ef45ca4093877e3b6c049835f174e05dc8cd8b1196da0fc45304aafa6c64b3a315cffb0c5640c2049c3bf1db6024c5d987098a0a182436f83310e110efe76d8ae881270efc76d8b1107da3e6c57482990c7a024c16184f708ea2e9c25d851d102620543da8ef11e362db409b86d72172457c7ab862520a21bf405080a301e203cc34a85e50c0220dc16d84290f3e0b9491e82af045a36221dfcedb16220fb408b8f9b15d20a2c27b8481174e12ec28e88151de23c6c1df8fa922be18945ca8aa701e2120c06a93cf01d22e221dfc35b0c5a0a641df83ed01ca045c2898bc7155e114c0ca8ed70e4a138c7b58203041201f474f4ed7832a0d6c3168299077e0fb407281170d621acc6e685ef1dae06e442c80af21ae09b407e824f0256028403480dc9daf0a641df8203050216a476b4f9b96224bd427b8edb07da045c2408475174e3e6c9778b6d09764f54409881f01e204dc36b8f9d0eaa40244c492f101424a2a97ece731dd94bd614880549edb37941b08dd296233b6c57a8eb11eda2c426e6c1031b994bc61f783f70f8214245ca4ffb8dd63fea977cfa916d94b5e2f983e6a5ab0d6472052cd85d2288a964c403082613b2315c62b01c94b1e27b84810296053407880a1280e04aa1cdc13320360e6c4384f418c7203947a052b787b61b227a6c26904f6045c9fb84b9087a16d49774e7d9cfa25ba58fcb1f1e994aae306904fa09e1952945c5dd1dda)) (q (ReplayFast.packedGroup 6 0x4d425e8bb68e5b0a6408b85b11b9a0654873824f0406085c136826b212112f625d9341103e1d5440a8f1b1de2204c283811700da18f400384f708ea12f45b8893f12762aac09b86d71eae457c312828b20a20a9c37e80f10d2a17949ab883d17321cc47ee44bd89764d0440a8f1b1de2045c036800709ee16c46e6829d1dc212f406280e521ae03f409593cf16e22e640348b8d1eae3c2431244bd80da16c414e8ee109ee001c25d81171b9a07049a088151e363bc440987b512822dc40d581370dae3d5c312833b05fa03cc7478f388357045c0b6885902623eb48734135800e2eaa052c06d0c7a001c6888135035612f471488150ffa3bc440987ef097613dc2948f9b015e2cac5cb893301ee406c2298f0d028e121c267943d0d321a2405291fb0c2e186488b44bd9c52205478d8b0d0d0a204c93788db11be25ec2948f9b015e2c842299197287906ae5d481ab164a1cb455141ab8b62045c294829d164a4a3425e8b8500fa3c8409582090c0206aa09acbab026a38b4565828b16be03dc25d84f70a523e6c0578c1f08a6146c82f883f103e0e3c60c87550b5e11b489880e09c5b16c45af80f7097613dc2948f9b015e307c229851b20be204c40a838f0fde3bc4364901b1c5a133c8fd8c189e4301f49d291249e13120c0744d1180da001c7908f9b1a213b3676690589a2303947848f3b15ca2bac714881f0eaa205478d80e512f617747ea88c70a5236ac08b90d71a22040c224908b02553cee29483551b560c949b890d7020606741734d0586aa0c9414c8fb526e21b3c86b86fd0bba3412790cdab0a5217e45764f099b5604fc08b85b11b9a0a747708cee983330645a2926f1829391e368942a9c070c5c76a831c96172c2c7ab4d938a0a17f47f484e72756109a382c70515c9362e1af8d65a4da357686e83629a0b0854192819d04992bfe07b8afe91a304dc36e833f1f523d5a2f8c5050be101b602a806d0de6001c468848b0a860a441af835d14de3f846d78de5047a08dc11f8227199235947018f091b25234600388d11a0a362c6ae84f7122629bc27b8913067e0cec71488151de2045c27b8b1b01ee406c7fc8131099e05b486080c516c9362e6ae82911b15352e09b86dd067e352a6c5cb69026e0cfc79083689abb2eac71488151de23cea682c8d100da001c6828d5d1b1638a440a8ef11ed613dc489833b0682391c522813120353dae27b8913068228d26c5c2911ed5357614884f7022e521c29480af018a2b94714845d102a207c778875501c201a409580f102963fe426790c115c1341635a8d8a91a3001c27b8d5d1a0a407c7fd88d0a03f13dc5d58ffb94de244a682cd5d00da001c08b901f1a0a40c41988c4309ee244c19f88fd12023fea818c331188624744908ffa9a0b001c0368d5d203e13dc5728d0515b5407e08b8aed0662310c4a0893d1ff7468c19884e30dc61b848f5819f10363de480f4fa981e243226aec06d06be35740bb900091a30d7c0bb829111a22972784c0a31e1248f27b5ca5d1a062c9279dcb71026e406c5964f218f8a3bc493c4d8b94ca2cb48a98baa9abb14a406280e5017e1b941aa813f1d06045c1938dab1a8e040c173803b025530b6198926495ef1bcc909476186822daa39dce4714691ad6a438aec81bf0cfc06f460f90fa3bc43b0406d80da015206fcf071be62bdc43440b382e21f7a036c06d0166001c27b847505222dbc09b8bb70a160cfc36e927d205e0da4307861501461f0c3da87c10e760bfa059c06d0166037c1818291202e1b44529890111fa05c43ef8b650c2a1ad2181c2910da2142c27b8475026e0cfc93e8f1d205e0da430786110c2a1a1434a80a30f861ed43e08303070e4522547c6d10ebe1da454747a19f0e008206fc06d0166001c616829109ee29bc1b487c30f8a1ed47788f1b01be2dc409b86d71e3a523417f8f5722be1bf407980a30f4248f2616c29109ee05c499c81711df603c4081811716e23d5c77887c506d20cec49e8941185901b603680549a070d0407b8b6a80db001c059806d176e3dbc5318cffa34a212e8c88b968ecb1184826472d81be0a2c174938c80db01b402a4099852a4b8a036c0b300da1d947b78291202e1b4427b8a450d2e44f406f872d092a12f443e82e90e1e295c511861501311d967b78dab0522405c67f83250eca1f14425887d06d20cec1ce82b31aba340c52c4d5d89fa229c452846107ee399c6ae901d1dae18dc8fb4d5d815602a49514d0388aa185432a90930b163b323b2c6d10522405c2408ef11e3625ec2ee876509fa11841fb901d083e028405580a9028e4a8c07890851e411d9652c84550c2a1b1c34f870f1102213c81f86548e9f0c946e84099a8222962036c0b3000e01b47b78a6502662cb482580df28ba125c3b687c5171a444c9948b9928222aaa036c0b3000e3dbc6c58a65155633fc192876501e24644148893b127e04cc27b8b9908aa02dc0368dd31b5a053427e80a10e9e2e34235908519be031c13080991aba08ec212474f88aa12f403791290b2a48ec3a74765842a0c94148893b127e250449e81331b5613dc0a587651de201b43a8884f0f8a2e641b4833b1d42340c22d8b8d1c964fd405e80c306960082681c7df08c250546818b8d024a333a6c5c00709ee299428681331b16053467f80a11d770c940ca82151d75) (q (ReplayFast.packedGroup 6 0x2514681839b1fc20a448c988b500a90c0e049800700da13dc04580a511e223cc17a8b5b1fc222d45ab8291234a2d2404580a5068204cc7cc809285eb0d04491901701960a446e588a08563022c1a08133012601b45d6947d252a183405780b728ae2f1a003c0a501260bd47f0830305620cc4045834102a2001c1af835d1bc90ac617a82b08607024c17a8fe100da434c5d942f5811602941a081330586142c27b84750da2248c6f98f07202e032c34a82910516228417a876d0f5a3c6c3f38821264e3352052c06d014a2984049817100da3c7c5d940a5814a01b4530809302e2022c0368b6d060645b402a449b867e2db2238cf2f20b10ac60368bb2814b024c0368f6f14c1024e24d809300da11c418a8b6c8127024c24d806d014a11c41588b32862b1b7419f80f709ee3d5c3af87b5062a3bc43e28f2f0e220d9c24a82c923b5126e03680a508e2001c27b8c3516ba2bfc5ed4471814a024c238806d0b8a2ca2238c47100da121ea438ae888e302940368f26866f0d0453042b19c52205477888131e5e1ed427b81370dba0cfc8af82ff05fa3d5c3888713010a172c10880f30d4e490a09ac6190e1d037e099813714d50296045806d09ee024c25d8e291026205477880df014a29840998341066e2f2206fc093011638a440a8ef110261ed425d850b058601b427b847516da04dc36e833f19d6457c17f87c12722021c39740a58126022c71488151e3601b427b835f12620d5442380af018a2e542298b9315d21854a43839d00aa2ecc1588d04812701b45d3408b800e2ed4036c06d1dde037c04580a500da001c27b8135012611c488f9153163511c609a8341026613dc1af8b2501ee0e6c80d875f1ce21ed4797835d16d2441445086dd094602bc17f82fd0e2e082c164860d1c722c2a049c08b000e01b405280df026a024c04583411c52204c5e48e29102a3bc409984bb09ee0cde9a6939081271c1409a8093068221c44a28ba8826b04d4537833714ba11c479c4135866e04d453181c106be2c9c1b1447185d2291219bd0dd144504d6379927081bf01b4777847101160294036835f066e121c06f8135163d037e04590170516037a243d0dd00d9037e04589290da2037c5b44337814a11c41af808b00da0cdc6b28b0514d90cde052800708e229bc04586f3066e28bc145900f14b90cde1af86f308e20294003835d14de05dc69683371a520b0c03681c10b62065469a8d130aaa163a238c06d1dde022c03680a508e20d0409985eb09ee121c5d484bb1c524e444098815200e2f22243c929202e0a2c55190e915c911c67f385eb09ee121c23888a7114a298c71488151e3633542ee86cd0d8e169c3558f7924c6397c9a444878bd6298c52e84bb1c023e42045c0a500da001c0458eef090e176c2ce408b80da0d7c6b2806d1dde001c03680a50e5a121c5378bab026613dc7148813102a2dc45db893f127639c43da849b1de23c6c36b8f19284a0bfc0458f030dfa0444087869d01ea51fa396c0a5000e2992243d1b1090d17ae37286c70d9a0c9c7fe85a715f61c0c26d85eb0cc649748878f788b3b2eac2ce8a9124de2942243ca65090e3bbc2cecbb7175649bc43844879dde2edc53284f70e5a2eac25d8aab090e0a2c767448782664d0440a8ef1029a028449e894106762bb4192821505320e7412882b3090e16742f7472d86be2eac71488151de238bc0788707a23249622fec177244d121e35786ab0bdd11c61a08a5c814b001c03680a508e2362c24584f721ba176c2fe84bb1c52205477887fd0e0e03dc243838f1b251c1e4138a9505164e422fec5db09ee0e3431285fd01ee2a8c1458b0b12861b8e28287a91f0517f61af889111da340437185eb0c460d8c10c941a8bb713dc1af8bab09762cb407b85db1eae1d8c77886cd0ffe20542d784870a3620e41c784531c7630422edc949128e340428285fd0dc6188c1fc85db0e0d189655182e9164911c61af94871ab90e3619f8b6882ff343c1c6914301c904d69368362814b01b4052811702e2383426d816508e23bec85f805721ba48da052c06d000e0d7c0528135066a1cb43fb84bb268220544098f2f0f6a49bc23a862502fe2c6a312c4bb2682205478d8ef110261ed493785070c7a13dc23a8b35026e1b5c3128f0320a21bf456c86850d2a03cc14c8b4d0bca491441b47f79c5220547788b6f026e406c595472d97522eac5b4833f128a2c920d5c1370f6e4c348ca417f8da205fa09ac1350a160b0c052806d09ee11d439684bb1c52204c40a87b51de206ac5b781370dba0cfc74b915f0fce0bfc9c880a30e5f17343fb41ab8e5a38a440a88131e5e1ed423a86d1035605fe09b833f05fa05fc38941ab9c52205478d8b0d0d0a204c79788170fc212ec0d58a9911fe23ec586897b0da218f49ab8b6508a61cbc34f91970e1d1cbe79986c916c6162ca0541ab9c52204c79788fd11fe23ec48088151e3625ec58686850da23bc425d81170c7a13dc2d88dcd0d921a7c7c8870f0676170c0d580c511962d92396cba9058613dc5b4833f0e5a1cbc77887c506d20a2c551472f89ee0cfc3688f5701e6247c48d8aa305164d5c7738d4b1e3a2e4430b82af0d0a1a5430c872e8e5b0cfc2d8872d0ebe3cbc766472d853a16c47708f5722be03c40508ae50c02248439644bd89ca05b209ac0a5000e) (ReplayFast.packedGroup 6 0x142e7338eb31ad5119e02a88a5114e119c2698a6288cf3b6c532896705221b4476592871ec6295c51a8f251cb24644092840f14b21b1c38b869f052a22dc0578cba8867024c03c800714b6015476d9413052204cc7d591e717450bd61988de4824f13e417a409380f2024c09384671ef603c4219850b1db6186c49e84ce8a172294267d1f9071243ca219cf7b01e2123c86e8edb0c4a297460184331755119e049812700f2001c6c5835f173613cc52d903728262c8c233886102aa0d9c07882e90e0e2a82233d0371745049e03c8093000e142c09384cf08cd186e1a08154899f3dec07880551c5e3bc440a885e88cf3b6c7bd80f108ce29941cd8a5288cf2c9c51a41279db63dec0788a5d18062eac0938054886704cc6f69380824f0a445b540bb866230b48d181871035024e03c8007012602ec219812706be05dc39784f302e60fc42338bb7127224d45b78341280a2e5c317891108c641b482684b528a9119e494893d12822dc42808467099e2e6448884632846413475984b52461133ea1f88151de24daa233c60d0c5e1c9c5cc4433824e2ea43978bab0c362c92093ca5d14b613cc39788a714c62294532830314a6049c40988150fde3bc47b38f630e160ac40788a57071e14440a5814708b229642679075019203a2093c839287e295c52c85af072e119a05dc07901261eb405d812706be13cc0bb8d33067201544898291285a0d045968d2305d21c42093c2fb0d5a13cc02a89130522459c22e833b10321c9442792aa817701e404987ad024e10cc05d412781260bec356851300f2001c28587ad026611e41af8177175213e402a82910a021ee4392918506760cd45b4943113220da48178fab1a42495408687c9014203345728b91052a03c425c81272462213c83e8fb28f7304cc30686391ece2e440788f048f5b0d7c0bb8a5d09e601546998339148a50b4148931725991ce610a8aae8e5f18b439c47178d8e1b3435785ba8e0b0d745378de48bb704141d0458f9d66008410d902c89330c4c8cc831881772d4405d8c30886704cc6018ba909f22c945d58df31e0e405c1698a8f029502ee4c08983017630ca049d1df012506ae94d8f412309055671781551de2125c89140bb89f204cc6f98f0709320b4c7bf409380f2001c1af8977161e2e6c8cf8a5a80f301e42458079000e024c052c1711e49024e5d08f6f1dde390c0b8811717462d9c19f80550c1e52fc3ef8b8e8117061c38b4079800e029403c80930176022c7bd80f10736045c2798b0116c611642e48af31026205440f87ef1de23e740a582b1099e39cc83a82ad16ca0cec9ab891300a902ee37988a3011624747bd80ff020a2da41c680f1017643cc02a40bb8dba04dc148927d06d2183430a87c30f8a2e443da8ef105fe051c10580a10176508c010409380f20294003809309e6022c08b81ab16de0cfc1cd891301e204ac03480551db212449ab8b8b071e03a45cb41ab811606ac1af833505730c0c36884f311fa2c6c4808501086620547788f1b161a3d9415680f1057217ac19d8147201e339406582c919b110ce41c9167287e2d8c02a852716c90ab6280890111fa045c2798f651ec603fc0828b6321b2172472882b08357477c045409380f2001c052808b23be0d7c19a838d16d22ea459286dd09f22b940498055053206ac3e2887d06ce4164312869f21bd024e27c81370522352c78e82ad24922c0a03cc00700f21b9408b91b9110e3dec07f81050b1d01e605280070a161c142198935000e02942858705086614a40578f9b01ca176c08b84f306be17ac5cb84530a3e204c40f8aeb287a1d5430a8eed00aa0a2c55490410f7201e404944338a5202bc2ed8f9b06aa04fc28a835f0a020adc4878e8326e2114ca1f84e7067210cc40983a92162242c85680548e5b0a742944717873a231a382c50b123a0ade2948f9b01ca0a762f58f6681273e6c07285290bd6045c09f8cef208a0adc14e851501261abc35340938a5202e47cd835508f214540498f4d259d1bbe1488ac28bb7045c083920b1b563f34095838909b200f42c7c13f06aa1c12285c1731735029628580a50b1e176c377871389e63d9c7b180f1171a38d47ab4711852a2aaa377c50b014a163c5b845db8a1602945d5858f8b1e13cc35691df05f63d4c1f6835b0e4a183402a93d50522459c40c884f209d163e35691df05f60d6c392891d1ece259c15c867f1e810296052850b800e142c2c78f7b022e03fc2ed84f329721b9444391f91ef6011c09f91b10dde244c19d87059d064362377c13f132633ba2edcf7b01fe045c8fc8047110e52e409f898b19dd163e003850b0dde129429480af022e04fc28a847912822edc49e89670a02163c2e28b990972114c2ed46ef894a2eaa353c47912ce140472f94888bd703fc08290d68bb70e9c219c4f30a3e204c21988148b8b1abc7bc8e5f20dd10ce3f784330b3b11e426783ef1aee13b22c7cfc10dde397c7bc93b08a1712945d1439b867e13cc36e813d1ead0c5677882b086071b44279833f1ee204f48108c2510f90ac626d813127050406304926a814b001c045409381ca14540c1905d1d3d022e1af897680db04041d040078116024c03680a506060ac41488007062a3bbc5ea4007814a0c0c036800705620a440498eef16ad0c0e04580a50682001c049806d0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cb447093608ecb012c3dc812705d604f471f8b8d121a242c9b044338f72012c093848f0eca10ca3dcc05520ae049a3d6c13d17191d9657b8126827b116c09e461d8aee1872312c625149d1d8e301804a8ec3153c787472f90de012a391cfd300951c5e884804a87173ec4025417f871605fa15fc2dd057d1c4e0138eb88e2315546ac46fba64a012a343cff3009518c684e89fe8c5720d402540798d6e01e2310d0ef009512c69b8949e87570e1c1d5421fa6e2087a143c6af0c41023e258808e800f0a1c003449d86861272312c6b71491184e2b98ec08b3b44ec0254127824e3c922c7c2992241162672f9263269514e619c8dd289f70a64967449b885a2672093ceef024d121e0658c6e82ab0d0402594372571049e02a8171024e05545318cff176d0556093817109f63f340aa430387ce2aaa0aace590892012c2438155165a464471f82eb0605121e02584339cb2112471f8383027a295a1c1c2eb14890c0e0aa84fb0a1e04f41818c10827b012c27d8fe4824f13ec09e8fcd00960a4459582eb235a1f1c0938b97277a18e43b28b8b074e0e0a093c1271ec62e2a1c1c4fb0b22116c4b0413d82e20e0c8ef804b28721f14148813d235a29121c1c4fb1f9a0e0c7b1835f066a012c27d850f08f21adc5b185911bee15742db8ecb023e15f21c1c38309f63f321c1cf630bb60a4402586b70dd605c4a30850f08f23b2c078843305d60bbc46e8a950a160e0c566443389f2012c1b687c51de23cd40a5868f026629121cfc64d1bed049e27d844d2655037e35e864d0df1012e025839e81670d6c383404b80963bbc093807901be2ed45b6805509361b741488ee7175a185453080b31729037e0258eef00f2464472180df1f7a01545ca8fab14c1049e02581271dde121c372847900f2176c7b78433125a24c402a8a610a1646945ca4487824e1b94736863506ae44ac72086390c6218946b6439b864a3ed2093c127014a012a093c07914c201e45d9892b125e049c5da84f9026624b4025946109f611e42878eef0bb601546c48291027a2ba45b682150dd626142858b29172a02dc18182e9154e0a541cd8d1b1d9603c40a5875f0ed2508485e88770c261bf437d85e107431a1c43d439b88f2518437585db0a163bbc2878ecb1ec60e0e14a83570c6a11e407f8125023e2a240dc8e9f253e163a181c4f902663e5c3e187c5276a3bc4158859c85731bac1ab902d1daa0c5a0aac4f902660d043688ecb01e23b7a09ec33d28723542025c079174e001c0b9804b00f22db4181848f0a06055415c83a1091a0e3c7e8935709e601e45948bb5172a3b6419f86dd19d60e6c09e8b89058e457c07480d51a950c0e03c8bb30706001c1818712874301e41c180f107362ed21c1cf6702aa0fb4279807901e23d5c77888150a3e114c5ca433788da0e0ca5b4155809601e4588409389822e22025c079090e012c19b839f0572024c530892d126250745ca81550c5e1444a1180f107423aca025c079174e13cc0258b29125624bc24382b90c7a14a47cd80af172a114c28f8813102a2ba4a1e8f1b290e185c30c8bb31dca46cc4bd438387f63b641cb846d01fe3afa025c48700f20e7c247804b07062e9a243c079176a44ac15c404b8096121c6d585290e1a045c621807925e602fc496806c890f024c00381728097024c02584870a720c941aa8de48a7301e458c44879d620d64243439f80f2001c5cf404b8126310c15c8079000e0cec29c8c2b1336266458c810708f204fc08b8dab05320e7410a8f9b19de3a84159804b073e162488545399d620cec243c2b9027e1bac741862b16122baa0bfc5390a8e05fa036c0b900da435a1a9c13709f21b5c8b482ff06a61bf215cc2b900a9119e1488bac85730ae403c8467012613cc219833712250e0e03c8a6112522eca15cc07908ce024c27982b9176a126c48942b9857201e424342b988ce01e41af87110126001c5c18383066a2ed415c8bb28707119c03c809309e614a47cd80af176a2ecc5ca845d0706459a388c07908ce001c5c1848f01261c445da8b6d06062eca388c00700f22e0c2338117020e1454979813f06aa36ac49683a121b1186e1ad92a088cf015403c861b000e2e0c2338503012613cc5b69167103e1da43e68f5688cf186c00380791706119c3888fbd012614047b280f102aa2982388c07906be0bec19a835b0e4246f41488dad16da09742b44467800e01e45c181070c36119c7de809316da2ecc7b888c31db22e22233c00700f22e0c083811706b60fb48db80e50126119c49687078e463e8a233c35b073e136426d872102da117414884668c3701540038079170614047b283571c8218e4078861b012601e42798a61172a38bc22894628c4b01e4496461b80f2186c4c78359022e41fc375813f1d06001c14e8b828c37001c03c8b831f360d64375813f1d06045c83f80e50bd646dc312845d0522186a312c079185e0a440038b83185e261c1ac86eb027e3a0c08b907f1f3617ac60d91b708aa186e96a846784d236da219c0791769024e5d3807981263bbc049843300f2119c02a861b1db60a4431291a50ec203c47bd884a8c4b25045db893d09a5186e76d8291202e46445cc80b708aa13e4148901702663b2c9438f6301e20e3c5c6814b07521d7c3b187691ce242f4a4d87e110ee444c37e84971509) (ReplayFast.packedGroup 6 0x18d42f785890b520664336856f081e4cba20fc41f0867001c5d5413d827a001c5d5841f9d622b9209ec7c70fd214a47cd8007009604f420f8ae506aa04fc3758e8326fe3e6c072852906be521c57a82b90d3e1ac438392d51c4e09a413d84330332080c2c585ad0aca1b042488c1288671bbc6d2441f8096001c9bf87c70fd21f145898b55186645e4a438fc91f1e30dc6118433182904f6025800726fe02bc1aa813f027a3b743e187ef0f8a001c592841f175112761aa805115c904f63e387e90f8a3c6c5898b55183a521c14c8c370d1e04f437c915d0d791226824808d229a0802237c62b102a3bc42798f5701e2012c78d800706be2f4c7b38976889b0a2c39144438c56207c7ce804b0e4646b454a4439809646b4596443380961a3c8e68f34883f001c48e89211e361ff40258ff70d1e4d0c5cd8f3501e2144476c8b91124a2e121dfc61522a90b66198918683770ca42ff8e3c82ab3f4402a413d8f861f143e387ef1e361fa49a184390926127c7ca40518c6a18b414c8738800f04f416c81bb000e1bcc028804b1fc20a4438b834126fa1c340a8835f06ba2a6414a8dae816302c438b413d80a2001c0aa944d0dbe0b640dd81330de604f4230844302a2291c89342d9800e5134237805482ab05540dd80070de63f841af805102a20d748f282f5000d055609e8b2c80a306ec0288155077e0a4438b8a528377150c003405182aa0efc16c8eef14d2012c94e887d0f6e3bc40288079170613dc09e8a4b000e06ec19888d085b30b6402a43bf8916001a1b5c5910a1505560aa836b1afa001a1b5c007091604f45224155800e0dac3798eef16e23f840aa8007066201545328291009601e40b88d21052a3d2c2df8d2f0b26164456041558096001c02883bf09ee12fc27f813d11ee23e45288155220605c43e287c70a4a3bc43f084491eae03c423587df1b8e2d645a2935f16950efe2458a8686d7001c09e8f771ede291216cc007116a06ee8ad80068163012c35181bb0939001e00382d90c42012c3518051174213dc0588b6f093a2eb40ddc8411de2032c8af40b1800e0b641a0804b026618840288ba109ee3f844998939027a2cac49b893500f20854192836b01624d4475d83e7032a0a5405082e701e205243af8715255e183405780b724ce0a0c5cb82b3037639142f792f928950dae1458291155243a402a40b1868204cc0258ee9145228ac1b5810f02221a0c34887c30f8a3cbc38a92af1de241e42b980b1054e1b6c80c42d985b2222c531431785162aa216cc007062e1b4427c804b0d4601441df899714b612fc34682d9161a19dc07888750b16200c242838f2356295c2c88ba4877f1cbc52d4317800e014408b81711ede13e4025812901e20b645b3860f25390b6625f868d091106ae2269302800f0efc003843303560c5c099933b252a02bc05b8811172d06ae003843305b20c5c0d5813d165624d449c913515d506ae099804b15520bbc89590a100aa04f45958935127218d427b84bf1f2e1f143e3929b1de21fa40a686c101423f8434f8ed7042a0c944ca81aa862f2edc003c43305b20c5c00383bf85222e92003c41f077e012c099868d0a1a23ec0038a9912322b6a20fc04b0d1a44ac02a83570dd612fc0998eff01e204f420f874f01162bd471f94c723221c8425b844901ca1834095913500d22b7c570907110c51d3e48c8acc883f13f4025868d225601543b283570dd604cc09e8079152a2a4c192841f08c211ac6d68a9f0e4216fc54e80b704d221fa20fc04b0d1a1d9445c88bb09ee18d41ab86eb097e3bfc07882150f4a0c9418c82b309d23b5c20f8425153a02ac8428eb2862f0b6421983bf16e20b64219804b097e04cc3468eff01e204f418b828b165a2aac576832525d5001e025868d05de1eb4003431785b2012c346813d165a3bbc02a876515561d3c5764007809612fc3468eff01ea13dc23a836d062e1f0c3e286a50d421ff478d8485000e41442ac91168f5b0bbc2cb8763a67e0db21dfc04b0d1a13dc5e98e5b14ce21b406583be88671d8c2198e4314c510ce3b182d90f5a3bbc97a843300961a3427b84bf114e294c45284fd026e2f4c5338875014228d44018485071e1ee452c84611ec11ee634684bf17a621d44018485071e3c7419d84fd0a1202041f784270c0e1c1a3d6c2d90ec610cc89592f52256012c346813d148a229c45280550eca288c89a8a34883f1a342c8845b10ba0e3c20f85dd261d10ce025868d08651d961778fff262917b62f6841e8ec72edc16c804b0d1a2994219c1711a850c5e7ff86be85b301e40288126827b014403c813d0df6049a09ec04b05d6014403c813d122a3e5c99e8ff6827b13f402582eb00a201e409384bf09ee03dc3498ff7233a0b648ed88050ffe04c426882ab1f3a21cc7db8fe1027a3bbc3b286e506520c5c19d8762827b04f40b88f6f22da2f5a09eceef1515049e7778b8280a304f45d2813300a2049c2478433067a37e2219c12700a210cc2478b1a82ab122c525413d80a2049c247848b14890146028815502791d967068a6880a310cc09387650dbe123c02847659c7e012c5d282eb0f5904f671f8ba500960bac09e80a514ad142e30a865510921fbc7979080886710cc3dc876502aa049c24791a51642123c47088dd0dca11e42ed850a8ecb049c247876511ba)) (q (ReplayFast.packedGroup 6 0x125c087811101e222149578ef1231a15cc0a685510056020c7bd80fb0df623ac473901881f725c44b9901881eb0d04310804b000e2d4c37d92b91d223082074c04b17a61cca045cd7709f23bc43d38f1b029a1be405085dd265e062474d82d7091a0aac26d8e0280db022c0368023000e0d7c0bb800726f22b92036c0e9000e008c1af817700964dfc03680bb17562c945b486fb12ee140c19e8133000e012c30187c30f8a1f1c7388ef11eca055c078814726de3d8c066805526562e12074c0e90046001c1af81770116001c025843312422b94193835726e24a6c31a92d72636349a074c08b000e02ec5d58357164a248448e86fb25422e6a05dc00700462972045c04b000e008c1af817700db4d1452e402380da03a407a8023009613cc83180fb0116240456d8331032a47ac29b853b017503ee07a862b0096008c40a8ef109e6418c3518117000e0d7c58d890111fa0bac3438fc9067625dc281850881eb18ac0258023102a3c6c2799063000e0d7c5b786d120ee454419d82ad12ed022e226804b004613cc8318a98804703d401180fb1b563e6c0728355027e045c0458dcd19dd03ee2268a92804703d46d582c31f3603941aa813f0c56204c797804b09e6418c3518117064a0e6c10a808b0d9e33bc3878023033a11346c88d630316483207ac0f506aa04fc3728e83290e012c3518acd05d63f240aa8ae281eb3e6c07a8f9b01ca14a402586a3165624d41758fc9053a2e8207ac62b102a3c6c4098f2f00964f94347908312f61a042e188db11be2c8484d88ca81d301b400380e9071a012c07d80f526362b945b48295032a04dc36e929d0e2e21f414887b71d6a015417f8ba904160b6207ac0e9000e03d207dc00700964dfc07ac38b16d103a6025800701d203d457283251ba64c6c1b08dd081eb0d540038ae5064a3792074c5291f36039402586a3000e4dfc572891d164a521c7e48ba9173621e42f584c51db22e12040c13f19dd01b6040806d01f603a47e880550dbe0fb43158819109e207c3aa8f9d102e1f8440a8ef1009613cc2618117000e0d7c9ea8291235a03d47ab915f01e202841a3870906c62b849e7850515be0ea42c881ab281e0f221a3c055052202849ea8117159a1414304843509d24bf207acb1b1cea2b6a074c06d01f612741f6862b102e1f8440a8ef110261ed402584f30986045c003835f01ea04dc7ab915f089a03c4050846f15d62e5c5548453052a06549e78b8b075216244bb82e5068e120c074888907910d1e1a384731c2d0d1e30082db0d9e399207ac62b102e1f8440a8f1b0ffa3bc440987ef009613cc261811702a2001c1af8b6511f623fc5b78453089a2a642858977169e454407880f509a213349e7814d16c647ec065873127221efc1a3450b822e041c9e78b630752162224ec35b05f618ac40a87fd000e012c1af850b1fee12744bb450b965611bc58d449d8c56207c7ce88170fd22054778804b09e6130c1758f9700aa18b4392869f1f2a2dbc21cce911ead03ee0368aed093a18ac40a87fd009610e407d8ff7165a0cc477884f316e2457c22680a115560a540ca918281f703ec5e64439893a18ac40f8f9d102a3bc4279848f0a0610e41488b7100aa3d5c8af85ff01e2028406a848d27a23b641c78b9901d22e32284c2b10d163d9224ec04b0a12127428580fb26a62eda285d3eb17b912768ef849c8a13012c5b88aef176d12761af804b1a9e2cb2036c11700f20d7c09f8f9b0a520d5407280bf00da1bac741849d290e3f441b185091706142c6d58dcd1a8d142e31588150ffa012c7fb8acc8a130d5409f86eb1d063e6c072861a893b2bd424e8eb123e5127657a91f306be2bd4358813f05720af40068e270d3e0d543758e830a5202fc7cd80e50c56207c3aa8f9d102e1fa402584c3022e11347b393dd0d7e0bac0958b21152a01a422982950a164bd4821406d8d6a01b20aacf9b01ca14a428185eb1ec901b61aa815500da061c1ce88d680db05540368aed02aa18ac40a8f1b009613cc1928fb50d9e2edc8a88ba280db3e6c0728dab0a5202fc0364155827a24f415b413d976e2cb49378ba2810304f4219815501021b7c0038e7515c902060038ae502aa14442b7804b000e14342928195052a2ea436b84f907da2e442848137022e0d7c24e886d10ea1ed43b387e50ea6200c0a68f0301e24f3c5c284c5089e0ea42c489770d1a020424283ef071e16a402a84731bd516a605081170c02093c213820b09b60bfc73983611dd91626726850100d2249c246456f8096001c2868525052a3e5c02a8195000e2ea436b84f9026e127443688750c021ed43b3814d1e06028407891a08a4b4c6c7e78aa28a2305543e28f1b0a1a1276003804b17522f4c8ef8b9a883f18049e541558096001c9bf849d1f2e0554025800706be0cd420f449d8096001c1ad8079093a3f4428681370a4a14421e9c3d30971149600383ed01ca247430d451197064674592450d800e2da224ec2fb0e3e001c34f8ba90f8e1fa43e28f1b0096001c9bf84f922ae12747dc8b24893b13e478d8ef1000e012c5988bcb1f6e3a447fc441fa6fe374a09ec007083e04f4003804b26fe0db47cb8289086601541aa813f0dd63a0c025800726fe3e6c072835f0c5a3b7424e918505721a7c3588e270a162b4c7e48f67160d142e31691850d62) (ReplayFast.packedGroup 6 0x2e9c9728bab164a01b45d44159814a01e40258b2702b105c61b98d2082b32eac1908133174e2c941a4821523763d940788ba909f21b44788413d9d66008472f92d8814b012c052412790d249dc96e886d059a2c32025c079051a453c3798fe10096001c0938b1d09fe04cc0038ae7027a05645b08b7724ee0f920acd36909a5049e0038b1d009605640938133000e46745be4159800e2c9c4608eef00aa056415c82d7000e18245b98b7508d605c216bc4c50b2240ec5b042b9800e2df2156c00716e50a3603c9301000e012c7778b7f0266001c02a81ab23222dd20ddc6970fba406a0d5c89d0c2a444c4a784a30fea2204849418b8c1a13ea0b8c3f7296d05a6050908c82cf0a3c02a407980f2059c0b48a5d02de2b941978297069e0dda0b4c079014a059e8a7848b016105562c884c508b61a8c45b87f307520dac3f080cf079d037e0038b60812b001c5bd407980f22b9403c8aeb000e2b74948946702ea136c86688551466290c7238a3a80f301e40528a5d1dfa21548c784a1018a02fc48e803901ca0252032c2150bb6019408a81191d66428a032c5db042a0c4c9fb91bb09ba3d940b48e271d661aac25c806100ca09fa052c00716f101e606f80a5052e05d4792837f213a0cec1a78a65148a298c03c8a52814b037c0588171009603d405281550676059c26d8e6882ab001c58e800716c201e45bb413d800e241207ac00716fd037e06f829706920c840ba837c81bf3dbc058c00714a901e689e88d9092a11c4436406d8d1e014627c8fa68097001c5c040238dbe3cfc2fb86b30d6217ea003c06d000e0fc4025806d0c56205477884f3000e457c050807900a2008c51a846f032a0a54531860906620952025c06d000e0fc40368023089a288a003c07915b6008c003835f02ee02c403c80510096037c361870916dd03a636f91a281bf008c03c8a52816301b406f80e9206602c457640e9816201e456d40b181be02c41a080790046001c1af835d02ee34da058c0b1052a01440ca806d0c56204c06f8079102a3c6c77887b500460d7c5b8833d06a60d7417a8bb681bf012c03c806d09e6008c06f906314a5037e0118a64816301b405880e9016201b403c804b01be0bbc1f88ab081bf012c011806d0c56207c7ce80790162130c82d8a6f20562a62058c07900da13cc011804b01be0bbc05840df9462418c51240b1804601e4036862b103e3e74537836680f3001c011835f02aa01e457a817701bd01e6003802300a2062c19d807901624d6c0aa40b186be0c940d5407981ea01b403c805503160cec1a0804b09e602c457a8e410d3e183431c90390e4e2a7a07dc68d1f9a2e0a058c0b1155501e603c80f501f64acc036862b103e3e740258023132e0db207dc023147d01e607a818b00a201b431588170fd2012c279802300f20cec1ce82b3064a4dc44cb8dab098603ec3758af51c8212cc34f86391e821b04072858b0b8212c41cc83e881f7265c02a8a23263e299207ac0fb0316012c0aa834115da404409e806d0c56055440f8f9d0096008c00380f506d9062e036862b103e3e7440a8ef1102639c4279836902aa04cc9a7415581f6008c51a413d85de2a4a07dc051064a008c003835f1c5503a6099862b10260d0402592af102a3bc4279813d0299037e03690e501e21672058c28d0e45014603680510162037c07483f1163503a6036862b103e3e740258023000e0d7c34386fb26420cec537897711fa240495040df80da18ac4098051102a3c6c77887b50046037c58d8a4701d22caa06fc05100da18ac058881f1f3a205c3f488151e36012c261802305d61a1c8d6833b14de4cec17d8f9501be1a7c852805480a301b431588151de2204c02584f301f604cc0a6805106824abc09ec0cb142901460288023000e04f40aa818b165a2b341ab835f065206ae14a85fc831701b402a804b09e60baca164155827a01b407d859d01e2404459686870df63deca0940df8d1e037a09ec0fb0096008c003835f027a469c595413d80da03ec2ce80f10c56205c3f4804b09860bac09e8af50d3e1afc7b393dc827b012c011800706be469c5db40fb80da18ac40f8f9d102a1ff4778804b09e6130c011838306ce0cec07d8a451fee21e452d8a6305621cea07dc04b00da18ac40f8f9d00460e0c1b3833b102a1ff403c80fb027a299452288a7114a3fdc9508b82827b03ec011901114c903ee036862b0096008c1c188170fd2205477884f3098601e41af8a6515ea1a7c35886bf0c4a0ac415c80bb9c4e3d9a028c05100da18ac40f8f9d102a1ff402584c3004602ec1a08a23148a4ca47fb9365146a015452d81bb14c5014603680b1088602ec1b0805101f6015495983291ba503ee8088b2d0df62e8c0dd8aec80a301b43158443102e1fa402584c300a201541468aa915562a5457a808b8d3e3e52028c06d06be110c05d83610a7201b431580b1088602ec1b0833b0b3a03c41448133102a012c1af8051027a2cb45db868f011503d61af81770d860c5a05dc62b103e3e74025868706ce0bbc54a40b180960d7c0118383000e05dc695406d81ea01b405d80fb0c42001c5d48b69091e02c427b8b9a81f7008c003835f02ee03d403680bb0c4240045d440f58096001c9bf806d017603d41a0813300961a8c0038f2306ce4ac49c092ad09921b6c36c87c30f8a))) (q (q (ReplayFast.packedGroup 6 0x2146c8826d1b02070c90c40039b5a06c46f880030a7303646624003836237c46fd853d1bee153c6d6864d000614e46c081cf0aea034c2d4456f84ea364229cc56f1bf510b68248ce0800737ec6fe85c30362443c29e86731be236b46fb864d004e000c01d8181085a1d840468057106e008440685391b02073c30e844f0c2514e602b8c5318aa07bc08a92f6836337ec29e8df70a9e36b43268003004e12c466281b11bfa14e46c081cf0aea14c46c8838b84ea4e720d8cdfb004e000c29e84b1198a0e2c6d68df70ec220dc3c084431b02073c0d84443807601640f7807e8717009c6d68443071512c66fd8df70962153c6d6864d0a7236040e785750a6236442dbc22f04e6073229cc05903de4942258cdfb1bee36b46fe84b11b02073c3b08539106d12c601d8dfb1b5a01640f7807f077a12c4309453d80060604013856724a607f429e82510b6e15e41f285d708460e2467892348b6f14f4001802703fa159c6298c550b6e19bc21191f507c216ec2be81211ecd16de6d6853d198a009c00181fd00760f8c9ce85ad80ae01fa29ec0271b5a49046c081cb1bf636b401380030b5a0f946f8864f24a6060401d81fd0152514c44789c101a618bc3168ce11a6626f402b889b04fa114c0108e3f1b5637948ac8bbd0a790f961f183e48b5b36b4001802724a608bc0fe92411b0237ec6fe86430b5a19bc4e081cb8396374a2d6c027245e12722d4cce104ea16766c885318b8e11be8b18788800737ec6d6846f1be2193c6b1855b0a6236040e185891bfa034c67082751b22171c2f28837107610a43bd923d00061eea2c4c1c30ab651c441b883b0f021dec90c80010f7514c66fd8dad08de37c43278d630ab614c42b7c27b04de33846c885c70aa339e434e45319bf636b42378df10c9e19bc216826d049a272a216cdfd1be233849f0842d141111be6fd8dad1ac614c4662846f1b0215146fb864d03b6480c2e185c71bfa09bc6c8446f805a36b42ad81c30f761ddc3bf84290e6e4edc2374545a482009a237c0cb28e611ba298cdfb1b5a358c2ad8027081e379c01a82f71bee19340ed87bb18b21dfc39b880f0a5617a42cc868d1bfd0bde6b180351bf636b42ad82231b02070c3dd87770efe1e04214873728e637f417b8d91247a001490e42f784ea4884670422380b207dc24e4027804e326c6d681af00e1079e72582791ad906be20a839c804f326c6d6839d1b5a326c013807181b637c2013cdfb004e326c6d6840f1bce156403881af1bee19340f39465106630020d7cdad1bf601346fe856724b644740e081f11b02013c0d78d91039a09f467085310d3907366d68f6d06f22b720d7c0910bae088c1398da71eda2b72038c40f1bce15640138c9b1b5a08bc6c885c700e237dc3268ea9180101c6013822f1b2236b464d804d1bfa103c6f38c9b005215646d680cf19c209ec6c0804f039a06bc1de83910fb61cfc03841af9b5a009c64d80cf19c209ec6c085790cbe159c2e385b70d6e374c0e6804f0ab206bc3c1878710421ec42f2829105ed01362078de70ab251cc41b883b0f0210a47409375180236046fb81f124b608bc6c8869d22223382013cc9b1b5a009c1ce8dad1ac6076420a841b1be2379c1e187bc804f36b46fd8d630ab6326c01381d90f761dfc39b94731bfa1ddc21487810aa23384026869d0a8a36422a8cd631b5a326c0ec80270f761ddc3c0827b1b02013c0d7454584de06bc6c045398f0206c2292c7450ef60f221c9c6f303f636840d285b9034e39fc1de82c30d6e01146f38dff0726341a288ce271a0d14360c78de68a173604284c1d31ba5140e0e88dd287cb197c1f2437d8aaa37c46708dfd0c8a10b42e58e31108620c41be8573133a166c6c083bd03e6004a274c5550aea25f4416882f0f021de40da80011c49134e76380031c4913468bf87770f0210a4a368ed11b0233840fb889a8937126c67044b183ca374a24ec037249d12562ba859b101e1e22245c2631bf9110e1de85591dd61f6406c844d019620f46f8808519c2110c6c844718ad608ec7a4446f9bfa0da46c8444d805e37d41c8444387c609d46fb87611bf910d606a8c9a886703241f8c26119c10fa61e083908793358c0c7871107910f962bc81fd162d0f3e1348ce08733021404183988793070c6fb92411b010e7606a8cc48737033c67043999e8e33821c6c0d71be10e2e1ef8de6870709846c0437d83be374a1b9c7910ef60dcc3294193824a374c68382cf03250dce0ee8dd286d309d46704363903a326a1a9c9df0a8a27721a3cbad141d0cde3828a5506ba492c6f24327831e358a18bc2631b010bd69c789f10686280216cc28f06e50b5e16c82d717b23022146c28d181d0b6653a8a8d067e29a216bc34106862efa146c34306822f0a0ddc263294905c67468ec682b31764378412795d24b0451a40a597762f043468bc280f3001c54d406d81d6053a032c5db066d012e0258ae500ca01b402580791ba641546e48b25059237fa03cc079009602940328bab065e2ea49728b25024e2da2032c04b164a0294036804b00f22eac19081331c660a5c1a488e312422ea40dd8065213901b60258ae5014a01b484e804b00f24e245d3406d814a012c03c8159164a01b41978ba722f24b945d58dd305da2da4551927725ba2104150875f058e05c4065814680db) (ReplayFast.packedGroup 6 0x331412e8d91039a46240c74231804e000c1188df101a20f3a118cd63004a103420a8de7198a15841ca8d91039a46249024025804e000c0128df7057e08c21e1c5e51d0a3af2118c003004e37ec01282311bed0dce2e387d68427084c15fc2630a15084e1b98d6304ba36442e383c31936098c6c08575047207e473f8de71bfe098c6c0825d1b2241241338ce1011206cc3c1878f0fa6084c75382f90ad20afc68343c384c636041e183c71be10f0e20783c1878a379a1b9c2631b020724118c2631b0215d412e8d910b8e1f5c1e741e78a9e1c4c3be877f0fb21cdc60085e51bce192c0b8c40f1be100966fd8027000619842bc81711b0208c466283c11b420dcc001802704ba3644042802503cd0f06001802702e236041188cc51bf6358c1ca94a91b210e56001825d004d0dce64d83e507c2108a118cdfb12d606ec4b58d6304ba36442bc866104d2338429787770ca6063c64d8de703fe0f845784171804e098c0014027800637f40b8802708e2326c1188df706e636040ea837d198a0f146f3838d881a0e321bec5731936105420d8df11bce5194322855318fa30021b9c00302e2009c2388c9b03da25a42198cc48463000c0b8802708e2326c2b5823b1bfa07ec0d38e7f008a379c68382311b020cde19b87830a0648a219bc7d31d4e37fa118c02702e2000c11d856b03f6443201ac555082a106c6f88de7006a0fa20d8c561006a071c02783c328864862056d2411935009e6b18171046237dc2aa80271b2202b46c081c9036233140fbc1cd231247fa0d8c41508360cdc6f840ad82e20dcc64d8dfd0b9607dc00181b1082a098401b837d01590dce389877d0e8e1f640e68c0106e5009e6b182311bee15540b88dfd0006096c67080271b02072491187830ef2063c8ff83739bce106c66242319ac607dc0b88003046236441b98395294906c6662839903610e560b88563000619946fe82611f1633841de8ed10f221e4c7408747039a331420d8de7006a15841c843739b2237f454981ff03ea326c6c08e7b245233143c1841b0ef21432118c0031ac607dc118825703fe0c36a528a928463000c12d8ce1193608c411ac0c9198908c6001817104b6338420a822b81a237c20fbc1711bfa000c120822b198a36441cc85cb03632a0c0e641919bce0e146fd8dfd1bee37fc91f8d810322014c216419182f618fc2b985c324323d3c3c188210fda1a042f1417980a6156c2e192190f0605e46f381b1081e19046f841798fa615dc0bc8385006a0e543f681910d1237fa0d8c40f04b6126c6f841719bfa37ec00181711bee1d8441b8429036207dc64d82311b0208d46c88ed11d8e33840428cc50472412211ac1f9044a1424549423184ae364476883f083ef06c46fe8761107a1d1c41d8e81106e1e046008de703ee20746c041f7800607b412b8e7f1b2208e46628085004a029a0d8cdfd0ec220dc21487810006358c0d88d911da233841308d81039251b20e6c02d1d7906c63b0883b0ef6358c3898c9b106e1e0400180271b020724a239223198a3384114904882e337ec6fe800302e225ac2b38cc50362326ca2993bf1b22021476387930e8e029c0178de723be47d20d8c00312d6331401281f703f6095c1128d810a062a4a0b8cdfb1bfa000c6b18171193606c4662802d039a07dea538d9083cf403405341cd9ac6000c6fe8dfb02e2326c0d88cc5005a095c12d8ce10106029c3a2877b294a511a0d8c1ff1ac6156c2e181b11b2207346c0857703ce3384a5287d683cf156c02b889b093a0ef41f08df11bce51c401a87d507210736130822319c237c47688e7728e106c60ff82291526095ca5241719ac6156c6fe8003036236440b881c384c233841b98ed08363156c01381719b02071c762402784ae000e6d681711be2070c6fb81b10006009c29c8dad0ca2106c4b48de7038207bc2a983c11b0215d42cd882d105e1e043e981b500020e420e1c4110363358c6d681b11bee076c0b88df10792000a0d8cd631b5a009c00181b102e237c40e68d910a7236b40f38d81038619646f8841b1bce063c3de8777077a14bc67094c704fa0de47b68be283cf19642bc85630b9e060c0fb8eb704f6079a0e6c1711be2000c6d6853918a63154204841d0ba208d418681cc836305c46f88dad1bfa19240018027036210446fb82311b22172c29c841b12d2379c0e081ef0782154c24a8d80846305c46fe81b1082219c40018df11b5a192411889ca882305c46f88003004e36b492982470a7106c60b88df1000636b46b181b11bee076c1e4c0d9198a106c19bc98d1bcd06c66b181711be236b40d8827181a633820d8c1711be236b46fe8003004e15146c081c301b2331420d81b11bce36443de83bd09a106c611a8271039905c600181b10ad6009c0c08415198a10346f3802f082236b40b88dfd0cb60f946fb85530792364404280a7089a1d143a083bd0f0a10a43e782f9088636046448ce1087603942398e0d26020cdc13e8706879305c46fe8003082a33141c58dac82e3000c0d88415198a10346f3802f1b5a05c46c88231039a09c49ce4171810a05c405341b180061054662840d1bce009c6d68525036237f40018415198a10346f3802f1b5a032c0538ce1010a15ba0d8c003082a358c662840d1bce00bc0138dad07921ddc3be87810e8e032c0538ce1000a)) (q (ReplayFast.packedGroup 6 0x14bc64d877703fa0c9a002c5c70006001c0e082930f361e5c3cc87850852208410880050a5606d20bdc0010536004a000cd811bf6004c0e080011bee15d40bd8dad0c9a000c003922c836737ec6d6864d0006001c12e40298006001c97f40018006001c6fd801302f636b400086431bfa00a456e825504a207f413a81b3193500a66fd817b1b5a00043278df10c8637f400980290b6a16c411781fd1936013c89f8ce0809f033c6d6400182f636b40098003000e000402740298006001c009817b1b5a00a4027ccc515ba09540fe8434805305ec6d68d811bf6004c0e080010c7a190c3278dfd1be215e42078de70ab208bc0fe8c9b1512013c01483bd06c508be2078de71b5a000c0038add049a09d46708171819e0bdc64d40019b0200040fe8c9b009e36b4001800703823a4c14940019bf636046d681cb19c2000c00381c11ac62b7412682751bfa00042c4817083970704001800705261e6c3cc8785104214ac90f417b8006001c97f801280cf12dc0334091872e39ba032c091045e4532029c71d28363e82020c3951b51004e0098dfb1b0236b402080531bee073c032817b00762a4c0e58cc504a2032c67082750b5a37f41de8612839737dc0208065096205ee6d681cf1bf6193400180071ac62a4c12a84e905260ef43cd889b0f0a322467040659b5a073c2ba8c9b00ca0e740e78a93009e37ec32688bf0a9e15d40bd822f1b221c0c6ff85c70f122b244158f4e80cb326c6fd8dad0c9a01940384053802636040208dad1bf6014c64d81cb00aa193c3218df107ca37f20e5c053193636b40e58a931ac609541388df1081e0bdc6f3427184e20ef41f087bd1bcd014e02080031b5a37ec02980db1be2001c0e580271bfa0fa41ee8de7005215641de804f06c70e4490d87d080a737ec6d681cb1526358c12686530eee1e049ba8dfd04ea0e6a013c643004d01066d68dfb0c7a010435b80531bee19ac2ba854f039e3ebc2cc8ce1105a1e042148363072609d42588d91276e3312029cdad0006001c2d781cb1526014c64d84110cbe37c41c5825101a60da21c5cdf11b5a09c644d827080a7072c1e240418c7a36b40298df70cd6073c020839309623314549838b04a10e4e6d681cf0006001c549824d04ea3384118ce951911010631e80531bee19cc2ba8dad039e019464d839d0c7a01046d68df7039e37ec2a78575019e3384878822f0b39019664d8dfb0a9e358c3898a930efe0954407859b081e5192029cdad0006001c1c983c51936104432f8df101a633842bc92351bce107411881811526000c032838106f250ec029825080cb197c2bc8007117a102403292611bfd10765498d6304aa1ef41de889a882336b4549863d0006001c3378dfd07c63ab467085ad113600ec12a43c58c7a009c6fe865f00e10e4e0e58dac84bb3a5440e4053811a015c44d81632982031a009c4110726004c6628d811bf60a240298a93044a09746c885c7052e326c001800715722adc42f845d103e37c43aa83c501c21a6c6fb425d852e000c1548225014603246c88ce1061e09a46fe40539b020e4c0098cc51bf6358c5498253288e1ddc3c0825b04ba014c670425d84ba48646fe441187260a645494393802636041c994a51bf633142818c9b0d6e000c0038dd3061a074c1128df71b22514c04282c3247a1e443d782f2872710440098cc51b0237ec2818c9b294a10742b392ed072616fc9df8df11bfa0f846c886410e52379a208d4a51b02140c64d8411083b14246fb44118532494a1e2c03b07ca0f8c239807f0b5a4b4a186d2530d99084e26c8ea2838f136484f419189b6438a0bcc11702d9004e0098dfb04ba37f46c080910452398c8a6803704b6358c64d8ce1038e05e2018cab9000e2702009c0131bf636440188297061a36046fd896b008239fc6fb81a71bce153c1e282130a66326c28481908063360400180a105120aa411c8d63294a001c55c8ab709e611747eb8af30a5e00c43bb87ba854b17542c087190c75004e1528d81047239fc6f3896b1bee37ec8a68213078a19a464d846d0025101e2038ec2881346d479485050a6e47b427385ec854b0fc4152830c87e30a64001800715b90fa62b38e9c879f0f3c1f48dcf038a357a1f4c3cf03a607246ab43cf9afe35240ef8d7487931b848a386fe878f09cc38343c18aea16621cac0d119a50afe09184b883770afc0dd43938ace215a1c6c515175d0c5e82e816c857f036c06a8cc2846315e42b385bc804b009464b80d318d507367e589c48377318c06c8ca08367033c06a8ca8831f2cec03f40279d2a4dd2000c027106e20ec3c0877b031e1eec6bd8001243100d62e1802d8ab6480432940278ab651ca012c0db019e337a001c003004e009432e85cf005a11c411d856b1936182c0d98df7006a075418b4035800600940168471193600d4662838d0006009c012802d047611c464d865d0ad6173c30581b31bee098c1e08d80836715e41c9403588e2326c20d896b12d2379c6fb81ed180236043e885751f7500b601380030376358c0128027000608c464d82bf072a364401a8cc5005a07343a2877b1c4a063c2aa8de71bee07fc1f08eb6806b098c6c08d63081209041348ce1078e37dc2ba8035288206ca1e3c5cf0cba158c2bc81ff09be25b42569289088218ea15fc025004e000c20684151bce) (q (ReplayFast.packedGroup 6 0x69c019817b05f6150c7f1833283274fc48e3949a82f700cc37981a709fa148c22491911dde38349808e3f03e205ec7f08b2703260bd40fa82eb06ce06943e1417b9dde00cc35b817b164e272a019c1a70d6e13f47778e691c1a06cc02a89ed052206d401981f30241069e11584fd034e3bbc14d805500861adc70681b085370c944e4428d89fa38344d141a7834e08ae198915a834f13f4291844923223bbc70693011c7e07c4115832505ea0a344fe8a0f034e286a146c6a3051a46940fa428d93ee42ac504422b83e227341a089cb052252d411541f1935e0a440f8427d943a001c605427794ee001c4d9427194de493212ecc810095056e5e18be717e60a3436e8139016e185445b84a302b508d63a980e284631b7417f422f81fa03ba0bdc00702f60cc44e5422ba34a28320fac29103e9088e22a8ef483eb001c1a389f28327001c0c989da83e704947b341f1936a26a41b589a683db01145be41e9800e27720f3ca71000e269a0f1c4c51f8903ee35b80fa83b71b749d041d99e3600a208ec11b0239070e56e8325177d06d602a8045000e0a440d9836d0f861f143e38f1b0fd200cc0e5868f0df21af42c585910c7e075423281c30369075600389e08397001c4e7403386da1f1c3f487c51e361ff400384f5097e1a345a7802922ae121437c86bd0daa1b4c35280330ab2224c2c89116838711ac8df41b59356526c50241b1836a001c4ee800703621f1478d81bb97a6477c4f241b5800e27e44d8829102720cf494a8fab015e204450541b3800e4e120d8c0072392268a0d7c007270d069e09c8faa834b11549f84193800e119c4e8417b800e286c50c89d71efa27da0b8c45521ed048600389e4815b001c4d14095800e27ba044c007139101c606980d918bd013e06b8ca4808b001c4f54043800e27b2014c4f522a10006001807100520aa40218dfd00e20004056825b1b22326c120823b198a358c73d83828087010c038402980e200a4001c045000609840564045809e000e6c08c9b000201c40018df703aa010c6fe809519c2096c6c8804506fa3312022c1d507320c3a021c2690159000e0388089193636040008563015a096c6c882691bfa000c6f88043198a39ec6b1823b034e39fc0228de7066e341a021c00112d209048788d63008606c46f340038002096c6c88003000e10546628e7b1ac608ec0d282c31ba607449148c8505e102b664d8ce1012b08ac00084150469022614d8071993636b40388c9b1b5a06bc000404d980a001c50c40418c7203940c283c6804f0104013804c80830104654404d99a603346d44041996e034c661402d87c200f42dd8b87024215f2013c0d90196337a012c5b10b5e01fa009c1bb190e32dc06b8da880030004009826f1bf6000400982571b5a37f4321805504ae36b4335826d248200b2009cdfb0002004c01280271b5a193c32686431be237dc6fe83e504f600b61cd8c9a804f00940098d911bf60004245863d0b8e18fc3208df71be215fc130896b1b42338466283bd07ba02246f382110f1a3baa012c0130006001c6fd8001004a36b41268643009a2b72012c001004a37ec0fa8df7002618fc2454025805a009c000848b005a36446fd8d63004a0002016cd911bf6358c0098003000e000456e8253091618fc3208df71be2088c0e18c9a802700040098041005a07b40f7804e805b01040e080131bf636442e38003000e00046b1855b005a36b404a804d809a37f204ac2930f361e5c3bd842909a5013613c8378805b07040f9802d1935010602a80951b5a01040098d910002013412880ad04f6338406980cf1be2326c32f84b0815b0944335866f0446013e1bc8c9b04ee013c670404d9bf6171c73f8de70ab2013413d855119c1013673f8de71bf619ac92d804c812b37ec6c8801300820a7c01382971ba639fc6f380951bee07a464d830d0d722c5204ac96b009b1ca466240418002358c0268dad049a2a4c0ec81db008101366c88d63002600042458dfb00020094013c297152500966e981dd04be098464d837b19c204947688d070f220b3c92340138002004c01281ed03e207bc64d804f19c209ec00180070cd62dea012c0131bf636442e38003000e00046b18add04a609340fa81f31bee079c64d40138006001c0008013004a36b456e8251004e09ec67080cf01a6326c6f883e50961009e00980250006001c56e82511ba6000c0038dad0002009c55c81e503c601060568df6804f37f46d68dfb000219ac3378223009a326a012c3f1012a000a009c003000e36446b18add049a000c0038dfb15ba0004130829919c22ae46e9869d03ba1e446998c9b0ef6064a002c0250082321a000c013000205ec00281711b5a3314065802682e336040b88065040505c66d68dfb0366190c3278dfd1be209d467085b71b5a103c0b88de6836736b40e58027a8763382002c17b1b5a000c0038dfb002607046c885c7000a33148fe92070852358c06a879719360a4c0fe839e800b05ec6c88dad1b0237ec00981c1000a37dc2ba854f0c9a14c2002c17b000a09346c08dad0002000c0038dfb002607040fe8c9b06f2013c0138ce104fa37f2002c17b1b5a000c0038d811bf6004c0e080051bee19340d98231085a326a002c17b1b2236b46c08dfb002600143278df1081e379c0da848919c106d66c881c1009e) (ReplayFast.packedGroup 6 0xa6a014c0530052013425d91df0241013619f900f000e3e4434f804d0d91014e0ab89df00a6055c154405382ae00a431e82cf03ce04dc36b84f10a0e11d425d8e2926a644bc409881512b2255c34286951e5e014c7788f1b029a335482885e51d32028c41b86a9026a0fd2167c11702ae2b740148087059e477c0b942cf8b5e1b5c71486c910261a7c797870f0c1a0a6420f4087a3be04dc278850702e607c423a8e29225e0ac44098815102e1a1434a80f10906014c7788f1b0fc204ac0a6905100d2240c5b9808708b20eac1e541d783ae48fc64541b186fe0cec0d84231a0f608c20adccd510da3f6443a40e789b63efa014c02902b600a40bd832b0052039a12ec7c310c239c479784cb099249d207acbfd23822fca014c02904ba03d44f6425d8052070e1958aea805300a40e1825c853741dc4f5425d800e0a6c4ee41c380aa00a40078095067e06ce2788912805300a40e181b3005300a40abc15704ba0cac8ef82cf1391055e0078156859f41a484e42b1a8b64d02014c00f00522e04154ca552066277a014c00f0052015414689df0dae13c42838137120e240c8ef8b7708ea12ec42f845d225e204c72a90091e5e1f042ef80a30d8e1a7c38786150c221d74404428d940204dc60484f123be045c5ff885f08ba12ec40a88171caa40248978ef10fc21774050814b0d9a03c4241858b025601a48fa83d108460f8c5f4427786562b6a12ec32b139240cc51a423194c240cc4f5415786562bb2014c0290386055a115cf9b17e106ee5e084c30376477c0524157836600a636b802906562ba42618193037500a60148b7c81f7001c4f3400f9db603ec003800f13d503ee0ab8edb01f507c625d8be082af3b6c0ab41c386560c7c56d41bb89e22bf20d9cc8116c1069e0c3818105c9055e0078b7c81df3c2c38540ad8f16219a021c38708ee014a007c6b7001e02b402186b7001e02b40e1400f81de07d400740ef801e010c007800717a2207c7ce80ef13ba0d6c00780070d6e03ec01588471d6206cc7ea8f7306d903be5e888151e36003c00381ba816308244db400f8d6e069c35b80fb16fe1adc07d8add1d622d842619341102a3c6c40987b509e21adc07d8add0dae45440ab85dd001e477c318400f89e21b5c778835b022e04dc781916902e603c4050920b1aee0ac438f816d0162003c0c08185049d02c61348720801f0fb4072811706b60b6c07790d9033a0e8c1278219001d02b605880ad03e102c60f881f509e2001c5e88813102a1ed478d89c9064a277405886d702720cf47a2810705fa27a47b941f5800e056a0f8c0fb15ba0c940d38b6100532f4440a8f1b0dae00a40f3d1df16ed070e07d8b7e836b11d427a87e683670fb407286eb027e0d6474181171b56373486b417b800e05ea0d3c0fb02f700ac5bc40fb86562bac07d817a83271a340c940fb8656069c07d88d511a6524c52040fb834e0cac18f802b01f606cc4588a3726a6064a0d9c8cd119e524c51e40fb865600ac572832b063e2b6c577935301f6140484e41a78656069c57441b19a560dbc45981e51a7906b607881071dee42720d3c32b063e05540d28adb26a63d9c84e41a581e2041c7178f152139064e8ef909c82f70cac4e4415b8056279a0abd3df17a1055619580e780562b9205bc31f190102c64ee8bd313c9014e36b81370f81014607b8b1c809b16c414589b68067121c633402b80563b6c980803305720132015c04d000e46449808b751c7e4c0427e8e0d1dde46442918449009a014401580070a2e014c56e80b10662012a058c0b70266001c92681570ee21fd40d28b9d0c2a2e02029d30109fa3834058804c8057001c6048a7512a225545f28bef177e0b5c09983a9016e1b7487093f10fe21dbc3b8874b0ebe1edc3fa823105fa2e7483a820b0c1a185c26383f302960534108802b01ce1e44395806b02221cd407081ad05120d741404051809a4c0428b800704b9013698089df2322278c028828d009a00cc0298edb1f0a27e2026c28d016e014c02880332322039427e852308923bbc9808e3f009a227c50189f70d5a04e485b90ff0e961b9c3749129219e43144e0405380a200cc8c88053161e282a029c051051a00cc27e852308923bbc02a81930f860a444f58f551471014698089df051a4644777805513c646944f7403382f601440ad803302aa001c8c89301034e0ccc5ba8e3f26023bbc8c8800702661b7c35b80e5055a43fc3588b1d120a46745c18e6d00a5069e0038b2715b905ee0ad8033000e4c049d1415b8066055402884fd0a4611248c893011c7e2e940ad82fb066a001c5ba819310b604cc00382ad098a164487f869f163a2dfc34786ba82b72e940aa80510066001c27e91911dde4c0471f8add064a2dd4003852308920ab4262859116fe13e407d8b610dae3e4c33b886d0d3e42da029c6090dbe3d047a8886500a5055698084fd1c1a02c401940518066145c025817b0066145c71f84fd26023834777919102aa001c9d1800715ba0c940ad80fb034e2fd45dc8050834f001c97d84f902660694262859103562f1433b8f930946419c436415b82b6303a0d2cbe903562f9a0bdc0330a2e012c8c893011dde00cc0038bef09fa145c71f8e0d02aa001c60486a32156070a0aac00703ce29cc53a8a7902aa012c36893a304ed00ce98089df2602))))) (q (q (q (ReplayFast.packedGroup 6 0x204a07ac0070202001c42f845d01ea204c87b86d11672112c5f5410197f22cf49378c06810f0cfc28b8007002e0b6c5e18b2f24de2eec69981f3000101ae08b80291b5614a40aa8103025600ec0e14029800e0cfc5b0801789e601ac0808017106a063c40a4017810e001c19f84f3020220d440a8ef115ba207c3aa88170fd2204c089808900d6005c09b8117275a05cc23a814b01420524078852705324aa479784c3077a141c5c0802916ea1b7422987c10e1e1834217841f15a2429a0a5c46d0bfe084c8d1411382020cfc0b28172820301ac00b833f000e3fbc5be406b867e01ac27982ad0b922054778843880d701ac043c33f05e501ae19f8007120a477c19f80070112005c0b9806b275a052c003833f1db62df2035c33f000e07c40b9801715ba180404382b926ae0cfc00382ad25522e04003833f09e6147456e80170532116440b87e110263cbc23a80890c7a04dc0a885070dba1f043878b75085e3fd44038a9b032a0954050916528b20374079829300d6044c3ce4087802e1b8c04340b588b22f7a00bc055002e130c09b84f3020202d422e851b102a3bc427986f6816b02d400b86b7067e001c5c183271639063e77893931db1040600b84c3067e13cc00393e90a362054778810101e22a92080c0170d6e04047b38b828203005c27980b5067e001c26193e90a3620543fe8ff7163902d602a8007067e2b7408080b48173182438140b5816a022428b80b900fa000205cc0b5077a005c26186b7026e0cfc003818f01e2041c5c18ef7157a217c22e828f0b26214482f8819109e02e478b418f816a005c35b818f1db22e0a0c7c33f02cb001c0a5d35316fd02d605a80f1002e13cc2618007067e4fa422240b5867e005c0038089016a0bd456e40b58d6e001c2df8df715664d645f24017867e001c5be8137067e045c2798007002e1ab40b29053016a03c40c7814b25a23bc440a851f10be114c5f740b582ca02d476c8172816b04dc19f80b50d5a059417c82db05f6045c28a800709760c9c59e8b4108ba1b5c56e8989201217740508ec9152e0a3c17b835b17621c9217bcc4d19f20f4c6d44165816a1ab409b833f09e6001c9f4851f102a3bc48298fad000e0cfc9f48164855f16540d3c06f21f9059608b812b00d23d9c279851f102a3bc409b833f0296205c3f0800703e205cc07b8b41166e44bc36484831fbd02d609b91df055e02d205cc6570b86179a05ac0b5022e04ac03d9085034e378c356835b10b2059405c847f256e0e3205ad1df026e0abc08b86ad05f2145409581c30d9207f40774017867e005c05a82f716020bca17bc4f3000e4fa428f88151de20bcc9c98f7a85e7001c58e832702e502d617c833f0a2e001c16d80011a6604946e990551ac22c7200bc137016a123c00b82af81e2063a0b2c515254e0554771816d09ca20a200bc28d02ca005c04482f9067e045c28a812b03860b8c9ec8335055e0f6c92982bf0e061aac2f9801f05810abe14682f90d921aac160801f0112001c56e819f06550a360c38181055102d604482c3026e0cfc003828d23be374c0b984bb00aa2dfc179912f0f5602d43cf818f01e60aba0c7c4f302963c540b9416585f20cfc08b851509e6001c9f4851f102a3bc455280f115ba070c0ca80ef8256070c171803b00fe0054160847d0d562cea00bc33f000e0dbc1b58117025a0be400b807301dd005e08b812d025200e40448515066648dc0c791e9002e006405f86af02ca3fc42f982f6831f00e428a9237031e015c93d436f867e001c043836ba90603be08b812d025200e4a588905121203ba043c33f022e001c0438b7e851b0cfc003828d181d0da628c84570b2a47c21b3c01f071247e40854363852e2b6a1a5d1d71a490cfe66d833e868f2cb48c58bb6823b0d3c08e433f869e3bf407883ff026201542798ef310bd0ce6130938a866f18fc6da433388fa1aac199818e866b1abc81e42f785fa15ac17b43338d564892198c4791bbd0cb641a81d983b22052195c81b23450c9e07b8f9e864b01540b88b74863f1ae46e9419b8336070a09ac6d720f221f477887b71e3604d20b4c169061f03c415582e2828f06542798147014245c42ee86fd061e3fe20a3c30f028d05a609b91690dae1bf40b48300861f03c40e1430d805637da143c2871e510bfe25486ca85fb02248f542f78112401217ac08925d50266044809885e302241a542e781120de2172c6ab0d8d0b8e04482e285c3022419c42db81120cd20bfc54902fd068e04481a285af022462a42cf89521712154c08905c10a6e0158d30850f1ea43134277895e3cf212ec6af2929003e00782e283cf003ca4b41c381120b9a0bdc02b1b59055e0038f7282ab031407290d6816b217c409850709e61b7409b84750f820e1c40a8ef1054e1ed4180814d029605f404285cd01e608443c887930e561d7405a8170826b1b440448137291a335417f82ab0bba082c8014089826a003c1988088826b003c19693a281df435c07740fb86820972007c0fb000e003c4f640fb801e2dfc00781c281df045ca5887a0816f03ec5bc400f8056003c4f3800f02aa05ea026c6c70d9a169c143400f801e0c94044804c801f003c0f4804d816e0132029c3a901dd0136007827716c100a65b993cf1535003e014800f012a003c0ab8b81005300a4029833f000e) (ReplayFast.packedGroup 6 0x13cc28e88151de20a9c40982f9000e2bb449f893b12822e3410a946b052e0acc1788109173202d4306863701e63b5c18141099ce250249da911307e60d14088810f1f0103ce147836881df13cc84e84bb0052147405188131e5e1fbc73881330112351402a833b129e03bc8be837927ea2b82077c0290146427425d84f30a3a205423a850702661b443f383ef102639c43f78055129e11747978d450676207c3aa88170fc2369c8be8a9315be01ac57040b5842a4b3c14280bd018606f401081bf221e0f9c20a8eba814b085414b8108814700a4040c34922fa044a035c06f2151010e8198bb6805300a458d80430052427481980811db62cb2021c1010053010c5b78043005240cc5759065176d010e01481330112427425d84f30a3a204c7978e7100d6010c14f80a3257a2db425d84f30a3a205405a8b7081470a7c96180a505cd01ae014806b00aa005c84e84bb09e6147440b87e9102a3bc40218adb02660a9c40c884f0fc23c6c28b845d01461a3483580ef028e3f2a077c28f0b263e2447d80ee81472db4021c4bb09e6147440a8ef102660a9c78d88130fde1ed473884750a0e393c15886d7008644048b486950d0a03c4079905101460b8c155830102fa08443c887930e5620943ae8111075e38da077c6bb0cae1a9435085e10bbe445a035c02900d60d8c04492bd005201ac56d8b7100d6427402a81a509e612ec28e88131ce21fbc4a78b650266205428386d1036a0fbc22e828d1032213c79780170a2e351419d890118ae0bd47e5828f026e1b242c586550c1a4ad49dd80ee826f1a7c865813680d7427425d84f30a3a205478d8ef110261ed48198edb00d62bb2014c0bb02260a5c014413789661abc35582fd033e06547bc821921b60ff2014d09d097613cc28e8813002e1ed440a8f1b1de200a2089c017146900a60148a52821333547e3814c8207005c08080f7108a1a4c5304101802e2912043c0c3010d03d60448eaa8177005c53140b59e3613cc3468ee4814b0cec6a28b7081030c9c8b58e4f165501ae14b802880a3005c5294029811213cc0b482b0802f00a47cd805109e601ac229851f10261fbc19f80290a2e005c90a80af014a001c7b18080814b00a4028801702020bec09f84790a2a0fbc28084ec810347ec5b94017805204fc0288017016a0cfc28a8007181a02045fa88350dca081440983ef0fde02947b18be880d7001c19f8b7480a3014405d8fd100d502ee04083ed00520204084833f000e005c08183bb0a2e485405786eb06b22ddc41a881f0eaa205c3f488150ffa204c3f784c301020cfc00388451fee4f6c07a80f116820e3c2298f5d22ae1aec2c592c5152e46ac05d8b368213040c00b833f000e2fec605926f167d040e0148081067e001c4bc4081816a0cfc0038963010102ee49284cd0291014603580290a2e0cfc84c86b125aa0404028921506b204fc13a80bb2059014600b833f000e2e0c0288c050202395c59e4051800e0cfc0148add290e040400b8b8308ba0cfc00383bb00a2411a080c007067e01ac4bc802881cb040c0cd406b867e001c05a8b80802f02d419f8007002e01ac252896323620202035c017022e0cfc28a851701ca01ac35692151ed239ac7b1843c81cb005c19f8517000e01aca5c921501ca040403586ad085601ac0b9801706b204fc003833f0a2e4854057845d10be2b7410a902d10261fbc07286ad1ed21834a5c81170a2a03d421b83a727ee12e207ac00701e90396356810880d70cfc05a800712c601ac0728017802e0cfc05a80071db62f12084c08912fd02d60848f6301690426089870d067e001c04081091299044e0728028821312ec386833f000e02044ae818703021b4457c82a911c902d60148f9b0169039619f8007122d02d619f8007016a039448b802881cb13cc28f881300521c3419f80070102060c4a5852906aa02bc9b883bf287a0b840c58952814b4fb42944087877225d2040c33f000e2e0404082b7067e021c00b800717862f0497d810903762cba040c33f010e001c0528b7f067e001c040811316ed02060408529015e0cfc0038bfb045612ec89e845323822cfc602808908da37c2040cf9b01ca0cfc08b84f3000e07c428e8815102e1ff43f08173026e09f45f38bf31fee3fd45a08abd1b56079c0404137867e001c0f881730da204dc0a4c4f303b2147209bc4f3067e001c0f8851d102614a40578bfb045644f40b88b3f180a36ac2fc8adc814b0cfc00b8007178602945e092fb1f49044e368832c810f021c00b833f000e044c5e28965181e2d0c937872d17fd044e043806b02fe00a4294829d0a5202fc0578f9b06aa18f435b8017067e045c28a84f3000e044c5a08bfd12b6257c5f980f708a6211444186990d12183430c8617104a1e443cd8add041e085414c84fb18964bdc0e085b120e60a4c6c6411382e60cfc003926f163903d659c926f17e5021e03591df01120cfc08b84f3000e00a46d5852902fe3e6c04080af020604ac034807b007600dc0f880b50a3a207c3aa80e105124744a57406b867e001c03580870a523e6c07280f5181e2d0c937829d17fd03d67cd80e50a5202bc00b833f09e6145c00380f50bd646dc0898955167a301c5f78453110637c428f861905c2205410a8f1b1b2a33549f285570741044e29480af1f360cfc003885f064a)) (q (ReplayFast.packedGroup 6 0x367c40c81d31fd9005610a831309ba005412e805e814b0de41a4814713ba02944d1414b9ad2376c0ee8ca2824f279c4f589a300aa2f4440c884f102e1f843f488131ce2130c147845d0b2619544ee860d231604e44e781930d763e2425189e122264eec4f14103852e040c08ec02b0701040e0a581270642040c84a8efd094200e4446888f0239049e0a5829706ee50d41a7812682970a5c0d8411b9dfa12848c7811b0072031429f81548293447c4ee4147942628744fc89b12466287a031c06313e904d609a8a1713aa04de1a182ed1ba904d6278918b223e276a031c9d105da018a093cac700860732089c9eb00862e9a088c4f9026902964f380a5102649dc4f7410f85da2c92086c043009504260218ba88207010c5514101802e012a07bc181030a180412640f58686268a031c9f913f627f43b589d0802b4fdc142827f0b0a494403180151e6d02ee6d78c9f01aa332205ac40d1ee902965e889ec81472b1400b89c2812708548dd8f5b1d36092c20d824c81030af47a1405181de010a026d3712939010e0218b6f008602940148b1b009a20d434788151d223cd2026c0a3014a418402680290086029458d90550e16437474d82ca809b010c5b78043009a00a45b8813309e6015442f8bcf035620545b283150661010e0528043184e0202021c029008601440268bb30cea3a449d940818086014402680a520660d1c61c404380a2013405290610085014602880291ec60204261809280a301340528029204a04cc00b8f63010202d424b84c10eda2054882815310be0cec0579089182e41b4540404d80a2005c5318029002e13cc7b180810986130453f88af115a02d440a885f0a3e29f42248453009a29ea05acef11d223c0a052d1df0051028e5b68bb300523d8c04980819d220ac2014c02901023cac84e84bb09e6147407a8029251202d440a87fd1026028c7fb8b2d24ee2c6a051d09d097613cc0149289016a028c00b8b29014a02ea07ac0b501e902ee1938bda816b427425d80290102028c0449289226e02ec19d80b5242203dc49e8287173103de25d84f30a3a204c7978017046223f41438b64816b005c53284f30a3a204c797926d016902ee0448fc2816b005c1188a36814b14744098a6124ee2db2040d09d097613cc28e88150ffa02947fb8029010202d44778acc816b02ec84e84bb09e6147440a87fd014a3fdc0149289010202d207ad09d0146040a05dc0a50102427425d84f30a3a20543fe8ff70201029684e80a500524a2404080a301760c8c37291a315d102ee8a98b5d20662cca052c0810146427407b8017149a0c9c535408180aa02940408109213a12ec2798029164e141422e851d1032213c40987ef1ce2528457688c9129e2b8407a8a93051e3c5c05d860d27762b7a07ac6e5069203d404488e301ca021c6a341098692028c8be8ae881ef00a40518017164e2902040c081014902ee98c9292814b427425d84f30a3a205477880a51c5e0154014928901762dc405d80f1014a427425d84f30a3a204c3f78e71014600a44a78b6516da2b6c07b93a7153103de22e84bb09e6147440c884f102e1f843f48f1701ee18349dd8b62817702ec02a40f7897611647c48597034d02ee84e84f3014a40cc0998029251203dc084845d01e212ec28e8819109e207c3aa88170fc21fa44098e7101764e9c55540bb81e20a3c78b80bb0c1a2e349dd8b992226088c08693cc821300a494480a3176903de014928915d902ee1578f88814b005c52980a5213a12ec279851d10263cbc04480a30052005c944829706f20cec1188a64814b00a494480a3213a005c52984bb09e614744098f2f002e049c52140a38052427405186e50646029416180f70692238c8478d070932042411080ba821300441b340a58052028c1a480a522fa2b3205dc6c70d9a451c7bc40a58a0a3ff2051d09d0146454c014909d01460b0c36390550d9a1abc3558017064e0b2c45488ab0ace17c2051c0a5014600a494480b5963640cc59640a58202028e05180291a7600a49448aed20662b6a051c029002e34ec51a4029a13a00a48a9909d005249bc05d4029816a2cac0528029225a427427980b5014604cc25d851d10263cbc7388acd02120cec6a28b2c82130c8496540a5816a2cac2798029016a0d2405180a50dd6042456a8321042a45d41898141253e43b485a8639168d042678086eb213a12ec279851d0692205c3f481090c7243b434f86b1021e0c8410a8498821f2b5c86393bd159d04263758349159a0c8410a84990d6242d459040a5814600a405a8b2d213a04cc25d84f30a3a20547788f1b159a0c8405240b580520d2405a917d15d502d605a9137005102d601480b5021e015484e8133097613cc28e88151de20a9c40b87e91026001c22e834d0e1a0be4088906b070a04dc462811302124ef45704137869a45f2089d06b070a117438682f9118a2b7c08490c715c21a7c96f41118c6a02241a693711e021c3417c892b12622ba44978109052e44d45ca86390e71043e05a8029002e0d348be8a3481df0d248be40b580aa00a405180ef09e6427425d851d102a0a340998ef1054e204c003845d016a0be4576893f1276250410a946b052e04241598b9901e74eec31b863301e502d601480a301de0a346d580b481e702243f540b588ba0d2484e81330976) (ReplayFast.packedGroup 6 0x44167418d80221a9a0c5c0111ef105fe008827682fb004486c41758022187a0b8c0110be105be008905c811f004404741698022087a0b3c01127f9059600886fe82a30044862414d8022397a0a5c01110b10526008854a8043004401041478296051c0ef81e11929051e8058d5a822315940884141865200a209ec2ed16f904de161804a81230ef42dd407980f226da005c00b00060b8412282d48017000c1708245001602248bb82ca8017000c170824505b6002c84b83050595002e015800305c2091411f80910112002c36582cb01d6042c01c8c8b04120b6c09b82f90466092409e815701762adc0808140827b376c6ad8d8f19821c44042820c8123000c17082450112051c00182e10bea091430382db0a020474165830901221014385409180221bb429d8f8d027a313a005c01100060b84124811d0ac6002c2bc85cf0a96052431d83f7029a140417280910842117c97c414d8022002c2bc85cf029218ec0018089023a158c2a582e1048a08fc16580eb0cf6042c3638039088e4be4100827b1c950526008800b0af204742b185cf0a96000c16d86b115e902ee4ef82e9136d011e6a98da5058a3672005c1490a76000c16d82e1048a08fc124808902a207040a682cb026e0c14075867b0d8e4be41de93bb1ec60024005810b00fa011c72481650176031c1b0810113bd05966ad87bd1bad053637686b1029a19fa0a8c53b05ca3b4a0a6c3050e49052600182e1048a02240a3ce2705950506003817322a6289a09ec13d09da316c1688c44827b311c1688c5c826f354c6d282d11b890136695804d1a2903ce04489ce802b00543ab81d101e5047608e813580062412093c29500510476003889482374b9c0144113849a00a2088c4d9235d043e00881852295007e008870328f213fc2bd40118022000e0018028803b0854014401984a200a2008c011003e007400c8909000e4a92086c253005103ee07d83410c05042607d90148053042457289c9002e28d44e4800715ba00a408683971ece2b7c07893670b91043638589c9000e2b740148ae502132724003930115b9040e1a181db20f503de368886a81eb33840b18de480c70a24031809281df074c1e040d9830a45ba067ca27000e267a05cd4491b8638743288e14814b02946d88db90c8236ea052c0a50c9619146df40a5866e36ca049ce0b0c92193c70c40638c8e1944708405f80be032c0698cbe80bf337406c8ca680a30ba417589c2809b0b446a1404380aa115c4f0400380060cbc05c4033997600cc06780d5195d00566bc8c8303ba3532001c0030542010c026805f002a03bc084404380060a8402181750239010e0778043002a0142021c0030542018c00a804280c70c8495d405f802a27b2021cba9008627b2028c10d13d901360ba9282802b00540158003054205d41c0402580e6450200ac003002a063400a80891132009407780430006441c0ca804d16d1005601280ef00860054830804a809b013407882f4809b26fc15582a8802b00940268043174e0054012804d008601440d68b6880a3005417a8002809b0d240498015804a0054077810c802b0bec7ed8025002a01340288b25174e1a3c5b48e910b19014684e8b2525322e9a026c321069a4dc417d8003054208548ba86350932050429b8547009a065c0288073023206e4544805f18e901362a3824b26e601cc88d401585f6144c00182a1008600a4190945f002a0d3423c821522ea46ec24c8f65028249fc29b86b1020a047c02691850972017c21e858280bf4dc428984db028249fc02692e90d623e8410e8498804b000c150805f00c6065401285b122b2080c13c82a10b624482012c9e7004a029402f8063020613c407a80f6820702240b792be81eb051c4ee80f51e6103de01289ee814b018c1a48093a3ba000a031c0630006437402fc02500060a8402f834f02de046a035c1c301d60aa202fc02501de279c02f89a2804b000c1a8802500c6279c0ca89eb038603c408380a480c703bc4f38113139e462c4ee4051a6e206640cb813c804b47748444003820605d4012800300a22a8a012c003136d005619093c08007040c00183710642022400a9089021a43d4081800300560c841b88089002a4224086806a802b000c19080890056040c0128015021a05bc4d689b3134226c48c589a4802b000c04482fb1fb6040c001837506420224015816f00290096081800306e20c840448025021a0544044802b028e018c09a8a21026e2762012c103000600ac044832106ea309c0a88015802a010c0b38da5021e2e9a00ac12713d9000e00181750205000e001816f0205000e00a81110206024c077889900960a5c0a480f71fce075c0cf819d052e248467886cd0c460864001922f0049052652e92e505b20152049c297008600a41a491df01250446088834f23c5044600a8051174e00540288297113203bc0258a5d17522da45d592e5022103ce0e28c78814b297c84e4015820605d4081816f1346226403583492596040c0b789a311320054035c9e700bf27bc0a484f113d900564f68899020605bc14b80a513ce0d2410a831321f6238c14b889913de1b4402f801523be0acc44b8055213a117425d8e291026205c40f8e710fde3cbc3f08755129e278c03580f313c1017e13f82810c1a1fe402a816713c6117421d941f1ade))) (q (q (ReplayFast.packedGroup 6 0x5c6703864d1c09027604480110d9a35c404e40f784e208b41a9401181e600443668feb025607f416a4011824e1b3408e86c70d56169400885ab02e1004636386ab0112389c00880f30d9a07f416540118d8e1aac0448e270b4a03cc01590c30d9a16ac00182cb041e05dc0018093023a03dc0088163006505a6012810482170074049409780564854049406d8cda015201fc275046100e60398200802b00540a081c301e602246aa4015838603cc044809302d20b2c075803f00da042c01c800b01e60b2c18381c5060a000c044802b039604044238261002a01146f08d5b1b1e33042af81f6807f024c015800302d203cc165830506120c1c17c81c3001602242408e270a76072c0808847008a356c6ee8d8f007e08141308cc128ea1e449038e810382005441192351bad00fe07982cb01d6002c08e81c5012e00fc0be41cb82ee0132082c105046505a604981c3011203cc17d82cb011203ac182929f0e3d011602289de813b0854107808928a603cc1158169013a31cc06a8cf6813b03cc107822b042a0224a29809d03960b2406a8c708397035437a416981e6083c11582150112514c0b4809d05a60b1c06a8c8e82d303cc107822b042a0224a2981690dea03546d14169842a0224a2980f3059a366406a8c8c814704040b480a313723df44e3417d82de05f204ec09d05a60b1c6cd409d99f60b2467a4097812e02340e2409b813602720e1c2d501e506ce75781b1038d06be0c081850225020611a885280b7016c15f406b80d602040ac413d86aa46ea028c051027a2a6a0b9c17702d305cc55b40d995762afc51380d91559055602b802080ef055403b81c31d3501de253807703f607e41f5846d08d60854000407782d205540c08c53041e002c03b8c91040d01de270847f09aa0f7c03b81a7084905a60aa81ef009251ec0e1944e82ab070c0c081af02d200ec0aa81f1189600ac0018c2909ca138423f84ab00ea008404f81b31926064c0bb41b3805606ca0aac1690076055403e92e082ab06bc0aa81690076060423f801900ea07640104169985251ea0aac47908fe4e7ca3d803b09ca079c27081af030211fc03a8021013e09a40d184e3000612a4132815502d21c941388c508387022462941b388f230ec61f8c41187a021407d41af841e314a035c18f00d603ac7a18158831f070c3d1815881870ee40618440831b072c4e94159800605620b3c6670cc607320acc1cb1639043e08e816682070474081404585d60112052c67d0149034e257818e814b0c440ac405f80be32d466880cd1b3d01c602b810e809f013c65080d300e231a2027c0a5009d05ce00b89ba80e34344038415b82b61be4325864f0ec5056e43988770fd23e7435e865106d904e65bc801713bd00b62b2802c80230534008831c82630d2c69540db8cfa1bc2069c0d3019a3182052c0d10149013e65680db009d04264cf8023137503ee01780031d4e120c3ed8749014e001c0b98bf6801706c40e8800a81f30b54092804c81ef04fc16d409380060b6a045c2cb01e5014e00180b68017002c0794043800e278a011c11d0046010c04584cf01ee0152021c1f500a6001c0218093223d010e01180071db627ba011c0fb03ea014c19e82f9000e0d7c079811d008a0bac26193211e721f2c7ac852105b627940118f63008503de0fa805302720cf44054051800e0142045c05305f208e2029c1e9000e022c11e89ed01ee1bac81a808b03d2001c11e89ed01ee1ab4375802b06be02dc44980f300aa042419d8725281a18344f18451283e204c40a881f0fde1ff47ce9329136e014c4f2886b04521a5c8d484cd0daa1b4c2f093db01f208ea029c02b06be014c05b4109800e0154015835f016e08f40d989ec80a701543568007265a278402184c11186205c3f0940d00a6278a07bc02b06be02dc00380f3023a27bc0d7810901ee4a5c0ad86d1201e02ec4f28131031a08dc02a418d8b621b2425786ab0d5e063211ec14103d1022e04580fb800e0d7c079802b016e27bc07d89ea811707a40a081e9000e0d7c079802b016e27b44f584c317a2205c57a87e90115056e278834102b508ee94783ad086108e61af82da846703fc01040f3800603cc11942379ebe190c44240f3800e03ca119c089163902968688cad019232e2049c4ef13c9018e05280630c9a024a118c273033908b600b80b6845732f465882cd199508a67148697261100a685d86c88023004401441a7834e00a205ac0b5005103a60748028844f0bd401442259d7600a2111c58f0051026604c802884430a6c014421f9f6a00a210ed133005105160a28028843717d40144219848e00a210bc23b0051085611b8028841f090c014420d847200a2102c23d005107ce1208028815702ac01441f1845a00a20f3c22500510786114802883bf086401441dd843a00a20edc2270051076610b8028815302a40144195832a00a20ebc2a30051074e14c802883a3180401441cd84aa00a20e2c24f005106f630380288333066401441a1834200a20cfc19f005106ee12580288373086c01441b590d20c3ca4741b18c1200a20d6c1171b9a04a401280fd02aa3e1c010410383161b2206cc1390205004600880d8834f00449b940c1802203020d2c0110791067600883168337004467840b3802202ca0cbc0110c35064e0088ee2831f) (ReplayFast.packedGroup 6 0x2fb2108c00314a9083e001835c8417000c5bc420783fa027207fc0ff0a0204140d38e8882eb1c6c0ba407788f201dc745407d80fa055a102cf4b02ad08061fb90eb02ad07b63ac807883ab000c0f641cfa6da0d9206fc00301bd007e08e801e82af07540018b72828f049c0dd413980062dfa05dc003017500ee09c8157039e051a01bc037007606ea0b6c26b02d907e600189de83ef01bc049404d8006013206ac08d01aa04220bdc10902f603540494079800601e20fac11501fa04aa0d7c089008218fc077400b801606ba09ec00b027901ae005806a8367002c0d941f180160f3a0b3c00b02cd0016005800483d3002c10f401f8016007a08dc00b023503d600580f4816b002c05a41e580160c7a009c00b0025009e0058026834b002c0d240e9801603a20edc00b0439076600585688033002c00c41cd801637a20e5c00b2949071600594a28377002c0e641a380164dc20cbc00b237505f600581ba82ef002c6f741738016379a0b8c00b1ac50436005810c8227002c089416b8016341a0abc00b193105560058d16828f002c63f41418016348209cc00b190d04c6005831a8243002c189410b80163472084c00b198904060058dfe80db002c6e9406380c601b207dc00b1b5a4e7466240f9801604fc1aa831881e7002c0dd84150225037e06f89dc81df002c6fe40cf8016364205bc00b1a4d02c65c184f711e9006e0d8801a81473d9c8fa409782ae04e2049c00b193502360058dac8113002c6fd404d82ee0052023c00b1be101060058df68057002c697402382322cec095401b80161c0a00ac00b1a650006000800b8006002a006c1d300a9002e026802b02ee02240238101001a01040798045011a013401581770112008c0238101001a03cc022800b0082006c00a8d5b1982363c6ee8147240d023600d82150119011e026802b02ee011c0208215001a006c079822d008a02366d28cc101aa3252023c041008e01340158177011a0b6c04b826925a90236026802b02ee08b401580b7009a00ac0bb800d0082011c144811d032e03cc02289df24ae0482026c0410036008c6598d1f18ee013417c80c901aa3334691808d1a2a002c69f94750f221dec19c9446811b0104659801b011a31da026c093008232cc00d8c77009a0324666404d8de6006c63b804119660134046c21501aa348a026c00b1a7e006c63b80231a3e010465980471a2a01346a0896f10761deca23827b2715013673d82611a31010600d8023041e01340208093040a002c3798d1f18ee34549988d3f1cfa194a020c2f9041e013400d8023040a002c68f8d15266234fc8e28040809b000c0158177040a003400d8015191608b40584041803631dc00586531a7d006e020812500360134079408581d604c2020c0f305aa006e10780411996021400d40318a9e07940184085824a32ca028c037011a0552023c023008d010602080f901e5011e00581c4808303bc042808901463a6c05081a328a600ac0848125019e003402880410216011c248864d1b8a03ec67e410b81e6387c1698d0a80a303bc06785c70212021401d8089014606a42a68e9b0142068c00180510081033e05081a30212049400580f31c46033c686410981de068c04494530076002c0518e9b035215340848d231a7e34f469c85c70c9a00bc1e14109814602840d18003011205f402040ef8046365c0d180a101e6347c0928cf3019f0b4c02040a38142068c01180f30082028c68f812519e60b4c6cb40a3834607bc0e0800b0112514c05180cf1b7a35cc6e085750b8e153c23740cf8c7a07bc0d180a31ae60224a298dbd0aea0704015800b1b82070c1b9864b19ae03bc6db40a383460224a29800b014618f40e180cf0c9a1944709800b0056032c67480ef88764752067c63d00160214079802b1c364edc32784291c1e032c69e8ce7024a10ec68584731ca60f7c0b840a38146002c04281a3014201040e0808928a603cc0678e1b0aea48ac108852d0aea48b400382eb0e8603ba06cc67300a9033e05181c1276e1e443ca87850e6e14ac3ad40a3801602140f7808928a636146c3864d0a9e171c8b04051811201440928047005e3a1c2f2404781e638241698d088083008c0448da51b1e002c0e28ddd28a6376c32680411d361ca46eb40419bba153c32681c103de35e4018c5750a61006e079801b1961008e0fb8023001a07c40ed80150eb209bc0ec40238046003408581410006082c01880d9000e0422018c003021600ac0068023028203cc04480a28047042c01186df1cca07c406781db03ea042c0a081cb0046045c0b58203000600ac044875902e6010429b82bb01e600c4148804682d709d4139816a8047033c0f481f503e2076c0fb8759004507de06781f503e2076c10140cf84de072a020c0410395008e006800301e6033c084802302662aec8ce8ab483eb00340f8801483d3042c0058700839700340f8800b03b600540e541d98016076c0e5c66b00aa070e0e18e1d1c36190c6de416d822e05b41368202838738846e0863f0c9a370a0c7c5171db6012a0bec17d001a0146003805082fb001c6e9805102b2374c6ff86c705920b4c35585111b9101460288b1c813b070c0c7408b83f61b32008c00302ed0036008800d01150046044801105ca389a008c1c3001b027404480110d9a514400682e50579)) (q (ReplayFast.packedGroup 6 0x74c013866f007a00640478407025a00440b0920f03b100f60328132804f01240e8856d05ae01dc0c0840f0466006413c809b02ca057a011c02303a6102c20c84170a02006400991f500c609d401340238ada0124280827909fa102c0118055008e117422a8215017a05da011c0550ada0124280827909fa102c0ca8181007a008c00880fd018208a2011c56d0092140413c84fd082e102c26d8181007a004408b812b016247d401f8023045d00fe01f93bf00c5008e28084fd007a004408b812b23ea015420b84190816006401182690399008e27e803d0022136c02481810046067201ed4b100e1008e20c8417003201542b680490a0209e427e840b09b20b5c03b818104ce097ca0d8023056a03b40fa94b10292097400886af012e03a2011c023004100b60698dab005a08340f3803d09ae136c27e819703d20994008809f00e1008e0588067004500f601681e71b5615b402480d305ae01dc0c09013004201c408c803d1dde004409f813105ba3f340958279016100f66d582d701a601dc8098181009215b401e80b11f9a09e201ec1951b560b5c0698077202601c401681e90022060402480210232079c10b820d0ada059413c8221050a091c06883f9007900b60c080491b5601dc16b80d30286008408c819500e215b403c805f00aa0a3c027802d03ba01841168285031607549d7902680c301e402a828f0302049405880a32045013e6d5807105ae01dc2078419080e04fc2918010805b017c0ca8079030201246d5807705ae034c0a18021023215b400c821b081a00b4027822d00ba018401e402d80aa0a3c16b80b1005a116c2ca8db08287050c05481b91d4a006202fcdab03a2017c03880a903720062038c56d009206040108119025a02c48e9827880bf3bbc0ca804903a236ac2b680d305ae01dc0c08011027e101c00c81dd0372008402f840b0801017e6d582d70302058c59d80710316025c02f4163847a058c027423d822e04fc16f812a845b015403c821f851e11a20b2c1191c99034e2b68181029a07e410f80d303a2093c146820d0ce5034e0fc84d9047e15b40698055043e15b40c0814d03f2091437684e702ca10fc114c047044b117422a821481a701540ca80d300f207542c98040843f07e411980d104e20002069c4eb09b2060406986ca84070bbc0c341f98ada01240f1d1df04f102e605c8054800f001c11e41b5800e529a05dc007017506ae003822c814f001c05341a3800e27920c7c007140906360038a10830f001c0fc4185800e285a0b3c187030a068c0ec80de82a7075c0cc81ba826b159c0b3413384ea013a074cddd0f663762022c0450036015406680e927f504062ca845b1c1d03a611c824c819b001c09c818d00d704dc0ea404583a6033429d85a1008a23a40354045808a108a066c62900c5012e2278296808b3a6c0dd401f8022045c0954017808a001e00b8517003e012c066801f000e3b6c0748100819b005c06681d5003e063a066c01f0d6e033417d80171dde015427e823f0b2201042ae8ef923dd033600f8159019a005a080c229020102c603d829e803f007c11b8016812b12d40918156807b055c0c593ae803f007c083801f1d96005a00fc203002e007c0ea803d00f2165c04a8277061902567778016807b005c777801b003e04e401e80f1044d00f60ea8b830d1a01542c8845b09f204cc5a780b10ff6200440284a3093e39c43f1876902a63cb40f1401f802e00f400f8138807b00f486e8edb000e04d410f813300aa06ac0da804301be021c6d581a7044900f604a807900de04cc00b8eef09fa015422d81ab00861184733803c812b3b6c04a403d994201fc055803c85430d5c06f403d87ee40740de8421007a09e2101c2a10405030606081768543222c00b429f80ea008200ec01d01bd096e12d810c853b03140bb429b81ae1b2214cc6630afe024209ac00702690a1608c8284826f1a3c0804017802e001c10540cd8a2e04da064c0cd01910a5e22c8214852b09140ab429382ee05f488a402d805a028a129c25300a904868ec812101bd09461288054851b0744109423f81a2148a0bbc3f7047d056e0ad817680b3016403f425d967612e403f825c850f074402a4285848e12e2140c1d700a909fe145808c847f05f4220403f830a00fa00bc017047d09f60d88e5c80ff0ef403f427b877a11ca13cc3bd074909de1de85be82af0fac0ab427388be055a138c3df02ad09be1cb815684d70f640ab425d87ae055a12ac3d502ad094e2d9815684a316bc0ab424f8b3e055a126c5a302ad092e1f0815684930f8c0ab407580ea055a03dc07b02ad091e1da8156848b0ecc0ab4243823a052204ac095043d09061db9402847f145c026415f83ea008206bc5b502ad03462358156819b034463280cd18d9034606880d7195503266718cc701923272019c26d006505760ae815f02c2052a108c4ab097907960f281d4827327b4003813883bf077c108404380860872108c21b0225080e4d18007042107b610181ec847b130c25f8a108477015411cc45b008d085610a8007140d08de71f8156846b1934046423388da055a118c217084505f61d8815681ef09d4134817c8007000c07b40978006025a022c00300890636001818c845b000c1a9422b8006324a114c0030775087e0018b80843b000c5ba42158006) (q (ReplayFast.packedGroup 6 0xa2033c22300a9018e0f480de800318f4000405ba6ae015202bc10f01bd014631e8e60809f065c06f4041829a037a01dc46300a900de3308054806b196402a40338b620152017c13f01bd009e18580de803f009c0464019801e000403c863d0b62197c0ea801902b2061c175806c8033000c03c8415032a024c0b88089006a03ba007c00f003207dc1194019801e000477780d1043e0152007c00f003604e2007c02f001e077c00181c1082a002c05580590eb2006400f85a7033500662c580690382112413b84631dde09fc030400f8382006400180ab08920194017805905060f9400784631dde1b3401b81d4805f08cc00fc055051e023200cc003082a002c055841301520144904847b00ae045403f849d046609cc1358055018e12e409d8063054a070a001c003037a007c0178233026a054c03c806f03a606ec00c81a104da013c01d402f800606f40178199028d00be02a801f000606f429a853300f200bc2b380410b2a164c13981d50d8a1ab431d81ae805f096c0dd401f800606f400f81bb002a00bc068812700f201bc0498125013900be00a8003037a007c08681bb002e039c008825902f1007e001819f0065003e02a828f2045000e00a8003001e004400b81d103a600640738233005e05e405f82750cd603540498071003d00be0e980110676022a001c00f000608ac00b80fb02e60424093825f04b200bc03c81cb019e085c0da80888067056407d8127017601b2001c00f00060564019827b0002049403e807b02d606a40e2403382b2005c00880c502f203ec00080e7042e049416a400382ce003c008805b00aa000c13d83f7018a09040198079012216540204033818a181408b808701ca064a001c00300f2049c03e809900660512001c0550382000c03c858b0b261b340ea400380aa0a3c00b81b3027200442248053283e206442790af0bba071c07381e902f2000c05780f480b702cc1ad8166806f01bc2cb902900c1007e01b807e801f003c00f812702f5007e0688025001f3bbc02a846101a213f42878017089201a400785dd0362086c09c805b00f216541478e69024a048c32b848d023a214c42687e50ea6007c07080e3010600bc05387450f0a01ac0ea818b0d96019c14c8091189215c40db406ba0e23fd40c7405b801e06c410d846109fa143c093811b00ee01ac0c58e690b4a016a045c08d0212032c07a407783aa04e47348125044e04dc0ac400f9dde0154007807901a2165427e8017084e13842878e690246019c020400f9dde0154007807183fa07fc0dd400f824e003c044406b88fa054417f40678afa0242031c4a9095e4b22030c21d0416073c8e1405d83a20172002c0050461017e04680410ca2011a02ec423000a06ea027c05700fd01266b38d830392383a021c455008501160e8866e807f018c0e880b8807b145408b85290972037c2c381d8805b098412f8210804b07dc03c4017800a103420780b5021a005c03c82570395005e00281270169003e11a8040800f004428a815d09d900160038e9b002e0014207856d001e075c2d881db0205003e0038017001e1b34a298000802f001c00d80cc800b001c00d8159007a001c74d800500fa035c14d84b302ad00160038e9b007e003c2b68049030209e42808f6701fe01cc0128017000a1504016820d21f208ea002c0071d3615b403b81810316040c02e81fb000900fe00381590ada006c0c0821b033600f60358138802f1454008400f800e3a6c03b850f002e00f403e820501a2035c0ab80950966003a01ec4fd007a148a016c045005a109201ec56d009209e400380171d36103c27e8f671cd20494045817a802f3bbc02a850f000e006c09c81590ada012403b81d50d1e005c13c85911ece4a0408f8e1f0afa47ba00bc007003604e40ac81d50d1e3bbc02a80d1002e056c0c3402d87f2090a013c291030d008e03c9029030d004e09e80de801f1b2412a84b8800f003c00381250029001e0c080490046003c0fc8075049609c413780130ada065416b8077005a086410681a700c6045412e80070252009c0bf400780920b5c03b811504ba1a7c03c806903120754003867300aa0a3c2c98203007900b600781f9049609c4011856d0092065416b8077030200b40e8842503220fe41fd80b1045e045415a825d02921604334402d83020124011800f03f201d4138826f002601a42b6819505ae01dc0c4802d022e097401f81290316057410d83f9042613b201fc69f00f2015414781d5000e164c04b803d83d602b4360402d8026013200fc3cd09260f42009c56d0092078c011823e801f008c024802d032a007c009800f03f2034414a8157048e065403c81bf030207d43b981a70042085c744400f809215b40f18049007a3bbc16b80770302034401f93af088e046404781150582008400783fb04f900fe6e382d71db604ac0d5820f03ea046404780c9145a008201ec0490ada041c13c823e8027007c0118013081e148a009c01f0ada01240f180d10426085c009401f803e0002013c15d0021007e02481d10ada0604013801f04f208cc109820d007e19cc0d2803c803f041c00f812e807f01242b6866f03c608ca01ec4eb00920744011856d005a0b5c03b81810ba605d406d86f1045e3f3433c827904660a140d38212804f01240e88023005a037c16b80770302) (ReplayFast.packedGroup 5 0xb009a00240038001000a0004001800900be0152003c0030002001c033873d007e049c03c8101046e08a2003c0090006000407b800f001a049c13180790202012400382370449003e00480fa80170004a6340098012000c000800b050e0362005c01f001307cc0048ba5001608341318127039601e2005c00100060732004c00d03e6083405580030002049c03c8009044a1dd413180488013049c00083f70186001c22d807f199d001e00082928007000c000823900060004a63804d053a08a2001c00d0b16001c001803304a201e4046806f003604e45d2828b00b6012c030400383aa008c0038ba504a6000c02d804a80072e9402981d504a6006c09c80032316470c0ac88151e36477c5e981a2800f2e94026400380062e940268003000e00340008044800f000c00080370af200d4005806302220102001c0010006116c00e80090af2003c0038515005e01ac14e801309c60142003c04d000e0004001845b02fa0fdc8c0801d009e08fa007c45b054218e4027823f04490026001845b00020804003c0430007011c000c00700f2003c00180070156083400080d100f207dc02c81ca800300340008007000602ac004807f00d20a2403c80a10892165403894230c1a020432a40098002000c10681e1000e02ac054807504d600540c1825f001200840088115024203ac094401580f209240f84001800e0094000806c8013097c130802d0079001e0038ba5024e007a003c0150012001c09280008013001c001801b0272104c05080ab0152005c22480150022123408b811d0256439c034807d00420574038847f208a3f04004829101c61d343a88f1b1032507c0c6822709ea056417d86971dca0612004c20b23c20374057814b004e4e6c1138158800f000c20a80a90502002c00c8029000e04bc0b4814f022a04b2003c00301561054140800b015200440b7802900320564036801b0272100c2098c7b019a00cc09580f10056002400386cf1e26068a015c0030156105400580a902de04ac96d81048053000c00c84150502002c00d8403082602ac0548073004211fc0158011024a001c82282fb040e0294089819903ca00a402b402b800602a420a80ab00320a0400580730042056401c81fd00ca07bc14081410112042c0aa802b006202da01cc08519d90066140819501e6000c20a800b015600e4008801900e604940ae820702da07b200cc281032a00641044039850206540798003082a002c01d80a9035a00e48e58003015202ac20a8281001601cca588020807309b401c80c680ab017402a4045808a0152038c63d04f501b6119805480d703e406f402985f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33560 : (runProg 6 (evenMask 217) (s33560,get4 s33560 0) p33560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h91 h92 h102 h108 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u92 92),(R Z5156 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1970 102),Z5779,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2776 102),(R (R Z7807 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u87 Z1196 87),Z5284,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2155,Z6801,Z2155,Z2155⟩,Z2947⟩,⟨⟨Z495,(R (R Z4472 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1491 u30 30),(R Z5480 u22 22),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4693,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5671 u27 27) u91 91),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1083 87),(R Z5192 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1991 102),Z5855,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2816,(R (R Z7850 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z247,(R Z4180 u78 78),Z247,Z247⟩,⟨Z1238,(R (R Z5357 u27 27) u91 91),Z1238,Z1238⟩,⟨(R u43 Z2223 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u76 Z593 76),(R (R Z4496 u27 27) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1547,(R (R Z5591 u27 27) u91 91),Z1547,Z1547⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7334 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨Z928,(R Z5060 u78 78),Z928,Z928⟩,⟨(R u102 Z1775 102),(R (R Z5696 u27 27) u91 91),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2661,(R Z7647 u92 92),Z2661,Z2661⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1137,(R Z5219 u22 22),Z1137,Z1137⟩,⟨Z2044,(R (R Z6286 u16 16) u122 122),Z2044,Z2044⟩,Z2843⟩,⟨⟨Z344,Z4304,Z344,Z344⟩,⟨(R Z1306 u91 91),Z5389,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2247 43),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4512 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,Z5615,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩,⟨⟨Z989,(R Z5084 u78 78),Z989,Z989⟩,⟨Z1849,Z5714,Z1849,Z1849⟩,⟨Z2680,(R (R Z7684 u64 64) u128 128),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),(R (R Z5255 u27 27) u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z2077 102),Z6719,(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2873⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4424 u27 27) u91 91),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R (R Z5447 u22 22) u27 27) u91 91),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2322 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨Z1630,(R (R Z5653 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R (R Z7459 u30 30) u122 122),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨Z1005,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1005,Z1005⟩,⟨Z1879,Z5755,Z1879,Z1879⟩,⟨Z2745,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),Z2745,Z2745⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u92 92),(R Z5174 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1979 102),Z5785,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2780 102),(R (R (R Z7832 u64 64) u122 122) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3962,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z5307,Z1201,Z1201⟩,⟨Z2178,Z6824,Z2178,Z2178⟩,Z2956⟩,⟨⟨Z505,(R (R Z4476 u27 27) u91 91),Z505,Z505⟩,⟨Z1498,(R Z5495 u22 22),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7277 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3209 u122 122)⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5677 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z7567,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,Z5199,Z1124,Z1124⟩,⟨(R u102 Z1995 102),Z5860,(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u102 Z283 102),Z4210,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1253 u72 72),(R (R Z5361 u27 27) u91 91),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2233 107),(R Z6892 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R (R Z4500 u27 27) u91 91),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1554,(R (R Z5595 u27 27) u91 91),Z1554,Z1554⟩,⟨(R (R Z2486 u108 108) u128 128),(R (R Z7354 u16 16) u92 92),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3318⟩,⟨⟨Z933,(R Z5066 u78 78),Z933,Z933⟩,⟨(R u43 Z1789 43),(R (R Z5700 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2667,(R Z7654 u30 30),Z2667,Z2667⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,Z5241,Z1141,Z1141⟩,⟨Z2049,(R (R Z6398 u64 64) u128 128),Z2049,Z2049⟩,Z2850⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1311,Z5413,Z1311,Z1311⟩,⟨(R u45 Z2300 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z693 u16 16),Z4552,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1600 87),Z5635,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2520 113),(R Z7402 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3380⟩,⟨⟨Z993,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z993,Z993⟩,⟨Z1858,Z5737,Z1858,Z1858⟩,⟨(R u49 Z2693 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u87 Z1184 87),Z5264,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2083,Z6736,Z2083,Z2083⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4450,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z774,Z4608,Z774,Z774⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5658 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩,⟨⟨Z1009,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1009,Z1009⟩,⟨(R Z1887 u108 108),Z5760,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R (R Z2760 u22 22) u38 38),(R Z7782 u30 30),(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5178 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u102 Z1983 102),Z5801,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2792,Z7837,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z226 65),(R Z4138 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1221 8),Z5312,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z6843 u92 92),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,Z2960⟩,⟨⟨(R u43 Z530 43),(R (R Z4488 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,(R Z5500 u22 22),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7298 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z907,Z4716,Z907,Z907⟩,⟨(R Z1754 u38 38),(R (R Z5688 u27 27) u91 91),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2645,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2645,Z2645⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,Z5207,Z1128,Z1128⟩,⟨Z2017,Z5864,Z2017,Z2017⟩,(R u87 Z2828 87)⟩,⟨⟨(R u8 Z302 8),Z4232,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1286,Z5372,Z1286,Z1286⟩,⟨(R u107 Z2237 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z618,(R (R Z4504 u27 27) u91 91),Z618,Z618⟩,⟨Z1563,Z5603,Z1563,Z1563⟩,⟨(R u49 Z2505 49),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5070 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u107 Z1815 107),(R (R Z5704 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2672,Z7673,Z2672,Z2672⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z5246,Z1145,Z1145⟩,⟨Z2057,(R Z6570 u30 30),Z2057,Z2057⟩,Z2859⟩,⟨⟨(R u8 Z360 8),(R Z4357 u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1322,(R Z5436 u22 22),Z1322,Z1322⟩,⟨(R u45 Z2311 45),(R Z7108 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z724,Z4573,Z724,Z724⟩,⟨(R u87 Z1607 87),Z5643,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2524 49),Z7429,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z997,(R Z5116 u78 78),Z997,Z997⟩,⟨Z1863,Z5745,Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R (R (R Z7739 u30 30) u92 92) u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1188 87),Z5268,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,Z6753,Z2092,Z2092⟩,(R Z2891 u128 128)⟩,⟨⟨Z459,Z4457,Z459,Z459⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z5458 u22 22),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u45 Z2332 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3153⟩,⟨⟨(R u76 Z810 76),Z4673,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1654,(R (R Z5662 u27 27) u91 91),Z1654,Z1654⟩,⟨Z2575,Z7507,Z2575,Z2575⟩,Z3464⟩,⟨⟨Z1019,(R Z5138 u78 78),Z1019,Z1019⟩,⟨(R u45 Z1904 45),Z5771,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u102 Z2768 102),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1072 87),(R Z5187 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1987 102),Z5816,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2804,Z7843,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z233 65),(R Z4166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1231 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2217 43),(R Z6851 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2966⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4492 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1516,(R Z5507 u22 22),Z1516,Z1516⟩,⟨(R Z2456 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3248⟩,⟨⟨Z922,Z4726,Z922,Z922⟩,⟨(R u102 Z1769 102),(R (R Z5692 u27 27) u91 91),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2650,(R Z7633 u92 92),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,(R Z5212 u22 22),Z1133,Z1133⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z340 87),(R (R Z4266 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1301 u91 91),Z5378,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R (R u107 Z2241 107) u108 108),Z6976,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z3067⟩,⟨⟨(R u45 Z634 45),(R (R Z4508 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1571 u78 78),Z5610,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2509 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3337⟩,⟨⟨(R u87 Z968 87),(R Z5077 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1828 107),Z5710,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2676,Z7678,Z2676,Z2676⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1176 87),(R (R Z5251 u27 27) u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2067 8),(R (R Z6670 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2867⟩,⟨⟨(R u8 Z369 8),(R Z4368 u22 22),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1330 u30 30),(R Z5442 u22 22),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2316 109),(R Z7119 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z749 u16 16),Z4579,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,Z5649,Z1614,Z1614⟩,⟨(R u49 Z2528 49),(R Z7448 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3415⟩,⟨⟨Z1001,(R Z5125 u78 78),Z1001,Z1001⟩,⟨Z1870,Z5749,Z1870,Z1870⟩,⟨(R u113 Z2725 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1192 87),Z5276,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨Z479,Z4468,Z479,Z479⟩,⟨Z1466,(R Z5463 u22 22),Z1466,Z1466⟩,⟨(R u45 Z2339 45),(R Z7229 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5667 u27 27) u91 91),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩,⟨⟨Z1027,(R Z5145 u78 78),Z1027,Z1027⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5775,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u102 Z2772 102),(R Z7791 u30 30),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1037 u92 92),(R Z5161 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z1973 102),Z5782,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2777 102),(R (R Z7814 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1197 87),Z5300,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2175,(R (R Z6805 u64 64) u128 128),Z2175,Z2175⟩,Z2949⟩,⟨⟨(R u76 Z499 76),(R (R Z4473 u27 27) u91 91),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1492,(R Z5488 u22 22),Z1492,Z1492⟩,⟨(R u109 Z2361 109),(R Z7259 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4695,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1678,(R (R Z5674 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2613 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨Z1093,(R (R Z5196 u27 27) u91 91),Z1093,Z1093⟩,⟨(R u102 Z1992 102),Z5856,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u87 Z2817 87),(R (R (R Z7851 u64 64) u122 122) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4184 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1240,(R (R Z5358 u27 27) u91 91),Z1240,Z1240⟩,⟨(R u43 Z2224 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u76 Z596 76),(R (R Z4497 u27 27) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1549,(R (R Z5592 u27 27) u91 91),Z1549,Z1549⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨Z930,(R (R (R Z5061 u27 27) u78 78) u91 91),Z930,Z930⟩,⟨Z1777,(R (R Z5697 u27 27) u91 91),Z1777,Z1777⟩,⟨Z2662,(R (R Z7650 u92 92) u122 122),Z2662,Z2662⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,(R Z5221 u22 22),Z1138,Z1138⟩,⟨Z2046,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2046,Z2046⟩,Z2844⟩,⟨⟨(R u87 Z345 87),(R Z4320 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1307,Z5408,Z1307,Z1307⟩,⟨(R u43 Z2248 43),(R Z7003 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z664 109),Z4534,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,Z5616,Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩,⟨⟨Z990,(R Z5085 u78 78),Z990,Z990⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1181 87),(R (R Z5256 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 Z2078 102),(R Z6722 u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2878⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4426,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R (R Z5448 u22 22) u27 27) u91 91),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2323 109),Z7146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z758,Z4586,Z758,Z758⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5654 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z1006,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1006,Z1006⟩,⟨Z1882,Z5756,Z1882,Z1882⟩,⟨(R Z2755 u38 38),(R Z7770 u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z5175 u78 78),Z1042,Z1042⟩,⟨(R u102 Z1980 102),Z5786,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2782,Z7833,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1218 8),Z5308,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2202 u108 108) u122 122),(R (R Z6828 u64 64) u128 128),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,Z2957⟩,⟨⟨(R Z510 u78 78),(R (R Z4478 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1505,(R Z5496 u22 22),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7286 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z904 u22 22),Z4706,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5678 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R Z7569 u30 30),Z2628,Z2628⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z5204,Z1125,Z1125⟩,⟨Z1996,Z5861,Z1996,Z1996⟩,Z2821⟩,⟨⟨(R u102 Z292 102),Z4212,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,(R (R Z5362 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u107 Z2234 107),Z6893,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4501 u27 27) u91 91),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1556,(R (R Z5596 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3321⟩,⟨⟨Z934,(R Z5067 u78 78),Z934,Z934⟩,⟨(R u43 Z1792 43),(R (R Z5701 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2669,(R (R Z7658 u30 30) u122 122),Z2669,Z2669⟩,Z3581⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨Z1142,Z5243,Z1142,Z1142⟩,⟨Z2054,(R (R Z6446 u64 64) u128 128),Z2054,Z2054⟩,Z2852⟩,⟨⟨(R u8 Z356 8),(R Z4346 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1316,Z5417,Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R (R (R Z7036 u64 64) u122 122) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4562,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1601,Z5637,Z1601,Z1601⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3392⟩,⟨⟨Z994,(R (R Z5098 u22 22) u78 78),Z994,Z994⟩,⟨Z1859,Z5738,Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R (R (R Z7732 u64 64) u122 122) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3868,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1185 87),Z5265,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2086 102),(R Z6739 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4451,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1426,Z1426⟩,⟨(R u109 Z2327 109),(R (R (R Z7172 u64 64) u122 122) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z775,Z4612,Z775,Z775⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5659 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R (R Z7488 u64 64) u122 122) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩,⟨⟨Z1015,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1015,Z1015⟩,⟨(R Z1888 u108 108),Z5768,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2762,(R Z7783 u30 30),Z2762,Z2762⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1068 u23 23),(R Z5184 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u102 Z1984 102),Z5802,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2793,(R (R Z7839 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2212 43),(R (R Z6846 u92 92) u122 122),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2962⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R Z4489 u27 27) u91 91),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨Z1513,(R Z5502 u22 22),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z908 u22 22),Z4718,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1755,(R (R Z5689 u27 27) u91 91),Z1755,Z1755⟩,⟨Z2646,(R (R Z7611 u64 64) u128 128),Z2646,Z2646⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1130,(R Z5209 u22 22),Z1130,Z1130⟩,⟨Z2018,Z5865,Z2018,Z2018⟩,(R u87 Z2829 87)⟩,⟨⟨(R u8 Z305 8),Z4240,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1287,Z5373,Z1287,Z1287⟩,⟨(R u107 Z2238 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u45 Z622 45),(R (R Z4505 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1566 u78 78),Z5605,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3326⟩,⟨⟨(R Z959 u23 23),(R Z5071 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),(R (R Z5705 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2673,Z7674,Z2673,Z2673⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z5247 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u8 Z2058 8),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u8 Z363 8),(R Z4358 u22 22),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1323,(R Z5438 u22 22),Z1323,Z1323⟩,⟨(R u45 Z2312 45),(R Z7109 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z746 u16 16),Z4574,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,Z5645,Z1608,Z1608⟩,⟨(R u49 Z2525 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3397⟩,⟨⟨Z998,(R Z5117 u78 78),Z998,Z998⟩,⟨Z1864,Z5746,Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3876,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1189 87),Z5270,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2100 u72 72),(R Z6754 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2892 u128 128)⟩,⟨⟨Z466,Z4459,Z466,Z466⟩,⟨(R (R Z1436 u12 12) u27 27),(R Z5459 u22 22),(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u45 Z2333 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158⟩,⟨⟨Z813,Z4675,Z813,Z813⟩,⟨Z1659,(R (R Z5663 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩,⟨⟨Z1021,(R Z5141 u78 78),Z1021,Z1021⟩,⟨(R u45 Z1905 45),Z5772,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2769,(R Z7787 u30 30),Z2769,Z2769⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5189 u78 78),Z1076,Z1076⟩,⟨(R u102 Z1988 102),Z5844,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2809 u23 23),(R (R Z7845 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4168 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1232 87),(R (R Z5353 u27 27) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2218 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2970⟩,⟨⟨(R u107 Z551 107),(R (R Z4493 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1517,(R (R Z5587 u27 27) u91 91),Z1517,Z1517⟩,⟨(R Z2457 u16 16),(R Z7320 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3252⟩,⟨⟨Z923,Z4728,Z923,Z923⟩,⟨Z1771,(R (R Z5693 u27 27) u91 91),Z1771,Z1771⟩,⟨Z2651,(R Z7641 u122 122),Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R Z5216 u22 22),Z1134,Z1134⟩,⟨Z2032,(R Z6038 u16 16),Z2032,Z2032⟩,Z2834⟩,⟨⟨Z341,(R (R Z4268 u27 27) u91 91),Z341,Z341⟩,⟨(R Z1302 u91 91),Z5379,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2243 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4509 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5611,Z1572,Z1572⟩,⟨(R u113 Z2512 113),(R Z7385 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3343⟩,⟨⟨(R u87 Z969 87),(R Z5078 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨Z2677,Z7679,Z2677,Z2677⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2068 8),(R (R (R Z6710 u64 64) u122 122) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2869⟩,⟨⟨(R u8 Z372 8),(R (R Z4421 u27 27) u91 91),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1338,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1338,Z1338⟩,⟨(R u109 Z2317 109),(R Z7129 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z750,Z4581,Z750,Z750⟩,⟨(R u87 Z1618 87),Z5650,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2529 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3418⟩,⟨⟨Z1002,(R Z5126 u78 78),Z1002,Z1002⟩,⟨Z1873,Z5751,Z1873,Z1873⟩,⟨Z2731,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2731,Z2731⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3881,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1193 87),Z5278,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6794,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4469 u27 27) u91 91),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1477,(R Z5475 u22 22),Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R Z7236 u122 122),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5668 u27 27) u91 91),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z7532 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩,⟨⟨Z1028,(R Z5146 u78 78),Z1028,Z1028⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5776,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2773,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2773,Z2773⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1038,(R Z5172 u78 78),Z1038,Z1038⟩,⟨(R u102 Z1975 102),Z5783,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2778,(R (R Z7826 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1198 87),Z5301,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2176,(R Z6819 u92 92),Z2176,Z2176⟩,Z2952⟩,⟨⟨(R u76 Z500 76),(R (R Z4474 u27 27) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1493,(R Z5491 u22 22),Z1493,Z1493⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7263 u30 30) u122 122),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4696,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5675 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z5197,Z1122,Z1122⟩,⟨(R u102 Z1993 102),Z5858,(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2818⟩,⟨⟨(R u8 Z258 8),(R (R Z4206 u27 27) u91 91),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1242,(R (R Z5359 u27 27) u91 91),Z1242,Z1242⟩,⟨(R u43 Z2225 43),Z6889,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u76 Z602 76),(R (R Z4498 u27 27) u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1550,(R (R Z5593 u27 27) u91 91),Z1550,Z1550⟩,⟨(R Z2483 u108 108),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3263⟩,⟨⟨Z931,(R Z5062 u78 78),Z931,Z931⟩,⟨Z1781,(R (R Z5698 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2663,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2663,Z2663⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R (R Z5235 u27 27) u91 91),Z1139,Z1139⟩,⟨Z2047,(R (R Z6346 u64 64) u128 128),Z2047,Z2047⟩,Z2846⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4321 u22 22) u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1309,Z5409,Z1309,Z1309⟩,⟨(R u43 Z2250 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z665 u78 78),Z4541,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5624,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2517 113),Z7399,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩,⟨⟨Z991,(R Z5086 u78 78),Z991,Z991⟩,⟨Z1853,Z5716,Z1853,Z1853⟩,⟨(R u49 Z2687 49),(R (R (R Z7687 u64 64) u122 122) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2080,Z6723,Z2080,Z2080⟩,Z2879⟩,⟨⟨(R u1 Z408 1),Z4430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R (R Z5449 u22 22) u27 27) u91 91),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2324 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z772,Z4588,Z772,Z772⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5656 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩,⟨⟨Z1007,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1007,Z1007⟩,⟨(R Z1884 u108 108),Z5757,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R (R Z2757 u22 22) u38 38),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5176 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u102 Z1981 102),Z5787,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2787,Z7834,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1219,Z5309,Z1219,Z1219⟩,⟨(R Z2203 u108 108),(R Z6829 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z2958⟩,⟨⟨Z512,(R (R Z4480 u27 27) u91 91),Z512,Z512⟩,⟨Z1506,(R Z5498 u22 22),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3211⟩,⟨⟨(R Z905 u22 22),Z4708,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5679 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2634,Z7573,Z2634,Z2634⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,Z5205,Z1126,Z1126⟩,⟨Z2006,Z5862,Z2006,Z2006⟩,(R u87 Z2822 87)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4218,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1260,Z5363,Z1260,Z1260⟩,⟨(R u107 Z2235 107),Z6895,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R Z4502 u27 27) u91 91),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1558,(R (R Z5597 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u49 Z2491 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3322⟩,⟨⟨Z936,(R Z5068 u78 78),Z936,Z936⟩,⟨(R u43 Z1801 43),(R (R Z5702 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2670,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2670,Z2670⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1143,Z5244,Z1143,Z1143⟩,⟨Z2055,(R Z6458 u30 30),Z2055,Z2055⟩,Z2853⟩,⟨⟨(R u8 Z357 8),(R Z4350 u22 22),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1317,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1317,Z1317⟩,⟨(R u45 Z2309 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4566,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1602,Z5639,Z1602,Z1602⟩,⟨Z2522,(R (R Z7410 u64 64) u128 128),Z2522,Z2522⟩,Z3393⟩,⟨⟨Z995,(R (R Z5101 u22 22) u78 78),Z995,Z995⟩,⟨Z1860,Z5742,Z1860,Z1860⟩,⟨(R u49 Z2700 49),(R (R Z7735 u30 30) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3873,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u87 Z1186 87),Z5266,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2087 102),Z6740,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2889⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1428,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1428,Z1428⟩,⟨(R u109 Z2328 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5660 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7502 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩,⟨⟨Z1016,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1016,Z1016⟩,⟨(R Z1889 u108 108),Z5769,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u102 Z2763 102),(R Z7784 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),(R Z5185 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z1985 102),Z5810,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2795,(R (R Z7841 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1228 87),(R (R Z5340 u27 27) u91 91),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2963⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4490 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1514,(R Z5503 u22 22),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z920,Z4720,Z920,Z920⟩,⟨(R Z1756 u38 38),(R (R Z5690 u27 27) u91 91),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2647,(R (R Z7622 u64 64) u128 128),Z2647,Z2647⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1131,Z1131⟩,⟨Z2020,Z5867,Z2020,Z2020⟩,(R u87 Z2831 87)⟩,⟨⟨(R u8 Z307 8),Z4248,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1290,Z5376,Z1290,Z1290⟩,⟨(R u107 Z2239 107),(R Z6972 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u45 Z625 45),(R (R Z4506 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1568 u78 78),Z5607,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2507 113),(R Z7372 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3327⟩,⟨⟨(R Z960 u27 27),(R Z5072 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1819 107),(R (R Z5706 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,Z7675,Z2674,Z2674⟩,Z3589⟩⟩,⟨⟨⟨Z113,Z3845,Z113,Z113⟩,⟨Z1147,(R (R Z5248 u27 27) u91 91),Z1147,Z1147⟩,⟨(R u8 Z2059 8),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u8 Z365 8),(R Z4360 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1327,(R Z5439 u22 22),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7112,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z747 u16 16),Z4575,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1612 87),Z5646,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2526 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩,⟨⟨Z999,(R Z5122 u78 78),Z999,Z999⟩,⟨Z1866,Z5747,Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3878,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1190 87),Z5273,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6762 u122 122),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z477,Z4460,Z477,Z477⟩,⟨(R (R Z1437 u12 12) u27 27),(R Z5460 u22 22),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2335 45),Z7227,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3163⟩,⟨⟨(R u76 Z822 76),Z4676,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1665,(R (R Z5665 u27 27) u91 91),Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R (R Z7522 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨Z1022,(R Z5143 u78 78),Z1022,Z1022⟩,⟨(R Z1913 u38 38),Z5773,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u102 Z2770 102),(R Z7788 u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5190 u78 78),Z1077,Z1077⟩,⟨(R u102 Z1989 102),Z5846,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R Z2810 u23 23),(R (R Z7847 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1234 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2221 43),Z6857,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2972⟩,⟨⟨(R u107 Z556 107),(R (R Z4494 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R (R Z5588 u27 27) u91 91),Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7323 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨Z926,Z4732,Z926,Z926⟩,⟨Z1772,(R (R Z5694 u27 27) u91 91),Z1772,Z1772⟩,⟨Z2659,(R (R Z7642 u64 64) u128 128),Z2659,Z2659⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,(R Z5217 u22 22),Z1135,Z1135⟩,⟨Z2041,(R Z6170 u16 16),Z2041,Z2041⟩,Z2840⟩,⟨⟨(R u87 Z342 87),Z4276,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1304 u91 91),Z5380,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2244 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z4510 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5613,Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3345⟩,⟨⟨(R u87 Z981 87),(R Z5081 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨Z2678,(R (R Z7681 u64 64) u128 128),Z2678,Z2678⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1178 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2069 8),(R (R (R Z6712 u64 64) u122 122) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2870⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4422 u27 27) u91 91),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1341,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1341,Z1341⟩,⟨(R u109 Z2320 109),(R Z7131 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z751,Z4582,Z751,Z751⟩,⟨(R Z1621 u91 91),Z5651,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2530 49),(R Z7455 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3428⟩,⟨⟨Z1003,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1003,Z1003⟩,⟨Z1875,Z5752,Z1875,Z1875⟩,⟨Z2734,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2734,Z2734⟩,Z3652⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3882,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1194 87),Z5281,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u76 Z488 76),(R (R Z4470 u27 27) u91 91),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1489 u30 30),(R Z5477 u22 22),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7237 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4684,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1675 u128 128),(R (R Z5669 u27 27) u91 91),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2604 113),(R Z7533 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩,⟨⟨Z1031,(R Z5147 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1930 109),Z5777,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u102 Z2774 102),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(R Z5173 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1976 102),Z5784,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2779 102),(R (R Z7829 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3926 u27 27) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1199 87),Z5302,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2177,(R Z6820 u30 30),Z2177,Z2177⟩,Z2953⟩,⟨⟨(R u76 Z501 76),(R (R Z4475 u27 27) u91 91),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1497,(R Z5494 u22 22),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4700,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5676 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,Z5198,Z1123,Z1123⟩,⟨(R u102 Z1994 102),Z5859,(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2819⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4208 u27 27) u91 91),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1245,(R (R Z5360 u27 27) u91 91),Z1245,Z1245⟩,⟨(R u107 Z2232 107),(R Z6891 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4499 u27 27) u91 91),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1552,(R (R Z5594 u27 27) u91 91),Z1552,Z1552⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3317⟩,⟨⟨Z932,(R Z5064 u78 78),Z932,Z932⟩,⟨Z1784,(R (R Z5699 u27 27) u91 91),Z1784,Z1784⟩,⟨Z2665,(R Z7653 u30 30),Z2665,Z2665⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5236,Z1140,Z1140⟩,⟨Z2048,(R (R Z6348 u64 64) u128 128),Z2048,Z2048⟩,Z2847⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4322 u22 22) u27 27) u91 91),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1310,Z5410,Z1310,Z1310⟩,⟨(R u45 Z2299 45),Z7010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4550,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5634,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2518 113),(R Z7401 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨Z992,(R Z5087 u78 78),Z992,Z992⟩,⟨Z1856,Z5735,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨(R u87 Z1183 87),Z5263,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2081,(R (R Z6730 u64 64) u128 128),Z2081,Z2081⟩,Z2885⟩,⟨⟨(R u1 Z414 1),Z4449,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R (R Z5450 u22 22) u27 27) u91 91),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2325 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z773,Z4604,Z773,Z773⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5657 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩,⟨⟨Z1008,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1008,Z1008⟩,⟨(R Z1885 u108 108),Z5759,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R (R Z2759 u22 22) u38 38),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5177 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u102 Z1982 102),Z5788,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2789,(R (R Z7836 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z225 65),(R Z4128 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1220 8),Z5310,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6837 u122 122),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,Z2959⟩,⟨⟨(R u43 Z525 43),(R (R Z4486 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1507,(R Z5499 u22 22),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7292 u64 64) u122 122) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z906 u22 22),Z4712,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1731,(R (R Z5687 u27 27) u91 91),Z1731,Z1731⟩,⟨Z2643,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2643,Z2643⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,Z5206,Z1127,Z1127⟩,⟨Z2012,Z5863,Z2012,Z2012⟩,(R u87 Z2823 87)⟩,⟨⟨Z300,Z4220,Z300,Z300⟩,⟨(R Z1278 u27 27),Z5370,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2236 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z4503 u27 27) u91 91),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1560,Z5598,Z1560,Z1560⟩,⟨(R u49 Z2495 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3324⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5069 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u43 Z1804 43),(R (R Z5703 u27 27) u91 91),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2671,(R (R Z7666 u64 64) u128 128),Z2671,Z2671⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z5245,Z1144,Z1144⟩,⟨(R u8 Z2056 8),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2856⟩,⟨⟨(R u8 Z359 8),(R Z4352 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,(R Z5434 u22 22),Z1321,Z1321⟩,⟨(R u45 Z2310 45),Z7087,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4568,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),Z5642,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2523 49),(R Z7424 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3394⟩,⟨⟨Z996,(R (R (R Z5115 u27 27) u78 78) u91 91),Z996,Z996⟩,⟨Z1862,Z5744,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3874,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1187 87),Z5267,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2089 102),(R (R Z6747 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2890 u128 128)⟩,⟨⟨Z455,Z4456,Z455,Z455⟩,⟨Z1431,(R Z5455 u22 22),Z1431,Z1431⟩,⟨(R u45 Z2330 45),(R Z7193 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z809 76),Z4620,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1653,(R (R Z5661 u27 27) u91 91),Z1653,Z1653⟩,⟨(R Z2574 u122 122),Z7506,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3463⟩,⟨⟨Z1018,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1018,Z1018⟩,⟨Z1890,Z5770,Z1890,Z1890⟩,⟨Z2764,(R (R Z7785 u30 30) u122 122),Z2764,Z2764⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1071 87),(R Z5186 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z1986 102),Z5813,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2801,(R (R (R Z7842 u64 64) u122 122) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1229 87),Z5342,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2214 43),(R Z6850 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2965⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4491 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1515,(R Z5505 u22 22),Z1515,Z1515⟩,⟨Z2435,(R (R Z7311 u16 16) u30 30),Z2435,Z2435⟩,Z3237⟩,⟨⟨Z921,Z4724,Z921,Z921⟩,⟨(R u102 Z1768 102),(R (R Z5691 u27 27) u91 91),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2648,(R (R (R Z7632 u64 64) u122 122) u128 128),Z2648,Z2648⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R Z5211 u22 22),Z1132,Z1132⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,(R u87 Z2832 87)⟩,⟨⟨(R u8 Z309 8),Z4252,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1299,Z5377,Z1299,Z1299⟩,⟨(R u107 Z2240 107),(R Z6973 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3052⟩,⟨⟨(R u45 Z628 45),(R (R Z4507 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1569 u78 78),Z5608,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2508 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u107 Z1827 107),(R (R Z5707 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2675,(R (R Z7677 u64 64) u128 128),Z2675,Z2675⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1175 87),(R (R Z5249 u27 27) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2066,(R (R Z6628 u64 64) u128 128),Z2066,Z2066⟩,(R Z2866 u64 64)⟩,⟨⟨(R u8 Z366 8),(R Z4366 u22 22),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1329 u30 30),(R Z5440 u22 22),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z748 u16 16),Z4577,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1613 87),Z5647,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2527 49),(R (R Z7444 u30 30) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3412⟩,⟨⟨Z1000,(R Z5123 u78 78),Z1000,Z1000⟩,⟨Z1867,Z5748,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3637⟩⟩,⟨⟨⟨Z177,Z3879,Z177,Z177⟩,⟨(R u87 Z1191 87),Z5275,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u49 Z2908 49)⟩,⟨⟨Z478,Z4466,Z478,Z478⟩,⟨(R (R Z1438 u12 12) u27 27),(R Z5461 u22 22),(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R u45 Z2336 45),(R Z7228 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4677,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1672 u92 92),(R (R Z5666 u27 27) u91 91),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2588 49),(R Z7526 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨Z1025,(R Z5144 u78 78),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5774,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2771,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2771,Z2771⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1082 87),(R Z5191 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1990 102),Z5852,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2815,(R (R (R Z7848 u64 64) u122 122) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z244,(R Z4174 u78 78),Z244,Z244⟩,⟨(R u87 Z1236 87),(R (R Z5356 u27 27) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2222 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2999⟩,⟨⟨(R u76 Z592 76),(R (R Z4495 u27 27) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1546,(R (R Z5589 u27 27) u91 91),Z1546,Z1546⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z927,(R Z5057 u78 78),Z927,Z927⟩,⟨(R u102 Z1774 102),(R (R Z5695 u27 27) u91 91),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2660,(R Z7646 u92 92),Z2660,Z2660⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,(R Z5218 u22 22),Z1136,Z1136⟩,⟨Z2043,(R Z6266 u16 16),Z2043,Z2043⟩,Z2841⟩,⟨⟨(R u87 Z343 87),Z4299,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1305,Z5381,Z1305,Z1305⟩,⟨(R u43 Z2245 43),(R Z6995 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z4511 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z5614,Z1576,Z1576⟩,⟨(R u113 Z2514 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩,⟨⟨(R Z986 u91 91),(R Z5083 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1840,Z5713,Z1840,Z1840⟩,⟨Z2679,Z7682,Z2679,Z2679⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),(R (R Z5254 u27 27) u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z2076 102),Z6713,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2872⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4423 u27 27) u91 91),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1350,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R Z7139 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z752,Z4583,Z752,Z752⟩,⟨Z1625,Z5652,Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R Z7456 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨Z1004,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1004,Z1004⟩,⟨Z1876,Z5754,Z1876,Z1876⟩,⟨Z2736,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2736,Z2736⟩,Z3653⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3883,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1195 87),Z5282,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6797 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2942 u122 122)⟩,⟨⟨(R u76 Z489 76),(R (R Z4471 u27 27) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1490 u30 30),(R Z5478 u22 22),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2358 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5670 u27 27) u91 91),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7534 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩,⟨⟨Z1034,(R Z5151 u78 78),Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z5778,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R (R (R (R Z7796 u30 30) u64 64) u122 122) u128 128),Z2775,Z2775⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33560 ok33560)
