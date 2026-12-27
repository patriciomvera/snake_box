import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483657891) (lf 57349) (lf 57349)) (node (lf 1974445) (lf 8264961092519480180776) (lf 1974445) (lf 1974445)) (node (lf 1728659) (lf 1153014972222357512) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 92368171745412) (lf 1080973874818842696) (lf 92368171745412) (lf 92368171745412)) (node (lf 12953559227) (lf 1008919577772163150) (lf 12953559227) (lf 12953559227)) (node (lf 2056403) (lf 1153019370671587342) (lf 2056403) (lf 2056403)) (lf 140204578824383)) (node (node (lf 1261021641035644936) (lf 131952938975256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5302198343) (lf 1144026468021420108) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1153051257985663012) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 127004935774343) (lf 900814494077878302) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306960629957) (lf 8265069198701746569292) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 1153051259596275772) (lf 7584194661) (lf 7584194661)) (lf 3252619))) (node (node (node (lf 1597587) (lf 102266796531766) (lf 1597587) (lf 1597587)) (node (lf 1089973376418857106) (lf 7822320299542938452008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 1153025967338799112) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 5167489035) (lf 1080977167783411779) (lf 5167489035) (lf 5167489035)) (node (lf 12819325111) (lf 918836590779400246) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 6936714443421567451156) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 12550627475) (lf 123157785346072) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 7527172407557188288576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1153019372550635562) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 12416524453) (lf 900822190659272734) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 1080980466855444564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 1153055658985029712) (lf 69826572574799) (lf 69826572574799)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 112163273785420) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 1080963977670688822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 7674485122781442850828) (lf 1630359) (lf 1630359)) (lf 1693419988264484952)) (node (node (lf 13892837519) (lf 1144046259834699888) (lf 13892837519) (lf 13892837519)) (node (lf 21475369020) (lf 7600977392753112088630) (lf 21475369020) (lf 21475369020)) (node (lf 1585320401457315920) (lf 1153035863748902932) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 10551960982613777367054) (lf 1080973869248479256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 119311039013001) (lf 927847084408291392) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 1153025970157371442) (lf 62129454227529) (lf 62129454227529)) (lf 3490135)) (node (node (lf 12550774955) (lf 7527172388865490616350) (lf 12550774955) (lf 12550774955)) (node (lf 5436465225) (lf 950373881725190182) (lf 5436465225) (lf 5436465225)) (lf 16040911055) (lf 105564055535640))) (node (node (node (lf 10134610055) (lf 918839888039215168) (lf 10134610055) (lf 10134610055)) (node (lf 12886417590) (lf 1080969475228827712) (lf 12886417590) (lf 12886417590)) (node (lf 15101272265) (lf 1153029266142167052) (lf 15101272265) (lf 15101272265)) (lf 1711434935858593852)) (node (node (lf 5704425491) (lf 819747494782369816) (lf 5704425491) (lf 5704425491)) (node (lf 97926681079912863791333380) (lf 1008911882130292800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 936849888569327652) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 1400995) (lf 123153356161048) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 7822347338732888768584) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110232232) (lf 1062963873617641552) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309929)) (node (node (lf 130303739076749) (lf 8855446048566051340318) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 828740405888663560) (lf 123709085573321) (lf 123709085573321)) (lf 16175194345) (lf 918823944785068062)))) (node (node (node (node (lf 1138821) (lf 116559776604244) (lf 1138821) (lf 1138821)) (node (lf 12953428137) (lf 864793394311331880) (lf 12953428137) (lf 12953428137)) (node (lf 102762089264516544363790356) (lf 882806691161735176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852679253)) (node (node (lf 109962438189188) (lf 1144024264971190339) (lf 109962438189188) (lf 109962438189188)) (node (lf 1564735) (lf 1008922876307046484) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1153024868229808142) (lf 2056347) (lf 2056347)) (lf 9445881518900173848766)) (node (node (lf 1261056275853262856) (lf 864791188308672536) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15503794375) (lf 113262180892750) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 936849888703545382) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 127005875298439) (lf 1008900885134966814) (lf 127005875298439) (lf 127005875298439)) (node (lf 8117504253868195217548) (lf 954875279242330188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 1153049060707205182) (lf 132507057823949) (lf 132507057823949)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 3422855189) (lf 8855355982071061905448) (lf 3422855189) (lf 3422855189)) (node (lf 974871) (lf 8707800026287440527368) (lf 974871) (lf 974871)) (lf 8121147447)) (node (node (lf 13758472331) (lf 1080980466318344227) (lf 13758472331) (lf 13758472331)) (node (lf 17114325179) (lf 1080966177365033014) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 1153014973027663892) (lf 778319) (lf 778319)) (lf 3252619)) (node (node (lf 1548443) (lf 900825483422728216) (lf 1548443) (lf 1548443)) (node (lf 99135754527527676485861384) (lf 8855337980866691924032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1153029268155433002) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 128105521160357) (lf 1008908581716361246) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 9372026976508780085344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 1153055660864077932) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3441023))) (node (node (node (lf 11074183301) (lf 123157785895008) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669491) (lf 109963646435400) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 7674584201973245181964) (lf 6510288981) (lf 6510288981)) (lf 1007731)) (node (node (lf 5435940873) (lf 94568603435032) (lf 5435940873) (lf 5435940873)) (node (lf 12953559225) (lf 8265096208204882935862) (lf 12953559225) (lf 12953559225)) (node (lf 17248821465) (lf 6272640672762163413028) (lf 17248821465) (lf 17248821465)) (lf 3408153)) (node (node (lf 12819095695) (lf 1080976068271767576) (lf 12819095695) (lf 12819095695)) (node (lf 8560226109437932765320) (lf 954868682172563520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 1153055656971763762) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 15772115115) (lf 900806794946347038) (lf 15772115115) (lf 15772115115)) (node (lf 53331750395977) (lf 140751649865788) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281) (lf 10939727896))) (node (node (node (lf 13356032135) (lf 1008911880586788928) (lf 13356032135) (lf 13356032135)) (node (lf 103916399648939) (lf 927851485944463432) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 1153035863212032012) (lf 680011) (lf 680011)) (lf 14093884496544902529118)) (node (node (lf 14295408773) (lf 918826688060915736) (lf 14295408773) (lf 14295408773)) (node (lf 125907840344261) (lf 918844287629230152) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 7674692301558441803812) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 774711505958748292) (lf 139646433427480) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928820162573) (lf 9371873840927309676616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 140753327554668) (lf 7449960491) (lf 7449960491)) (lf 3244397)) (node (node (lf 1400975) (lf 819749701456150568) (lf 1400975) (lf 1400975)) (node (lf 132505178579145) (lf 7674512142180183867400) (lf 132505178579145) (lf 132505178579145)) (lf 17248952557) (lf 1008895937332641822)))) (node (node (node (node (lf 1138823) (lf 11543707683) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 954865386858905640) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1071957875511640072) (lf 134704470204565) (lf 134704470204565)) (lf 8121131093)) (node (node (lf 9597722763) (lf 1080976068271767619) (lf 9597722763) (lf 9597722763)) (node (lf 69823216672799) (lf 1080987067414872160) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 8781587005880947834894) (lf 6510321741) (lf 6510321741)) (lf 141303419248833)) (node (node (lf 2080595979) (lf 1080963973643681816) (lf 2080595979) (lf 2080595979)) (node (lf 15503777927) (lf 116560715776084) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1153029267886997542) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 57727112241189) (lf 837769596852682782) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 9372026965513663807564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152620) (lf 1153035866970128452) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 107214598504502) (lf 2483134469) (lf 2483134469)) (node (lf 7852236837) (lf 9371873823335123632168) (lf 7852236837) (lf 7852236837)) (node (lf 2023641) (lf 8707908112678497615880) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 918828891447050372) (lf 1144030866671910996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 140200551833759) (lf 7527136373262611120182) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 1153019371074240532) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 1548429) (lf 1008911876090232856) (lf 1548429) (lf 1548429)) (node (lf 128107132035271) (lf 7822338327135587500096) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1153051258388316202) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 15637749897) (lf 7379562407478526738462) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194343) (lf 89620801110040))) (node (node (node (lf 1105927) (lf 131954483085424) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 131953878990960) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 7674611223571009454092) (lf 6510288969) (lf 6510288969)) (lf 17114816699)) (node (node (lf 149538950201352) (lf 918821190502694936) (lf 149538950201352) (lf 149538950201352)) (node (lf 17248559289) (lf 8855446061760190873654) (lf 17248559289) (lf 17248559289)) (node (lf 876647) (lf 1153012775078117412) (lf 876647) (lf 876647)) (lf 3522841)) (node (node (lf 1843393) (lf 1008919572671741976) (lf 1843393) (lf 1843393)) (node (lf 1663051) (lf 1080969471739166784) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 140750106329148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539297)) (node (node (lf 15906218155) (lf 8265060166213724373022) (lf 15906218155) (lf 15906218155)) (node (lf 7583965261) (lf 1071972722542493758) (lf 7583965261) (lf 7583965261)) (lf 1657386792662171728) (lf 94568940027934))) (node (node (node (lf 1677795333) (lf 105564055994432) (lf 1677795333) (lf 1677795333)) (node (lf 9224227824150620029098) (lf 109962706485320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810643) (lf 1153055654421626892) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 3691192343) (lf 1144006672784883736) (lf 3691192343) (lf 3691192343)) (node (lf 125908377247941) (lf 1080973874214862920) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1153029267752779812) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 1026915284114751620) (lf 7084306415907579953182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 9371900862525073948744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 7674728343549600366652) (lf 15906726059) (lf 15906726059)) (lf 3244399)) (node (node (lf 1958055) (lf 927836092513239080) (lf 1958055) (lf 1958055)) (node (lf 1080978823360118984) (lf 8781388844198808289288) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17248952529) (lf 107212987891742)))) (node (node (node (node (lf 1204363) (lf 139649520484387) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 1144016571208810536) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 7674692286165279014920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443654372)) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 12953575611) (lf 1144046258291196016) (lf 12953575611) (lf 12953575611)) (node (lf 761933) (lf 1153051256509267982) (lf 761933) (lf 761933)) (lf 1157564758318907584)) (node (node (lf 1532059) (lf 109963645616152) (lf 1532059) (lf 1532059)) (node (lf 44535120437257) (lf 1144037463137697888) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8781695105466144456742) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 12416524455) (lf 8264961087021922041886) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 9371954909019137376334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 1153049061915164752) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 109964250529864) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 918834391085056054) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 1153055654153191432) (lf 1728663) (lf 1728663)) (lf 1144050111280365750)) (node (node (lf 10671480971) (lf 1144037461594194016) (lf 10671480971) (lf 10671480971)) (node (lf 175926223028284) (lf 9371810780636921724982) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 9002857866071852417044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293453)) (node (node (lf 1302559) (lf 918844280247222296) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 9371864829330008408128) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1098979476094484530) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 163834346430498) (lf 8265006123018195828766) (lf 163834346430498) (lf 163834346430498)) (node (lf 62127843434573) (lf 950373881590972452) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485263) (lf 12482535448))) (node (node (node (lf 9597689991) (lf 13087752312) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 918839888643194944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 7674692288364302270476) (lf 5973286937) (lf 5973286937)) (lf 7852630077)) (node (node (lf 12013723795) (lf 1080950779503951896) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 900825491073204288) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 6936777502612443775012) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 352291) (lf 1008922871206674456) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1071961177267748926) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342691)) (node (node (lf 15906218149) (lf 8265096195010743402526) (lf 15906218149) (lf 15906218149)) (node (lf 7584096337) (lf 140753864646772) (lf 7584096337) (lf 7584096337)) (lf 141303419363565) (lf 102265185132574))) (node (node (node (lf 40134926082057) (lf 918844280247222307) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224227823600260169882) (lf 1008918478260535372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827019) (lf 1153011674090078222) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 10671546503) (lf 112161729380376) (lf 10671546503) (lf 10671546503)) (node (lf 8412634141899923931268) (lf 954875283671515212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1153035864822644772) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 88859811120682653817520134) (lf 9371702681051725103134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 1080973869785677896) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 8707800054874742849596) (lf 16846250155) (lf 16846250155)) (lf 3457393)) (node (node (lf 16040419471) (lf 94569275260968) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 8781397851398063046664) (lf 696403) (lf 696403)) (lf 16443662515) (lf 918841537642201128))))) (node (node (node (node (node (lf 90119) (lf 105564660326464) (lf 90119) (lf 90119)) (node (lf 1581225) (lf 8855256902879259574312) (lf 1581225) (lf 1581225)) (node (lf 1744981) (lf 828760197098258440) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 109960357789828) (lf 109962102505544) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685107373) (lf 1080977171810222158) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 1044936278150021134) (lf 1728667) (lf 1728667)) (lf 9445881521099734106334)) (node (node (lf 10330573011789929414664) (lf 11543707672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6912860231) (lf 954876383183142990) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 1153055656032239652) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 12282290311) (lf 918828892587393054) (lf 12282290311) (lf 12282290311)) (node (lf 130305886822541) (lf 8855365009061525962828) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 1153052359107919932) (lf 7584194637) (lf 7584194637)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 107214867447862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094058533) (lf 900812292504485928) (lf 4094058533) (lf 4094058533)) (node (lf 778263) (lf 7674728314962298044424) (lf 778263) (lf 778263)) (lf 8121147507)) (node (node (lf 5167489029) (lf 113262784872526) (lf 5167489029) (lf 5167489029)) (node (lf 105015911309471) (lf 927843790034157622) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 9002749779680795328532) (lf 1810645) (lf 1810645)) (lf 3195139)) (node (node (lf 12550627467) (lf 131953878499352) (lf 12550627467) (lf 12550627467)) (node (lf 99135754491495030974873608) (lf 7600959383852160712768) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 140749837778986) (lf 7047274535) (lf 7047274535)) (lf 3490121)) (node (node (lf 11342749833) (lf 918836589168787486) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967755) (lf 9372026969911710318676) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438291535) (lf 1153051262549065832) (lf 69826438291535) (lf 69826438291535)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 113262785413198) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091763) (lf 100067101835318) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 8559928838321111941132) (lf 2023575) (lf 2023575)) (lf 1693419988130267224)) (node (node (lf 927828394254614662) (lf 139648916504696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953575609) (lf 7822338321638029361206) (lf 12953575609) (lf 12953575609)) (node (lf 15101305041) (lf 1153049057888632852) (lf 15101305041) (lf 15101305041)) (lf 3490065)) (node (node (lf 10671579279) (lf 109959216431128) (lf 10671579279) (lf 10671579279)) (node (lf 128107132035209) (lf 9371873836529263165504) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 8707800049377184710706) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 11611234443) (lf 7600959365160463040542) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 140751649783858) (lf 62128917192783) (lf 62128917192783)) (lf 17114718415) (lf 112163272884248))) (node (node (node (lf 11208351879) (lf 918841539252813888) (lf 11208351879) (lf 11208351879)) (node (lf 12416630952) (lf 105564659974208) (lf 12416630952) (lf 12416630952)) (node (lf 761931) (lf 8560226075896518934540) (lf 761931) (lf 761931)) (lf 1711431637323710524)) (node (node (lf 1677893637) (lf 102265856000024) (lf 1677893637) (lf 1677893637)) (node (lf 97926681115941660810297348) (lf 1080969476168351808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1044936279626416164) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 1466531) (lf 1144037459110920216) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8265069196502723313736) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 1098992670636671056) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342697)) (node (node (lf 8707709974640019669132) (lf 1080950780041494558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595529) (lf 7674485120582419595272) (lf 132505178595529) (lf 132505178595529)) (lf 16175194321) (lf 918841536971112478)))) (node (node (node (node (lf 1204357) (lf 116561320181844) (lf 1204357) (lf 1204357)) (node (lf 16174653609) (lf 900822191330361384) (lf 16174653609) (lf 16174653609)) (node (lf 102762974726248130400632852) (lf 936849886690279432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131109)) (node (node (lf 1006739467) (lf 1144024269602144328) (lf 1006739467) (lf 1006739467)) (node (lf 35738356211743) (lf 1080980470345105492) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 1153025967741452302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 1261056275853246472) (lf 900819985864507416) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490512007) (lf 1144027567533047886) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1044936279760633894) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 1080958479173025822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707800064226900869260) (lf 9371900864724097204300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 1153051259730493502) (lf 132507057627309) (lf 132507057627309)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 954870335600754742) (lf 2483101701) (lf 2483101701)) (node (lf 7852154917) (lf 9371864816135868874792) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038938879508502) (lf 8781587002582412951560) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800679)) (node (node (lf 11610988677) (lf 1080980466318344259) (lf 11610988677) (lf 11610988677)) (node (lf 140200551866527) (lf 102266796179510) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 828760197903564820) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 12684845205) (lf 918839882200645656) (lf 12684845205) (lf 12684845205)) (node (lf 114912455614661) (lf 900825486644019264) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 8560226092389193351210) (lf 15638257863) (lf 15638257863)) (lf 3408207)) (node (node (lf 128104447385737) (lf 1080966175754420254) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 1144037459111116896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538450182222) (lf 1153055660998295662) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3473791))) (node (node (node (lf 13221666949) (lf 123157785346115) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 112162669690956) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1153011673955860492) (lf 5973385289) (lf 5973385289)) (lf 1007723)) (node (node (lf 5435924489) (lf 102265184829464) (lf 5435924489) (lf 5435924489)) (node (lf 17248559293) (lf 8855392018564662329398) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 828753601907441700) (lf 17248821457) (lf 17248821457)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 112158239719448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 9371900858127027437632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 936852088934760508) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 11611234469) (lf 9371846796239801221150) (lf 11611234469) (lf 11611234469)) (node (lf 5436448841) (lf 140752455172156) (lf 5436448841) (lf 5436448841)) (lf 62129856946257) (lf 13087211544))) (node (node (node (lf 7305658333200028598407) (lf 1008913531800387648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816351084699) (lf 954873083708735560) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 1153049057351761932) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 116558232961156) (lf 927833887449874456) (lf 116558232961156) (lf 116558232961156)) (node (lf 112713432342661) (lf 927851486883987528) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 9002857874867945439268) (lf 1925315) (lf 1925315)) (lf 3227943)) (node (node (lf 1026915284316102818) (lf 774711505487986718) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 140753461772398) (lf 16040960235) (lf 16040960235)) (lf 3309933)) (node (node (lf 1958059) (lf 102266125484072) (lf 1958059) (lf 1958059)) (node (lf 132506252353741) (lf 1153002877594271752) (lf 132506252353741) (lf 132506252353741)) (lf 16175177937) (lf 1008913529518686238)))) (node (node (node (node (lf 1204359) (lf 11544060024) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 1008908582387449896) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406084) (lf 1098979473275912200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958565)) (node (node (lf 10403029131) (lf 1080976073842098252) (lf 10403029131) (lf 10403029131)) (node (lf 1432213955031851062) (lf 123156846018656) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 794717) (lf 9002947934765865107470) (lf 794717) (lf 794717)) (lf 141304291786976)) (node (node (lf 1302683) (lf 100063611633688) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 1144030866067931220) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8560226090190170095654) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 57727112241161) (lf 7084369466302363254814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1144026463994839116) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 1153052359644790852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1144021519950659638) (lf 4630618117) (lf 4630618117)) (node (lf 7852236821) (lf 9371900844932887904296) (lf 7852236821) (lf 7852236821)) (node (lf 1777815) (lf 8781695088973470040072) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 1171471) (lf 1080987068958376032) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 7600923349557583544374) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 846777894948012052) (lf 2089183) (lf 2089183)) (lf 3293449)) (node (node (lf 1810573) (lf 1080969471201902616) (lf 1810573) (lf 1810573)) (node (lf 114912455614601) (lf 8265060184905422045248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1153052357899960362) (lf 16577781927) (lf 16577781927)) (lf 3375445)) (node (node (lf 128105521160329) (lf 7527136360068471586846) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 140751649439752) (lf 1712209) (lf 1712209)) (lf 140203907735759) (lf 107212987154456))) (node (node (node (lf 1006706695) (lf 12483231779) (lf 1006706695) (lf 1006706695)) (node (lf 7010591510958326464662) (lf 12483657848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 1153019370537369612) (lf 8120967257) (lf 8120967257)) (lf 16846315707)) (node (node (lf 1204243) (lf 927828389891653656) (lf 1204243) (lf 1204243)) (node (lf 2105537) (lf 9371954895824997842998) (lf 2105537) (lf 2105537)) (node (lf 876611) (lf 7674611236765148987428) (lf 876611) (lf 876611)) (lf 3359007)) (node (node (lf 15033958558) (lf 1080977167783411736) (lf 15033958558) (lf 15033958558)) (node (lf 5302231115) (lf 9372026958916594040896) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 936853188446388286) (lf 128108608430249) (lf 128108608430249)) (lf 3162467)) (node (node (lf 95119232770189) (lf 918821193455861790) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 140751650029648) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662138960) (lf 107213927727134))) (node (node (node (lf 2751668233) (lf 107215269593152) (lf 2751668233) (lf 2751668233)) (node (lf 9224227824150620029082) (lf 1144024268058640456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810635) (lf 1153002877996924942) (lf 1810635) (lf 1810635)) (lf 141304358985975)) (node (node (lf 3691241495) (lf 100067101294616) (lf 3691241495) (lf 3691241495)) (node (lf 117111747289221) (lf 109963646009416) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 8560226089090658467876) (lf 1597603) (lf 1597603)) (lf 3244331)) (node (node (lf 10846928731713944436742) (lf 7379454321087469649950) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 8855446071655795523656) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 8560172059089269456956) (lf 16846282987) (lf 16846282987)) (lf 3342703)) (node (node (lf 1564815) (lf 954857690277511208) (lf 1564815) (lf 1564815)) (node (lf 1080987069898670284) (lf 1153011673687425032) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7852679219) (lf 1144003926154002462)))) (node (node (node (node (lf 1335435) (lf 139649520787582) (lf 1335435) (lf 1335435)) (node (lf 837769598262853778) (lf 7379562412976084877352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 8560136001704948105224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443654356)) (node (node (lf 13624500363) (lf 954876383787122766) (lf 13624500363) (lf 13624500363)) (node (lf 140200686117051) (lf 139649520484472) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 1153055654555844622) (lf 15101305045) (lf 15101305045)) (lf 1157564758318907584)) (node (node (lf 10671579283) (lf 112162668904472) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 131953878564976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1153049059096592422) (lf 16443547845) (lf 16443547845)) (lf 3375433)) (node (node (lf 11342766217) (lf 8855256897381701435422) (lf 11342766217) (lf 11342766217)) (node (lf 100948774286038799349235726) (lf 9372026966613175435342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9003074071839315427408) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 112162668904483) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 927841590339813430) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 6051171644292049518604) (lf 2023647) (lf 2023647)) (lf 13872496543863466164312)) (node (node (lf 13892706443) (lf 1144037463741677664) (lf 13892706443) (lf 13892706443)) (node (lf 175926223028284) (lf 8265042165009354391606) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1153024868632461332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326221)) (node (node (lf 10551960965571011592206) (lf 927851479636181016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642343) (lf 140749837844530) (lf 66528037642343) (lf 66528037642343)) (lf 3490133)) (node (node (lf 1342130965958639626) (lf 8855301933377975222302) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465229) (lf 1004417077119418404) (lf 5436465229) (lf 5436465229)) (lf 17114718443) (lf 12483584024))) (node (node (node (lf 10134560903) (lf 139650460311678) (lf 10134560903) (lf 10134560903)) (node (lf 106115288719529) (lf 927847087897952320) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901657) (lf 1153024868095590412) (lf 8120901657) (lf 8120901657)) (lf 1711434936395595868)) (node (node (lf 7748434236364146507923) (lf 86869471903768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 918839889582719040) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 417827) (lf 1080980466318344216) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 8855355999663247949896) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461608) (lf 140750240546878) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178857)) (node (node (lf 12684992653) (lf 8855392005370522796062) (lf 12684992653) (lf 12684992653)) (node (lf 114912858317001) (lf 828739306377019400) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107217) (lf 107214867251230))) (node (node (node (lf 79791760605869319544422404) (lf 918844288233209928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1548349) (lf 1080976072298594380) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 7674593210272011567118) (lf 2056415) (lf 2056415)) (lf 141304358953151)) (node (node (lf 12282224791) (lf 113261241024536) (lf 12282224791) (lf 12282224791)) (node (lf 8412670170696942895236) (lf 1008918479200059468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 8707908128071660404772) (lf 7852597349) (lf 7852597349)) (lf 3506485)) (node (node (lf 10847144912192639614982) (lf 819749700785061918) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 9372026963314640552008) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 9002947960054632546364) (lf 15772246187) (lf 15772246187)) (lf 3482023)) (node (node (lf 1071961176328683662) (lf 1144008874627416104) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1745107) (lf 1153012773199069192) (lf 1745107) (lf 1745107)) (lf 16846348531) (lf 927833893154439208))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107215270019136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974441) (lf 819747499211669544) (lf 1974441) (lf 1974441)) (node (lf 64327135043605) (lf 7674647250169005228040) (lf 64327135043605) (lf 64327135043605)) (lf 8121131123)) (node (node (lf 900812293645844612) (lf 109964249989192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953559213) (lf 113261241368654) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1098979473678565390) (lf 2056395) (lf 2056395)) (lf 9445881521099733975230)) (node (node (lf 1261056275853262868) (lf 139649520484376) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 5302181895) (lf 1008919578711687246) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 1153014974235623462) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 15503646887) (lf 927836091842150430) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629901) (lf 9371873843126332932172) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429734148749317144652) (lf 1153055657642852412) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408249))) (node (node (node (lf 1089541) (lf 900819985864507427) (lf 1089541) (lf 1089541)) (node (lf 4094058517) (lf 9371846801737359360040) (lf 4094058517) (lf 4094058517)) (node (lf 974919) (lf 1153029265873731592) (lf 974919) (lf 974919)) (lf 8523817079)) (node (node (lf 1207006482449645572) (lf 1144027568137027662) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 140200551866551) (lf 954865387798429750) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 1153011674492731412) (lf 1810637) (lf 1810637)) (lf 3219847)) (node (node (lf 1269909) (lf 12483231768) (lf 1269909) (lf 1269909)) (node (lf 99135754527523827993837576) (lf 7822320312737077985344) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 7674692304856976687146) (lf 7449927719) (lf 7449927719)) (lf 3375437)) (node (node (lf 15637749925) (lf 927843788423544862) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 1144030862041350228) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834702) (lf 1153055660595642472) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 116561320296532) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 1144014372453990454) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 8781289767206029213708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2056315)) (node (node (lf 1006739465) (lf 139651063988344) (lf 1006739465) (lf 1006739465)) (node (lf 12953575609) (lf 8855355989767643299894) (lf 12953575609) (lf 12953575609)) (node (lf 17248821469) (lf 1153051256911921172) (lf 17248821469) (lf 17248821469)) (lf 3522833)) (node (node (lf 10671546511) (lf 1144024264971190296) (lf 10671546511) (lf 10671546511)) (node (lf 8560262142083443769540) (lf 8265096213702441074752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1153035865762168882) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 129205167038635) (lf 7822320294045380313118) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223439) (lf 134152767570003) (lf 6510223439) (lf 6510223439)) (lf 9372026984762366017742) (lf 113262784528408))) (node (node (node (lf 13355835527) (lf 927848738507571264) (lf 13355835527) (lf 13355835527)) (node (lf 105565532897448) (lf 1144019870012129344) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007709) (lf 8707800028486463782924) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 5704458261) (lf 864783491727163416) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115943859833552900) (lf 105565599498304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1098979475154960420) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 1351717) (lf 131949449314328) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 140751448506448) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 1400999) (lf 9372026940224896368670) (lf 1400999) (lf 1400999)) (node (lf 132506252353743) (lf 1152999579059339272) (lf 132506252353743) (lf 132506252353743)) (lf 16175177961) (lf 927848736225869854)))) (node (node (node (node (lf 1335429) (lf 123156846370912) (lf 1335429) (lf 1335429)) (node (lf 16174817449) (lf 918836589839876136) (lf 16174817449) (lf 16174817449)) (node (lf 119311307415701) (lf 1044936277747367944) (lf 119311307415701) (lf 119311307415701)) (lf 8121131093)) (node (node (lf 2885787659) (lf 1008918479804039244) (lf 2885787659) (lf 2885787659)) (node (lf 69823350956087) (lf 116559776251988) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 8560226076996030562318) (lf 1810525) (lf 1810525)) (lf 141304358904033)) (node (node (lf 1269787) (lf 927841584031383576) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 1008922877246570580) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1153024869840420902) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 1384489) (lf 94568604172318) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 8855446073854818779212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1153052359242137662) (lf 130307497500845) (lf 130307497500845)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1008906383028650038) (lf 4630585349) (lf 4630585349)) (node (lf 7852154901) (lf 8265069178910537269288) (lf 7852154901) (lf 7852154901)) (node (lf 1827033) (lf 9002947931467330224136) (lf 1827033) (lf 1827033)) (lf 8523800631)) (node (node (lf 13758472325) (lf 1080980471888609364) (lf 13758472325) (lf 13758472325)) (node (lf 12819292319) (lf 1144016572148334646) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 6936777493816350752788) (lf 778271) (lf 778271)) (lf 3326211)) (node (node (lf 1220749) (lf 927847081589604376) (lf 1220749) (lf 1220749)) (node (lf 128106595147973) (lf 9371846814931498893376) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1153035865225297962) (lf 15638257831) (lf 15638257831)) (lf 3440975)) (node (node (lf 12416524425) (lf 102265185566750) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297806) (lf 1144046255204139120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194347) (lf 3506559))) (node (node (node (lf 13221798021) (lf 123158390063200) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 116560716202068) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 7674593209172499939340) (lf 8120901717) (lf 8120901717)) (lf 17114816755)) (node (node (lf 1225023080049508360) (lf 864777994168942616) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1581241) (lf 954863184614424630) (lf 1581241) (lf 1581241)) (node (lf 9445746397716005191888) (lf 7674593222366639472676) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473689)) (node (node (lf 1581215) (lf 1144026463994478616) (lf 1581215) (lf 1581215)) (node (lf 8560262142083443769480) (lf 8855446067257749012544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 1062952878501363772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490145)) (node (node (lf 12684992683) (lf 7600977379558972555294) (lf 12684992683) (lf 12684992683)) (node (lf 62128917192781) (lf 1044951124778221630) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489) (lf 139648916504600))) (node (node (node (lf 1122313) (lf 1080969474624847936) (lf 1122313) (lf 1122313)) (node (lf 138001260109995) (lf 1008916279237279816) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1153051256375050252) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 954855485616750616) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 954873084648259656) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1153024869706203172) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 8855392028460266979400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 140753864425588) (lf 16846266603) (lf 16846266603)) (lf 3342701)) (node (node (lf 1564839) (lf 864785697729937448) (lf 1564839) (lf 1564839)) (node (lf 132506252353737) (lf 828752500516749320) (lf 132506252353737) (lf 132506252353737)) (lf 17248952553) (lf 1080971123556745246)))) (node (node (node (node (lf 1335431) (lf 11543707715) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 1080966176425508904) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 140749837500424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 958549)) (node (node (lf 11476770955) (lf 112163273244748) (lf 11476770955) (lf 11476770955)) (node (lf 1432213954964668446) (lf 1144037462198173792) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 6241820749) (lf 1153035863346249742) (lf 6241820749) (lf 6241820749)) (lf 141304291786944)) (node (node (lf 1269907) (lf 1144014369366392856) (lf 1269907) (lf 1269907)) (node (lf 40136939708425) (lf 1080987068354396256) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1153035864956862502) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 57727112224777) (lf 7379517371482252951582) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 954876378753957966) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 1153055658179723332) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 105565599850560) (lf 2483200005) (lf 2483200005)) (node (lf 7852040213) (lf 102266796605494) (lf 7852040213) (lf 7852040213)) (node (lf 1728711) (lf 1153049057083326472) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 2080497671) (lf 123156242038880) (lf 2080497671) (lf 2080497671)) (node (lf 9371810785588751548574) (lf 8855301946572114755638) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 1098979474081218580) (lf 1826975) (lf 1826975)) (lf 3178765)) (node (node (lf 12684796045) (lf 105561169854488) (lf 12684796045) (lf 12684796045)) (node (lf 119311039013061) (lf 8855355995265201438784) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 1153055656434892842) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 1400875) (lf 7600923336363444011038) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 140751649472524) (lf 44535523156041) (lf 44535523156041)) (lf 17114734831) (lf 92369915805720))) (node (node (node (lf 2617319431) (lf 12483584120) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 139650460385406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1098979473544347660) (lf 6510288921) (lf 6510288921)) (lf 16846250171)) (node (node (lf 10134659219) (lf 954849988058529816) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 1080963974181027894) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153014974101405732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 303139) (lf 113257751363608) (lf 303139) (lf 303139)) (node (lf 7181295691) (lf 1144019866925072448) (lf 7181295691) (lf 7181295691)) (node (lf 128108474212521) (lf 1044939579503476798) (lf 128108474212521) (lf 128108474212521)) (lf 3228003)) (node (node (lf 12684992677) (lf 9371864810638310735902) (lf 12684992677) (lf 12684992677)) (node (lf 6510223433) (lf 140752455336016) (lf 6510223433) (lf 6510223433)) (lf 1657386792527921232) (lf 102265184870430))) (node (node (node (lf 4899151881) (lf 1144019869408149568) (lf 4899151881) (lf 4899151881)) (node (lf 9224227824150619963546) (lf 927853684967718988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056413) (lf 828752500919402510) (lf 2056413) (lf 2056413)) (lf 141304358985967)) (node (node (lf 10671546515) (lf 12483657752) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172896167502018) (lf 1144024268998164552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 8707800041680603316260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867)) (node (node (lf 10847144912192706764834) (lf 7600815249972386922526) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886871749) (lf 1008916275747618888) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1153029269363392572) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 1958079) (lf 1008900885806055464) (lf 1958079) (lf 1958079)) (node (lf 1080987069898670280) (lf 828753600028393480) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577896691) (lf 1144021518340046878)))) (node (node (node (node (lf 1597579) (lf 139649520484419) (lf 1597579) (lf 1597579)) (node (lf 1089973376620322978) (lf 7600923341861002149928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729159) (lf 1153024867827154952) (lf 729159) (lf 729159)) (lf 134706416615636)) (node (node (lf 7453250302387237781643) (lf 1008919579315667022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 140200686117047) (lf 864793395250855990) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 6567779561946705330196) (lf 15101305037) (lf 15101305037)) (lf 141303352131776)) (node (node (lf 10671579275) (lf 113262180548632) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 1144046259230720112) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1153051258119880742) (lf 16443547813) (lf 16443547813)) (lf 3408201)) (node (node (lf 15637749927) (lf 819742001653530654) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 1008922872817385556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 1153051260938453072) (lf 62129856929871) (lf 62129856929871)) (lf 3473789))) (node (node (node (lf 10000343173) (lf 112162669617228) (lf 10000343173) (lf 10000343173)) (node (lf 11437260579116744491030) (lf 954863188104085558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826967) (lf 6124958620587021942796) (lf 1826967) (lf 1826967)) (lf 1693419988264583272)) (node (node (lf 10671480967) (lf 131954482544752) (lf 10671480967) (lf 10671480967)) (node (lf 175926223028284) (lf 8855337975369133785142) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 1153025968144105492) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375377)) (node (node (lf 10551960982613777399830) (lf 954873077803057176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595131529) (lf 8265069192104676802624) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 9002857882564526833714) (lf 66527500755017) (lf 66527500755017)) (lf 3539285)) (node (node (lf 1342130965958639626) (lf 864777997927317534) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412361) (lf 140751649669156) (lf 53331750412361) (lf 53331750412361)) (lf 140203773452495) (lf 12482797592))) (node (node (node (lf 11208302727) (lf 900825489529700416) (lf 11208302727) (lf 11208302727)) (node (lf 105565532897448) (lf 954868685662224448) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 7674701295563557027852) (lf 15101272277) (lf 15101272277)) (lf 1711434936395595836)) (node (node (lf 1220629) (lf 1144001175226662936) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 927847088837476416) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1153019372147982372) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 1351843) (lf 116556286296088) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 918844283200045128) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 140750643200068) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211625)) (node (node (lf 15906349229) (lf 954849990474891294) (lf 15906349229) (lf 15906349229)) (node (lf 123709085573325) (lf 7674476113383164837896) (lf 123709085573325) (lf 123709085573325)) (lf 16175194349) (lf 864780749256523806))) (node (node (node (lf 110512261111943) (lf 1008916278633300040) (lf 110512261111943) (lf 110512261111943)) (node (lf 532541) (lf 112161729740876) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 7674611224670521081870) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 12282159239) (lf 116559775957016) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172895966150788) (lf 1080976073238118476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 8781695104366632828964) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 12282306727) (lf 102266125402142) (lf 12282306727) (lf 12282306727)) (node (lf 114912724033677) (lf 1144024264971583560) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1153035866433257532) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 1417385) (lf 837769597523771432) (lf 1417385) (lf 1417385)) (node (lf 1728707) (lf 828755799051681800) (lf 1728707) (lf 1728707)) (lf 16577880243) (lf 1080971124227833896))))) (node (node (node (node (node (lf 1106053) (lf 112163273670732) (lf 1106053) (lf 1106053)) (node (lf 1974465) (lf 9371765736944066543656) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632900) (lf 846777894142705672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958579)) (node (node (lf 109962438189190) (lf 1144024264971190307) (lf 109962438189190) (lf 109962438189190)) (node (lf 105565801365676) (lf 1144027566593523790) (lf 105565801365676) (lf 105565801365676)) (node (lf 1663131) (lf 140749837549582) (lf 1663131) (lf 1663131)) (lf 9445881521099197104318)) (node (node (lf 10330573011789929414664) (lf 102266795638808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 1080977172749746254) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1153019372282200102) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 15503515783) (lf 954857689606422558) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132676) (lf 8265096220299510841420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1153035866567475262) (lf 130307900154029) (lf 130307900154029)) (lf 3424633))) (node (node (node (lf 872488965) (lf 900819985864613942) (lf 872488965) (lf 872488965)) (node (lf 7852236851) (lf 7600977385056530694184) (lf 7852236851) (lf 7852236851)) (node (lf 581655) (lf 8560226073697495678984) (lf 581655) (lf 581655)) (lf 8121147495)) (node (node (lf 11610988683) (lf 1008922877850550356) (lf 11610988683) (lf 11610988683)) (node (lf 12819325087) (lf 1008908583326974006) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 1153012774004375572) (lf 794719) (lf 794719)) (lf 3227907)) (node (node (lf 1269901) (lf 139650460008472) (lf 1269901) (lf 1269901)) (node (lf 99135754527527676485877768) (lf 8265042170506912530496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1153024870108856362) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 101716168319113) (lf 954865386187816990) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 1080987063925211232) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584177088541573222) (lf 1153052362329145452) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 123157785346083) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 105565599924288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1153002877862707212) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 5435940877) (lf 756691601501437976) (lf 5435940877) (lf 5435940877)) (node (lf 12953559225) (lf 9371864823832450269238) (lf 12953559225) (lf 12953559225)) (node (lf 15101272273) (lf 1153055654958497812) (lf 15101272273) (lf 15101272273)) (lf 3375385)) (node (node (lf 12819095703) (lf 954875276826345496) (lf 12819095703) (lf 12819095703)) (node (lf 7969930299079227113608) (lf 8855392024062220468288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 1153051258925187122) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 12550758539) (lf 8855337962174994251806) (lf 12550758539) (lf 12550758539)) (node (lf 7583965263) (lf 17181597880) (lf 7583965263) (lf 7583965263)) (lf 1974385) (lf 123158389325848))) (node (node (node (lf 11208417415) (lf 954870336271843392) (lf 11208417415) (lf 11208417415)) (node (lf 12886417576) (lf 918844286689706056) (lf 12886417576) (lf 12886417576)) (node (lf 761883) (lf 8781587004781436207116) (lf 761883) (lf 761883)) (lf 69826975227967)) (node (node (lf 14295408787) (lf 900812289282998296) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 1144019870951653440) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 140749837729828) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 10773348921001831055364) (lf 1144046255204073496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 927851482454802504) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 140753059119208) (lf 7315742763) (lf 7315742763)) (lf 3195245)) (node (node (lf 1564843) (lf 1144001175227400222) (lf 1564843) (lf 1564843)) (node (lf 123709085556937) (lf 828743704423596040) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347153) (lf 954870333990141982)))) (node (node (node (node (lf 1597573) (lf 123158389948512) (lf 1597573) (lf 1597573)) (node (lf 131954281644200) (lf 927843789094633512) (lf 131954281644200) (lf 131954281644200)) (node (lf 134704738771093) (lf 1062950676256882696) (lf 134704738771093) (lf 134704738771093)) (lf 991349)) (node (node (lf 2885804043) (lf 1080976068271767587) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956063) (lf 1144030865128407124) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 8707800029585975410702) (lf 6510321749) (lf 6510321749)) (lf 141304358904001)) (node (node (lf 2080595987) (lf 1008906378532012056) (lf 2080595987) (lf 2080595987)) (node (lf 13893165191) (lf 1080980471284629588) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1153025969352065062) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 22542605918217) (lf 1144008873956327454) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 1153055657777070142) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 4093943829) (lf 927833890268758056) (lf 4093943829) (lf 4093943829)) (node (lf 1777863) (lf 1153035862943596552) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 13758734477) (lf 116561319755860) (lf 13758734477) (lf 13758734477)) (node (lf 17114325175) (lf 7379562420672666271798) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 9002812830075578630164) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 1548437) (lf 954868679756480536) (lf 1548437) (lf 1548437)) (node (lf 110514274869385) (lf 7600977398250670227520) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1153049059365027882) (lf 16577847527) (lf 16577847527)) (lf 3457359)) (node (node (lf 15637881001) (lf 1144016570537721886) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125265038) (lf 950373879711924232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 131953878917232) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107859607) (lf 123157785968736) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1153012773467504652) (lf 5973385241) (lf 5973385241)) (lf 17114816747)) (node (node (lf 149538950201356) (lf 900806791724777496) (lf 149538950201356) (lf 149538950201356)) (node (lf 17248559289) (lf 9371900852629469298742) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 8781397866791225835556) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 1843359) (lf 954876376337989656) (lf 1843359) (lf 1843359)) (node (lf 8560262142083443753096) (lf 1008911877701107776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1098981675520393276) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 11611234445) (lf 7822338308443889827870) (lf 11611234445) (lf 11611234445)) (node (lf 6510223437) (lf 1062965523287736382) (lf 6510223437) (lf 6510223437)) (lf 62129722695761) (lf 756694358199435294))) (node (node (node (lf 1677795335) (lf 1080971125838446656) (lf 1677795335) (lf 1677795335)) (node (lf 7010609527555859234970) (lf 1080973873275338824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007643) (lf 1153052355886694412) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 2080579607) (lf 92367030124568) (lf 2080579607) (lf 2080579607)) (node (lf 117111478853765) (lf 1008916280176803912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1153025969217847332) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 1026913085091496068) (lf 837761900271173662) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344237589254090412032012) (lf 954873080219074632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1153025970828460092) (lf 15906726091) (lf 15906726091)) (lf 3162479)) (node (node (lf 1368207) (lf 900814494748966952) (lf 1368207) (lf 1368207)) (node (lf 1008921229322191048) (lf 7674584199774221926408) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16175145169) (lf 89620801847326)))) (node (node (node (node (lf 1597575) (lf 13087637624) (lf 1597575) (lf 1597575)) (node (lf 133602945163411) (lf 102265856655400) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834406036) (lf 7231970428395444469768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134706416615636)) (node (node (lf 13624254603) (lf 1144026466477916236) (lf 13624254603) (lf 13624254603)) (node (lf 106115691405495) (lf 131952939040880) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 1153049057485979662) (lf 761941) (lf 761941)) (lf 141304291655872)) (node (node (lf 1269899) (lf 105565599039512) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 123157785542752) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8707908129171172032550) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 11342766245) (lf 7527091324072197799966) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 8855446074954330406990) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 8781695128555888640080) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 109963646361672) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460931465236) (lf 864791195556511798) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 2023635) (lf 1153051256106614792) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 5301854223) (lf 123158389522528) (lf 5301854223) (lf 5301854223)) (node (lf 1581121) (lf 864791192066850870) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140749837598740) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 990895282450497676) (lf 1144019866924613656) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 128107132035269) (lf 918839885153534016) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 846777896961278002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)) (node (node (lf 163830118498314) (lf 7822284265248361283614) (lf 163830118498314) (lf 163830118498314)) (node (lf 53331750412365) (lf 140751649488910) (lf 53331750412365) (lf 53331750412365)) (lf 16175194319) (lf 13087637528))) (node (node (node (lf 2617368583) (lf 12483231811) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 900825490133680192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 140749837533196) (lf 8120901705) (lf 8120901705)) (lf 1144052310303654074)) (node (node (lf 12013707411) (lf 1008893184392282136) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 9372026953419035902006) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 828760198977306660) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 319523) (lf 1144027563506122776) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 7600977402648716738632) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 1062953978012991550) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 11611185293) (lf 7822347315643144585246) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 140753327775852) (lf 7583965257) (lf 7583965257)) (lf 132507192107241) (lf 102265521422366))) (node (node (node (lf 4899282953) (lf 1144021520621748288) (lf 4899282953) (lf 4899282953)) (node (lf 9224218816401005428890) (lf 954875282731991116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810587) (lf 7674584203072756809742) (lf 1810587) (lf 1810587)) (lf 141304358985919)) (node (node (lf 12282159251) (lf 105564659515416) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 927853685907243084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8781587017975575740452) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 10847144904496058220550) (lf 756691606870229022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 9371954905720602493000) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8560226102284798001212) (lf 16040943787) (lf 16040943787)) (lf 3441009)) (node (node (lf 1958031) (lf 1080958479844114472) (lf 1958031) (lf 1958031)) (node (lf 1080987069898653896) (lf 7674593206973476683784) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16846332147) (lf 900827139132686376)))) (node (node (node (node (lf 1335443) (lf 139651064365182) (lf 1335443) (lf 1335443)) (node (lf 1089971177395601554) (lf 9371810772940340330536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 7674701293364533772296) (lf 974937) (lf 974937)) (lf 16443539668)) (node (node (lf 1155085) (lf 1080977167783411747) (lf 1155085) (lf 1155085)) (node (lf 17114341567) (lf 900822192269885494) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 828752501322055700) (lf 1843421) (lf 1843421)) (lf 3162371)) (node (node (lf 12550660251) (lf 116560715481112) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877828) (lf 139650460008568) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1153055656166457382) (lf 15369543845) (lf 15369543845)) (lf 3424585)) (node (node (lf 128105521160359) (lf 864793393640243230) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 9371954912317672259668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856897103) (lf 1153052360450097232) (lf 62129856897103) (lf 62129856897103)) (lf 3506557))) (node (node (node (lf 11074084997) (lf 112162668904515) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 1008906383632629814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 6272532573176966791180) (lf 2023623) (lf 2023623)) (lf 1693419988264583256)) (node (node (lf 13892706439) (lf 1144046257687216240) (lf 13892706439) (lf 13892706439)) (node (lf 21475369022) (lf 9371846809433940754486) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 8707800032884510294036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440913)) (node (node (lf 10551960982613777399822) (lf 1008916274136809496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668971721) (lf 8855365002464456196160) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 1153024870645727282) (lf 66528037642341) (lf 66528037642341)) (lf 3359063)) (node (node (lf 1342130965958639626) (lf 9371810767442782191646) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434569) (lf 140752454975524) (lf 62127843434569) (lf 62127843434569)) (lf 17114718439) (lf 13087752216))) (node (node (node (lf 13355786375) (lf 900827140743299136) (lf 13355786375) (lf 13355786375)) (node (lf 105565532897448) (lf 1008911881190768704) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 1153025967607234572) (lf 14564368585) (lf 14564368585)) (lf 1711434936395464764)) (node (node (lf 46730922074131) (lf 94569274605592) (lf 46730922074131) (lf 46730922074131)) (node (lf 46734412161093) (lf 954868686601748544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 846777896021753892) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1368227) (lf 1144030862041055256) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 9371864833728054919240) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1044949475108126800) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3228009)) (node (node (lf 15906218125) (lf 9371900839435329765406) (lf 15906218125) (lf 15906218125)) (node (lf 132505178595533) (lf 1152998479547695112) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449) (lf 878307491057238046))) (node (node (node (lf 110512261111941) (lf 1008916280780783688) (lf 110512261111941) (lf 110512261111941)) (node (lf 106115557187757) (lf 954876382243618894) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 1153014972625010702) (lf 1728715) (lf 1728715)) (lf 140204578889967)) (node (node (lf 819742003734659206) (lf 123156845821976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 112162669264972) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1153049058962374692) (lf 7047258149) (lf 7047258149)) (lf 3244351)) (node (node (lf 127005875314855) (lf 864785697058848798) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323533) (lf 7822347340931912024140) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194667) (lf 1153049060572987452) (lf 7584194667) (lf 7584194667)) (lf 3539313)) (node (node (lf 1581229) (lf 7084369471799921393704) (lf 1581229) (lf 1581229)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (lf 16846315699) (lf 107213658980392))))))
set_option maxRecDepth 524288 in
private def p25690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x308c5ee8039070a1ad2378c7430e2d1ad62f98bef02aa029435a87910dde38ec60c8269036e2ffa1c2c08d01162ffc0f48be2837309fc1c281dd03a2077c13a8bff17ba1bc40dc4e3b82c617cc5f782311c76087a378c5f317de00c437987810dc2386461381af183208640b1821f0bf21bc46164e3d9c5a1b720dcc5f317de05540fa8e3d037138662f98bef09fe055470c4e458be62fbc0aa820f031a06bc61381b709fe1bcc6fc81669c33059c7228e56870b08640b1821f09b613a470c859286f30de41c2848a843317cc06b8b650be62fbc06b8be9006a09fc10c815509ee09a41638bff046a30b47288c291c02396637987810dc2059c0c6825e9caf06445fb4e518a2a186213fc27f0d430b3c617427f8be62fbc0aa827f047209145fb8e511caa309c27f85230322059c35086dc9cab06bc1334e53825e2fa2728c1630be62fbc01a803117d22f7406b81351bfa3064727c2311859391e2f68c2e82eb17cc5f78155175e2ec417d8ddd184e148c0c881749c5706e40db84d1000605ea60fc30b00451bc627184db0ab6179432c8c288d4b15a46d8427f82c617cc5f7821d043617e406b8c2d046a2fa20dac2351859067e04685f317de05540db819f17ee1bc435286e90dba06d42f98bef0062027c60f827f1852078c2828dad031a302c16382669c4f06341334e218a1e387a267c5c70ab509fe2f98bef02aa09fc61685151c4236b42678175047638aa710c5150be62fbc5d78bb1031a06446058c270bca077460c8b650ab6158411184e309ce14ac2948c051b5e18741238df788be111213fc5f31c9e2fba0cfc6dd036a17cc5f78031013e057c7238c270a5a067c60284f71b5a06347108c231bee30a47138c2d046208d46058c1917d2091406b821b04fe097a713c50d1c3d37de16a85f317de1b740188dad031a1c446fb836b1c4e171c1708c2d0626143c2ae4e218be638840f18c0b048a0b1c12f4e218be62fbc7108c2d1c9f08c40ee8c189c9b175c2ae4e218a22387a27bc5f317de13dc2848e20833f391c613852d0e2217cc5f782290456302c5f48c2d033e143c2af83131c9a308c208861e9c9b17cc5f7803105aa142c17184030c3d391e3b286dd0be62fbc01884ff1b5a06346058e4503ba0b1c6148e470b9207c46154e478ace16146fb83631846391c6028e4b848a097a724c0690315391e2f98bef045208ac5f48c2d1bb7012c6ed4e4582be17cc5f78c1916ca088c1188c05185a09142fc8dae8ebf1e043af4121824604840114e43826a2fa2720c7a50f0538fe37986a91be938f62b48c2a8d3f1a7c00246a38d46001271dc5f9185938e63c0876885fb0b5c1c182fc8a0f0b54283840505c938de1c0837509151b4608486b18d621b4271ac485071905be0ae851302dd38ce28c8e3182ba05ba717c2d705f937de2b381591bed1db606b8dfc8d5f1abc3b64e2d8f221b9a715ce1f180937de046836b1bee06f2714c15d009a147c0b74e278a020b54019836b0c2a0b92375c7650b091aa635486ea8eb3135435787589c4b163c711c56d0ade122a710cc2d1c3f17e430c4e018ace06e22f9ce010be6302a70ec6e91c371e4c378417182ba05c270cc5e9185d385e102820713d9385670786b49c270b5c026851f05f138460ab81748d431a84373817482d70574289816a9c1f1e443774391825a2f721c5c39108e60e2a706cdd9026d382e052876b0d731d0c35c4e0988be381e25184169c0b1adc701c7810e2938060eb8bdd03b230a40ea8c1903962ffc700815d03fa05bc28e865918593806046856702b200940268c2306d6029435a86a10dde06f26fec5f9044117ce0d0815d1bf6308c6fe816b00922fa40228bdd004a002c16a815d09b613dc28985190a3a309c6148c2d06d6101417287110e2a1a8435486e70ea61adc2f98bff1bff023405245f383d607a40f28c2b17c62fdc2b2852100ae055c26a817b0be608e410f8c049bfb06840b4c15d02d137ee0ae804d0a3e05b26fcc7810dc11d56354875509a937de2c285998dde1e443b245958b2a13642cc4df582b2015c0bb4df38d7a37c63d286d29bdf17e430e4b6597de30641178be896af37bc5ab8b5b07762d925abc3d1078e2d5a6f7c3d707960f045c14dab9b5636926f6c0550a4605da6d5cda90b9236aa6f5c559034a14340f14de98136122a6f3c6250c82379615f87870f121c1a6f1c4af0992131c34184850751158e3bd87208ac3158c26b85609bc312bc1fd845d0889377e25783dd06ae0eaa6e4c4b11b9133260ab815502b233226eec33b065a11122fdc445091617ec27a864f0c710d3e32a865309e904766de814b023a008a1a4c34f085e0d226edc2d70822146c17e467b82ba147c0b845758cf61a6a2b9c5750ae6122a6ecc115022e008a6ebc7471bab1e6439a4dd38f321d1a6e8c35f0761373e15382b315e9108e21484230cd53736258830706ae0f6c1d54dcb895e0f846e4c307075d371e18384af07c20eaa6e2c6510d0d370e25783e7093a13326e0c4b30c6a194434581f904e909c608486d30f4a1b1a137c271091209ba6dfc5210ad216a26dec0f50236052a6ddc50f0ab136e622d863e9b6f129c224848f097936d6079813c9b67129c1ec8455098112e624884a7079e025e22a84b88127024c04b848a9b6305640dc4daf81ae087a6d6c15502cd) (q (ReplayFast.packedGroup 6 0x47c0a54edf8a8a0c9a76dc63509663b6a76ec35709153b6e1528eda9da7191c76949f193e227aa769c60f13dd27c64f489f10c6a12cc7698edb870a19443458ed78b6a1a724f8c9eb13f227ec3128ed313ea27b422984a713d2046476b828f12d612d407d814b018227c41e284c11db31d343a7878d1d453b5e4fc862508a6394a756cead0c7d3b562298db70c221c5a769c9eb054227a2729c4a70926191c7294ed18da61e8c09e846f0cd53b3e135863e84ab1e643c2425384a6110c12a4e959d2a18ea766c3f90c1a102a765c2a507093b1e09e86e1057d3b062e4865a9d6737543c24bb18c2218fa4f9c62517fd27be253845309262ec24f4ceb313f227a43148ec712d612b4079815113ea237c22984931d8212f43a687490e9e1e243c686cb0c7e0424301860d00ea27cc4f78e0987f63822760c9e913f2116c31480dd1d823b26082826b1b713b1e0a68eb29d8b0fe416f84069c83390412046fd8f4a1bf2761c7850c7d3b0630789f89d7f16ec75c4e419c821bf275dce4f0f051cfe3d2873f08553ae6317863309e93ace4f489ed1d66053c132896b05163ae44fd89eb1d763af6346820e9d770aa46ad4eb993d227b475bc6471d6b09f473d4eb393d227e43148eb193ea129c22988df092612f43a6874f0f1a3abe3078db89d5b08cc0824e0787f6381a755c46f1c8d3aa625783ed08c21332386c70f0e193a9e3d5872f8ef61cba752c07502113a8e307863e9d4316cc18383570751394e3358e5309793a7e22b8e9d8a8a1902722c34f1c893a6e1ff848a9c8b0a841398275042a391274cc52d0ab93a5e03a82189d2b10941934e93893a0fac2664e9180ea040a747c45107aa12ea36dc70f0db53a361188cdc9d170414744c7491d0f1e243654e858b0636a2741c49f1ced1b9e373813c9d031e643cb86609cff08441394e7d8e061c2c3d2874f0da61d3409e8467097939ee1468e3b1c91397e72f86d29cf3193c32684f4882f0fec25084169cef0fec20b4e7585ce104a739c50d0b2139c61fd84129cdf1d3c3a64e6d81ae086a044c30b0889021e0438007011139ae32882869cd3170c236839d13e13936293850d1c99399e25980b713e20aa42e1868a9ccb16ec2df84f49cc70fe4072840a9cc316d43414c2b84fa30aa72fc7a50e892fa622783f917d1397615d874d0e9e1c2a72dc27d0d4139661fc844f01de039408286c70d921e943cc86d30e6a04f4233840a97ef2fdc39a4e578c8e36dc7238e538e8a393e3d287a29c9312ac316828d0cd5391e255862d052219aa722c1c909e9390e3358e3b8f461e9438182ba9c570c1c1a64baf975e197a70cc7990f2d374e22783f9092e03945f44c23889e0fe424780e5184530b639d874f0f3e197a38ec7350f321c72615c65f175e36da39bc7890e6d30a61fc84491847102c6eb8db697ff12ac32386a10cd61e5c5fbc7990f4d2fa6205810517c71cd43cc86c897bb0aa43424bb18cbe12f45d7cdd30f2d2d9605b80d08db31d3c36c476d897a1c5e31f86ef8e9a1d3c3c646e785761b8636987a50e051a86323865e82cf00e40b3453388be128c20a44f789420b9c20a440f88b604221c8c5350a6611121c2c651058f18d4342427f82be14d4724426b8f1a09a63a786ce848714342ad42198486086460c4243826a30142f9822317dd086609a8c050be62fbc1148e52826b04d460541bd89d216420ddc1630ed906e62b48174836b0184222419f885e10c46f14175811e06ea09ac6a1026a17cc5b281b9048a2fdc12182390be62fbc0aa8175036a07440ef8bff17ba09a43c8819e836b2ec45d7827f026a05d40da8c23037a2ffc0dc824517ee08e42f98bef02aa09a43c886dd04d6386410c426b8be60b1c5f741bd8a2e09ac13685711c6e165a0dac175026a06e41228bf704fe085411c85f317de055416e850b007206f45ff81b50dba1e44134c6e70dde38aa0dacc190be62fbc0aa81671c3208c40c68c27185a179428681b4837b06e41228bf7047217cc5f780390a1605540f581e918562f8c292805702f61b9c3c886dd037905d609a8c19037209145fb827f04260924123823902c617cc5f78155185209a436e87910dce1bbc0968e2b17ba2ffc1c2817518460e2c1b5827d14b105d611c82d70722071c0ba4391983217cc5f784111c9d0e162f98bef02aa06e411c8c2904d21b743c886ef048a2fdc3738e2b17fe070413f41758be62fbc0aa804b004601440ba817b0a22148c61342698be62fbc13482c780620e42134c5f317de14140aa81bd9c4e059a0dac61d0ab61584207852b068d04d60dc824517ee090c13f82150be62fbc0aa84f704d20b1c5ff81b51852380437987810dc206f45ee81350be62fbc0aa8be9006a059c0c882199caa309a0dec5f317de05545fb8e010de61e0437086ef0f220b1c018808d033e059c0c88c271c8e39120dac2c70be62fbc0aa81dd036a04d45ee8031070a06dc37987810dc2059c0c88c270bca39120dac5f317de2fa472881b4837306e461485f317de086438b8c2d0a1209fc0aa8e4317ba00c471d8c1904d20b1c5ff8567011a39640de4e3b843238ea721c2190e2e30b42f98bef1c7608d47218c188d6b383c36e41b984fe1ad408c81b88e2f058c2fc821e8d6b08641bcc1630bfe087a0dcc21904fe17cc5f78baf176206e41b18e3706f2) (ReplayFast.packedGroup 6 0x36b2798c48f0c1a12ec6eb840a9e5f03d406d4f2d8b422992355c6ab0d593cae28882f89e5314e42a2834914ad3c9e5f181029e333c6431d4f1194c229642ca8583197d3a3e3a98e8f1e220b74301841a9e4b18346e24efd9dfa042233dc04d0cf53bf67438efc9e471bbc2604f19884a0c7a788c5450c853bf63a484c09dc337c43a284c09d1f3bc43a98545063e10943204e7d86a60e62736cdc5146d39662be838c84a705f41294e018712039c1ad80229bdb039447b4deb807a010420a4dc181fa30ae02f84449853126c26647998afa196a3c9c0f700451e4625082e71ba20e2c1c4851506b216423c4cdeb0ac11e1e2548f108f03124c61544a7894e39f208ec4b502391dee2478c288ee712b472c476f854237023b3c2331df91d8e2538e8e82cf142c0b3417582ae05d23a7c1931bd919ae0ac8e00827f12b409f417382ae05ca260c4a7098105de0ab817682f7055c0bd41b782b206da0dfc159037d0b8616a82e085c70b5417142e585aa0b921cdc4a90735102e1fc840a880f0fe420344bf894e12fa255c4ab0cd504ee256813a828312b40a0466d895619b2334c4ab0cd119c62558670874312a41d0439f89520e7a1ccc4a907310e76254839c88571d3c21546c38e9e1b0a391c74f0e451a9e3c086a68d471e4c35147138f261c4a36fc7930dbd1d5e3c987668d831dec36047538f121e1a393c7990e4d1be63cc86f88e031c043b947438e021d8a38cc7010e311ace3a186b289ab1e4426a469f8f221a7a3a0c7910edd13563a984d48d5b1d5c26a442b8e8210aa002c6ad00091a9e353800482f3055c0bc4e678a1e186209ec4ad027937f622a84bb894e12ea6f1c5f901b2091c10f4dd188be1284733466f895619ba6e2c6291b71370e0b18e6c8a670fec2994507806e141a0dcc159037136f60b18dfc980b12cc6e24bef8962374217ac2d705e90bee16b82fa8c030ffc30040db8802036a0b6c15d02d9062e0af818a899b12bc266441b87f6106a20ac3fb082910661fd841886c30b6c1b042f785ae0bda17cc2d705f10eae25883aa875b12c41d643a989620ea21d7c4b1075d0ec625883b08d1712cc345468389661a0a343c4b30d0d17ce2f98bee826b04d4602422182c6088210fc163043d086e0b1821a843b058c10e4daf82c636ba342c4b30d091a2625986888f4b0a8c770472988c2370a367c4b51b7912f625e88f7070a298c79180731e32021c36780731e32295c24f84af029e25fc07787290f4a133461786210c4a10bc1e08a651bc6296a367c0731e32295c2a5845b0d1a299431286cf0c813c6622d849f1d521a343078a651e3218947674f2394c60e14530854711ee01cc22d8f210d9f1e343a786cf1e33053c78c81089e43183c3214f1f81f63c76156814b896a052a758c57d05ba027c1b58eb114b13c6e2478be89e3303bc4bf4f1781de3c5607281048e7712cc39d4f1386121112788c13b08da0e6a787c01301d53c36078809788aa129c0848e89012d3c2622a86d11b6d1d361ab838c8da31b443a846cb8076020225ec8f714c6297c249860f070a115425384bd0e9a1d243a787890f1a1b2c7844f0b89c6156a784c63f08523a82765c0e51d950c962a583249e0f12c418384449dfb08d466f4e438c8e299271cc2dd068d1c5671c87148e3f390c38f4e938e1e1e7a5eec4af1d251c86289855c882712cc3288bdc864b0fec03c845b1dfa10a421281090d9a1b3c3bd874f0e421e34192864305ba180c2094f058ef6109439083268e6b1cd421487990d92041a781c4a709793c06314863e9dff095432f4efd87f6116c2a587a50c82109c3c5878d0ef61d3c39086cf064a040416e80dd08291e9622d80790a961e8e084826b0c811e5e312864709560fe4226860d0c761e0c3c287a50f321e8c39a87970cd2101c32d85a105ba15f42c18a5b14b20d5c77dc49d07ba0e1a77cc4ad01de04f277bc0dd02013bd674381089de7037473b4ef18f121c7a777ce8902013bb612e8d509dd711640844ee9883e27c2773c7a509561e8c3354e6189663982772c4010889378e2d98de29dc718d4259859b055e1a2a768c6290c810b1e25a82b1058d10261fc84089ceb39d41604ecb8c222fa2763c4ad1d8d3b2618083269c871e243bb4729876612b475483e507d6390c52b8a5b14b21c6c05b830106a61e943944e439d520f9452b8e4314b51aae00287430d553af607781049d4301cc0844db5895a0a446da4bf989663b2a39dc3b3078a0f3c52d8ea114b11c3e3a7873a8d8b1c3c3624bf198662fc40c88bf88e531ca41cd410b8f4a1ca2080c10b08420402758c3e9071539d60828e699d0e1c1a733c3fb1ce913de1fd84f69c87152c22b807706020f0419349fb8ea227ae38682c08ef31dec3bc46e7895a1b9a369c63f04ab09543cb43858da605441c289ea93d3170c6e548df9c321c121c2c9e911be27ec36984af054a3af41c249f9854a047c6e08ee091bf1b4c0a888de93db183c4b5c45b1d91237e4fc89ed0c4a12ac369814f12d6237c14780ef1da21e944fbc703057d27d6759863e93e312ac72146d393d63ac44fd89e90c6a12cc4f8829d0ca21a2c2cd83850d1e27dc4fa89f908a6129c24984bd0e8a1e9439486d3029a25ac46f80ef1cce0f64734813a9d6327e43128eb08edb114c25384930c1e1db2770c4b501f6))) (q (q (ReplayFast.packedGroup 6 0x29921d3c119148d022652d897f016e32645eb848b0132030c1d380891b4e18d47964a5f8e5e1b5a044c061011117ce22a85f294bb298407b8ded07e629642ca83f70d3a297c47b845501ee0ecc721845f14c617cc52e4e4394be160c5eb88f708aa03dc1d9849309761d243a987471c32054c5318e6d0c1e3714783865b146e18d47214f1d846234026f6c0f71bda0fd407b83b302a6297c47b8455092612ec52b807501821d2474381131ea23d5c78e8a369bdb297c47b845501ee0ecc24984bb0e923a1c3a98ded14ba117c27b8dd101ba180c5318f29820a3c86214863e9bdb297c47b845501ee0ecc6f68f3114c53c462d0866897c72f8c0804ed186b213d2755c46b0cd1391e23784aa9c2f024c0584dcd8d8e36ee6f88e4f1d5636d26cdc61101ca25aa614c45d18511d5e2b284f90a9e16143ab875c9a871cbc1ce40f78f2e03da402c647100718943344797897a063470b47918ea618fa38ece471d7637120bfcf5104d63b4209ac11f029503de5308135095e23dc24f871d14ba0fec22e8c2914c61a5422d860f01ee295c03a83d704323bcc51b86351b7503de09a871d14ba1174530879114b20f4438e8a5d026a11743c88a59093229842c1859514c6183c614869507f623dc0a7897f01de127c25784bd100620143cb80b31b92371451b86351a86370403f8dd901ee14cc07380230132291c328848a81ef01fc22e83fb095e18d46e082ed067a0cbc6f080f7004602642458e790cea05fc29b4d4394c6183c47b859514c229642c18d9b08b6350c7948f209a87298452c85830b2a0bb41778ddb1e2218640b885f919ea08a46a14dc98f061e146f88e19027611bc32d47918f2204b427b4dbb9b823d6238ec13514c21c741eb83d1078e295c52c8a5b0e520d5c1838f4d07511c762018135029e2984531860d0e3a29642ca85830c36366a3cbcc8f016e296c2e18dc88e3b298c306849711ee113c201897f093e29846e68a5700ea151410c879714ca1c7416e8ee31b760164061808306ae398e01d83889b7729845318a570a8a398c6498c8d0a1e36ec27186169cc702dc52d83571c73170c1d6471d86521c742034dcd94c6183424b88f7089e03bc39486951b9a38e40368ef3146e3d547314ee381523d9271cc0b308c21834530849711ee113c07784bd1006201471c8a371eaa101c16e8349068e3ca42aa855305fe0c1c7908e7914b61e0c771810b073d3d5605987330e6e37c43cd813b021a11bc32f8a4704f61dba6e6ca630c1a100c6e68a5b016e186c6494f4b8daa1cb43c34ef39ea209ac6e24e39889e0fe407784ad0c5237143c187850e7e375417f8e39080d3ac621381089c031894255473b8c063bca1d3c573074e0d822f9c0e51e6104d60a9811311ee297c22a84931eaa17cc52c83cf09761d1c3a487511c321d4c7788e870d8a298c736873b14ae01d47a88a371ec2052c05980cd013e380452e813509460164041803d008204dc20a841b04f610c4301865f0cc61914323836b14ca0c8434583010b66296a700c2df1e951cee47b8a5f092611541e784bb0e921d4c5318e6d0ea21b143a2810b022612f42ab8e0114ba117c3078dc5146e3d840a580b30e760d3403680d09c03124c47b8455079e12ec3a886c50e921d4c3a38e190c1a3c947a58a3705ba3d841a4814b00da02cc066836b0cc6196c13d864714ca27e4523473b85fe0c1c7ae45f39eaa297c24988f708aa17cc1ea83c514ae296c39d8357060e29941d486470b363c0c3a28e4f0cd2189453145f3894a3d5452f849302a6044c47b8455097a200c40284bb0e8e1d243a88e190ea63a1c3628eb114ba298c73685f30166380452b8075026a033402c809f010600f4020813708360e2c13d86031ec53806252855705ce117c70083489ecb0d6c1c445f394c6297c24988f708aa12ec3a48e870ea617cc52b807502963d8451b8f5181e20422736c0fb0c1e39b209ac13511ed17ce53184bd11ee155c6e882e70692180c03f807d1b8a3d4451b4135826a17cc11481009c0313dc03f807d025a3802758ca5f092623dc22a84bb0ea21b143a487530e8e3864252811314c618347928f311e9628dc06e82dd01f63ac452b80751ec2052c05980cd013e04dc1c5827b1ec715f43314f6185120ac453286251ca53ac652f88f708aa298c7a582dd1e62037424984bb0e921d4c7928a370c1a1d4436287471c32129425e8803100a155c1a4806d00fe01f47a880b3019a027c7588e0d04f6198a7afc30107353d5652f8a6107b23d5452c85950b061a746ce4f5d9e6e296a7adc04105ed3d5652f849311ee115453083d909761d2477881531eaa295c03a8a630a8a0c9c17f830114b60d5c06083aa9eb337ac0414f5781da042274ac5451d293d567aa8a5d05ce1e4409685329eab297c53083d90806298c34e8f538c1a186c6d04f5181f6200c40282ad02393d3e1ac848a8f2703f43c94f4d8b861a527a5c48f0c1a36dc6ebcdd7080d3d266f8813a9e8f10246ea87471e053d1627186189dbf0c0476f40f581ea008a7a1c6251e83191c2554f3f8b06174279ec45509813cee28d82f89d673acc203461f86ae0ea230dc61f09b6186a79cc44f0c1a125c761c40b17d237542148ec2862b18a422783f90c1a125c6e287830f0a1cfc6ea8315080d3cde1a9839a9e6b11b41cd4f3389fe) (ReplayFast.packedGroup 6 0xb241628611091e039476142c5858a1c74164829904b63b543148906858b0b4416282c905321c7412d8ed50c420e9c48a42c9858a0b22487c1f902950b260a882991f821c7412d82d1059118b678187490ea63a1c75642c98c1e124c78187490ea618fc31086291f761a143288aa485331c740a8825b05322b347de82c9029a2774487862d1749243e58881190ca23c2214cc71d02a2096c15b8959050204644878913029a236c72b829912d1266630a877a921f096c0a6890e92b31c7412d8615124a039478d8aaa8e3b054412d871d12c205345ce890f81ca2fa22dec5bd05c1046e08d8f2e91af18fc12a86628e3b054412d82b70e3a25644878611029a235c49081190502186c16282d11faa258c14cc65105311c760a8825b0e3a276430889991ba527660a689d8933303c40a689988e3b0544077871d1fbe2c3238ec15104b63f8409c871d0ca204641408f09856e0a6614c8f089fc303bc7efc6111ba51c5e38b8f029fbb0e941f94fdb876e3f661a9839c9faf180c4b54fd58522363a7e9c1c104dd3f462428686933b03c44ce40f581f203d27e7c44d08ae24f24fac60d13e910ae180842a93eb27d42034fb581ca3ed27e6c11506c2122a616cc2d08153f2e327868a8df7102c37d82369f9337e435b4f0f800e3c3a7e3c009003203aa7e0c4531f813f160258e2e9f8703cc07888da9f83113422d89589f7f14ac29484449f7b257422a8b9c9f670f6c1c44e8d9f663ef47468d3e9f7b089c1158cec9f67340c7d98d849e3703c478d4b9f81e20412564c611092a37b2204c2df08111c764ac8b9f15922764323860f0e393eee3128629159d1bbe31f86ef09752456312862912293ee622d87531d0e190421481049f23116c7c84fb78bfa36ba7d2c5f91b5d2fa624b86151f4a2fa44cec0ef13393ed624b8fa49f67088c6a4429985323ec60e082749f5f02dc64441c5838a13d27d6c44d0c1a125c6f64fab81e225aa37dc70f0df51d663ac86e49f530f6425f44a7851603cc25382ba9f1304647c44f918926183c7c88f029f4f0bbc07485329b6f36dc1a24fa581e218545f44fa38012020a002c71900093e8603980d09f3f03041d84f9b8c1e3ca252cc08902a229627c0c6351efd3de612086fd0d8d1b2e02e86ca9eeb36bc10f81370032002c0584db7808238ba6cdc2db091529667bc8f0914b223f447f8903120a183431287171b6d2966044814d14b22a244c48a95152603bc6cd4a5994b22a3454784930c4a3b647814f0981123de47ba8f09053a18d47cd8f8112013e6e31a8089053a3e6c7c08a909f3718d414e8a5915163e063478f7f8b6a1a22784cf0912021a3c7cf88f49e1305347848989130e3e047928f7e812f124c1ea80969e133c245488fa1149d3c267848a8b1f422932784cf9b01de3c2410683849e1301cc7844fa18d1e3e7e14d8f9d8b6a30127cdca41152e3c9679286ef1b6d3e6603b80d09ca70b741c4462d8c5a0a447294f97891e12ea7bac08902a23dd27cac4430295025e03a80969f2701d42a2817e9b6b183c7c24d9b8c4a366a2aac0ef01ca04145f486c708ce37c46da407f8c4a18fa03ec07d00fe008a2a9c5530aaa13d27c8c6ef1b893dd60448f791eea23f45448db3029a1d244c38e8701de0424101807307093e3e3078a8c9f1b01cc04b4f7581123de424b8f8d11fe36dc30a87450e8e1d247278e190ea623d47ba82d317f224147c289029eeb18547ba89029f1b296430a80e5097a1cf46ea86b10f0a3ca454946ad8d5a1bc41704f8b8aaa0ba41a240a9801202a27c4c65104e53d8e0398f630f1a3e1e1348108815312940548e0c9f0b191c312865b0c7617243344f838c8a170c3454f11816e3c441ce4f81829a26327bfc14d12f507260e482749efb02dc09d4f7b894a122a7bccf7911fa11545444f79889e112447f4f778c5203c46cd4f759b6e0f643a487530c7e18a42f988f294b329646db4f0d80e63c322dec7190dc916e62de85b909e93dce28b82f89ee3191c75887950cb53dbe05b8f5e885710ac3c64f6d85ba0e3a7a5cf4b02753dae7378f029ed317dc30c4f678ca21a2a7b2c30707513d8e2a386429ec3121c1c64f5d85f6145c1c64f5982963d5e05c80bd00451bae18084c289ab13543754623800a189c31187589cbf397c25d4f5586ae0ec27a6c72f0e953d2e213839a9e5b1684793c39f073a109c788c46d02753ac6727810b1d27191c2d08669084a0e7a736c2dd0c0639c2721c43f076137b64fa840a9b93011c17c4da78bfe36ba6d1ce930cb5350e6a187aa97af0d5c2db83a894cb3a1c7a54a63812202c2530cef1064d29760728f270979296e1b8846b0cb529663a38dd5097b125c07284bc94af3bd47a548f788b2180c20d82dd0f2f3ac419040898f2e022238dc041010512f630a840a81ef18d4158868a811303dc52e84cb14c212f447b808914ae01d453185450e36296c1ee8a590b2a160c6d181b1186d25fe02c80828e3723dc0448a5700ea11645318a610a8a03dc52e83b306020c9c38d8df102161e1c0a7897e948f191c51bc6251e211e1e07784c3816e1e1a1d3c6510d09022607b8a5d07ce1654531814f14c203dc52e83e714b2160c26583e114b60d4c24c84c7098612bc1d988f712fe03bc05b860f1b92371451b83a70112191432d879502160e742d08a4717f2)) (q (ReplayFast.packedGroup 6 0x1a3c5fc43e387c64142142c285029a12e4499462d88a63c0c3a487531d0e3ca2142c28512660a1425ccb4d09721d243a984530d3a3e4455a860f0c7e2b8c3128bf916a50f261e482df1bae12ea142c4990c5a23644f0845b1f96266c307828513ca189438b4285850a236214ec51d0c310a1614e860f08b612641b18f0315921d244ed87531d0e0a1479489ab01ba42127e5c9e11f222362316c62d03fe2a42766cffd1f96163a316d07908a6126478187470e9237543a98e87050a18b406e8ecd211a256c307892321160a5c08c84a307f60d8c25986350ca237a47b39083891615cc841508d81ba3af26f4c4b30ca237a413a462d8932114c78187490ea618b4307907f211701fc4b3507f924622fe82e89008c5b12642298f03050a1d243a9907f0d2618b4307863f0c4a2c72316c0ef0932114c78182850e923a1c3a98745021637c408c908b0c5a128c09b80ab014e183c1fd80ef08a6042431f8621084a189445f88c1079e01d43c9878716f62e6c22f8f068c5b114c24c861b0c1e3614564862d0c4a2e8a845c49908a63c0c3a4875315324226307807e850b0a041428a50a0ff41fc14e80ef0932114c78187491d0e0d8c8429087a08a28541048a50a10b128c1fd8635096604643288f67026e09d42458577012a420e2e18360a0ff41fc840cac9161d41fe82e907d95922a2a83cc49908a63c0c3a4875320f241ee3148ea2a0f312642298f030e921d4c307863f155218843128ad705360b4c1d350779ed2186410a8272a0eb3af47448914a0e70a2c556501da03a26ba838c27d05761b9c382846f20df3864773c27d0c1e197a765c8df0cb92b2656484291d9538ae23083e11c55354e2658d529bcf0a3c77384211bcd27a605980b713d22c1a836c353016e04ec52f839aa0d7237c160506981de3b9a833c28f0dce11bc4f84ecb892a3b2a832c0e701d2008a773c625051e0afc763870308de3b9a831c60f20c3160c32e4d799b02132c6bc4d619ad2132c6b0464188b619023d1c45b0f45352e6a584cb1aa1417e31284990c8e183c2c1863b04ab095432d505d855219447e64ab98c52189455c4fcd82320a0c7d84019803210047e6505b83e207b43455059869a0d1c82bc5111c5d415602c803b0109414e15484131dae3d9a5d8c44d176118f631e841f0c8541462db8f6497ff189424c860f04fa2ffa759c495089a151416f8eb30c85413e05d8beea09b071c0e080b0a09718941478bfea09318d4317821ea08f09f430786d29593116c0728ac8881312542044e578c4a395a6e9c6151ba529762278a5ca08b116c7504ef388b63bca0bfc45b02fd1e0630a8780a07315c481c502582be409280dc28d2035410e01e80809f7b3f047de46638a36198a724c6471c911b2e0cd86ca8487149c1214299893a0a627f2c03f1fc93f3e22d8fce9dc7129477144bd889e12f20b3c15502cd40d622e9034a083168478d866c9b4f0ebc1d6830f1b4d40fe3bc85d49bef0fec6fb46d38c4a1b4c3504d1985ae13bc26e84a31a3130b630a8c2ca07b1e9c77dce190cb5333e16b82db1df530ce22e849b1ce12fc66198bf1032606546674d198c3239c267ec657091505b60d1816c986730cc68c818f19f93fbe7f788b2827b10a409e502b834a40aa81dc4a3082940e60e885929d93218c16f88669117226444582df11611c7e1df8ec90e3e17526d1c4971b46102a81bc3d11e7d40d624d84148cc7104417d465d8cba11943314f3188a63cc2819c011016140c650f8971052227fa17ec0470a2e0bf22d6c5b10b5a13d2817c16302c209da3a7c1570e9d40b602e80809fdb01147f6502b8a2601140b650299c7a05ca23ec47d08f63ec2813c3430109409627281870045408e379852500ae1aa40bd50218ace06fa3d1c0ef0f4516662cc81b8a03f15942c2501d851e0a344c8501b8522267a807c055201d40062b39000a033023c0df417980aa05e280bc569037d4056290854ea027015c8075011851e2862807c52502ed40362e38ffca017161c27a50098a4605da7cbc4491f2d401e02c80c2847f1ad40df423d847e10a411e5005805636b238ec52109fe1c74801c0311b59400604681be99574004655822f19ad40061128223193d3b8605b83c51dc204fa7ffc0c10f493ff62b5858e8b5f16bc18683a88b1312841ab83df0b120bc41c34ffb88a20ef425d4ff988a213027fbc4a5015e04da7face5d1e053fce0208511067a0be2685cce3181a063c6854ff186261562121c5d704853fbe45b854510fd3fb628c816c9fd71b143a84fe983d61a1a14cc3dd0999098e14c82629fcf08ac6634fe5834605a27f1cd39195608d466b46398a5218e27f0c60f12493f7e34386890c6639e27eac49109753d4622a83d500ea13047448f509f771d2425c4005800a0b8a7d5c049009a1052791c4a31ce13c2608c81368e771d4c743873a9d3b114c1e98f231d3913de22f8dd109ee180c06e8f089f27116c0824f2f88b63e4a39dc45b0e76371278dc46b07311cee39d81049e1318a47d54ed58bf23942761c6190a36105275fc47508ee09d2756c6190835395e323863f1d7619a26d3c35f00452fa622f84f68087010c0238414973b09d46d3826e93b33ae434449598d0a3afc343491588aa3c0a38ec54f05931d0c37242c589fe36b471e817685330a6438e81511f82) (ReplayFast.packedGroup 6 0x287c24f85c708c203bc34a84cd07660f847368ab914ad041650f86c7214627a42e3846101de116c24f83630d2a13341d983e11f96041406e8dca9f97116c358878f2112295a55cc0b71fb1295e5a1860f14ad1b1e3638ac9168e27b610080888d8f287c85189e901de0d8c3638ab91b9603744f64dcb9f4e046424f8137206a38241768f690c3217e482682768d8f183c86d80ef06c63f2c06e8f930d8e042c6f890b7084a189426188751b962d4a86dc60f076630a434a83631f9603741dd90b70c4a21d46e5cdcb16853f2e2308d191f4e0fec08c849f095e04dc81a8e0905da42d47b48619205e024c24585f51f95432e35e80ce943f287c87689e8a11709846b64043893e010a50fca1f214627a41b184990b06022456490ca943f428c4f48ac9023203bc22d860f143e2c945a580750c4a422a50fc49f06c6287c5968625216e0374021c043026d287e22e80ef08b601d419281090d621e3c31f862516a6081450f50cb8c1e0464077845b093e432c0848f9300ea037409b8b250087117402190c6a1971b1c3648df11c32196c23786451df20a247e650a393d2420614180888da71264369506b8c4a419a7ecc5a11fb21cc439786db0f5604ec23788029b6f0f8418384611b6e38aa736cac916750c7e3a98ef10c8639b418f4f838e0e0afa7c0c635055e1a2a7b9c6c101a13bee22d8625051e432a6bcc0a70f25295e2c18efa93d3295c24f89e91af23dcc7a490811eff09f47c04f7381de35e424c860f21b639045648289154a2bb431a826b21023c163468f7e9af3126422d904715922c4a4f4ca57093e0fec22e8d191af23e9c7828f491ee609f47c0849921b60a24720860f01de116c5548b0713d218d41a983bb0e563f641cd859b084a1a2c31f864520de1e127b9c27d1c823dcc7c0d06b20c53dce24f8f49109e42c45544f059af2295c834860f1e0a1a5458e8c290b060f441f08efb16153c1652b906904022952395c72b0e62386436d8ee708de04ea6e5cfa708ba346418385b7209e372c3c980bf1bc2419431890351c120bb430c4d7988ba295c24f83631e0a3e047b98f830b060f446b0826703fa09f41438d789f0712640778af121b6390403a83cb05122aa420786350d8e1b246f8810b1c321bac7738f83160d3e0624f8a571e0a126434690a321b639041448f81153d428e0778075081e1b2470c90db1dce16d414486450d0d3c1622e849901de41a457a860f00ea0c942078a190d923864773820504d6428a3d1c7a31e0a1b320cfc68d0b660f940cf84cca16318d424f84af1e0e0c1c1f080fd0f2613346ec835f091619d41d44f498d1a3aa252bc08914ae2b2456f4a57a162127c52b8f490b062b8a836c2dd0c0630ca7a4c49f14ae117468c849901de116c3078ae307a209ac56c8efb15ba3d2412a896b0c7e11ac06e8785206a1c9c16e836c9e93127c22e83e1099a0c1c7d3883507f612bc31086291bc22a7407e87931bb20d7c7b2867509153bee24c80ef08b602dc77d842504aa18fc2378f490f053bee05b8353093241b41cd846f1df61caa135c45b00ea1514084826b0c79295e22d868d18523aa41d983e501de2b6456e8075016e0c0452b50b18c1e42c42c1820115c542c687a849908b609543128ae69ee742c47388e0700963dca616c0e5185943de31a82af0d1143d63238ae6a1e710941cc50e188ea4382765cecb057543c615d86e70e0a11bc74050ef890e04da7bcc6851dae1a2a720c28b01de090415d862901de390411982271ef23e4a720c62901de371472090b6a1db417404450eb893241c2120c62908b61c0c38386fd0ea63a1c1208dc5045a0412874c1170915439e3978738a1cb137c2788618a1c7340c66382291a9143862448136a1bf0b3486ec13902a53d1626b8f44a1b703bc83850c38f26430a7e5cfcb06c143666a7822f19c932ae6558cdf1a6e08a465950d789ba13bc30c50d588fe0ec21c8c391031542e626b90b899fb13bc27582db19f9434e26e84e50ab1139e26f84e70ab537b62268deca1a307442ca4e41844a3902867c1d71fc923b603b88eca19b01d450544d989b213842ad4e31809238c2865c63f0f0637c47278e471df143261a185609d9f035c110410788b63b3c08350c788ba3a0c79d9034a18b0ce46f582f8820f116c0778106a1870c2c6fb50c18446339281fc5451b3105fe039854702fd1e7681f879c8adf15bc28b848b0caa163a795c3371e550b3630782cc8307060c12c509b8232194413a456f8a2e15bc2c742cd859a426a85fc5c31ecd426e84d85830b8e0d8c16990bd9ad242c46b650bb8072142c17186f10dc6059a85cc4e10b1d426e15b909aa16f03bc4b550b589b213a430c50b3816e0e6a858d09d1ca117de2fb865709b23da2857c059010140f6323903ca15b257c16f8944a1572b245d150a983b21652853c1cf0129429684e90949efb03bc7be50a38c8e2c72850c6350d1140f681e8f42a13f077c2ca429d8bf20a7284ec4db09d2163a84dc15105093b164a78ec512753f561db8fd484ab095431f4095812a02c284cc51d1c61425e1348ebca12b145430b50938c1e35b2848c30f0761423e251848a850b081c142508d8c1e422e7678108a10b128c761cec31c0d41e605f80228e2f18a438b505189223c0a7e5c7931e0d375e29c860f0c791c5e229863e8973)))) (q (q (ReplayFast.packedGroup 6 0x287c3a3427181de09c409d4c2d892e30b20dac0650369437e2f6869c84ab189432389f50dde0d9412a5075892641d2759c60d1d651e763ce865ca1b7183478050c38f3619727aecf5d071142fe30185390c7942de14580f31d8d37ce6f980d09ef318d41578f78a15b194479f4fb981ba3ee27d5ce6905810bce2cd8b56809f0bcc6f5804e8127024c1b04e819d021c122d9c36d20da196a027cfab009d067e0cf85b307ca11cc23a83a9087e1a0a855ce651f01428e3c98258a0fb114c7b85071886a122a82fc2e7069141361738be91dc640f272cce590cb9412e1788c32a07b3e9c86190649fb3186c7bfc48508ea3da41788f7e9f970a1c7cec58b015e0e327bfc515070d3dd623584631dcd3dc62498f029edf124c377c4530ddd3cfe2da8f8093d71cac3c7c9eb0f1d3cde0728f38830718d40c14f2181de374a78cc27d0c1e0aec38387531e2641c423386e69e2710847904f05884a130a765c4990cc211ac1b64ec5896e3b6a18fc54508ae1d4c18f84251d3d3a0e15b8eda9cdb191c4f84de5876e3cda6b0c453094d354e82e820e9a8718d415290be997b0c040e9429185222a7224ac2df09291b1e1a986c697ff09f48314495889a1254203457b8af6122a45fc6371e25074e05b8353117d02560e9809496e30a0c09b4b578c6a0a947b3457788ae15da52fc62120a5295e1508fcc859b350465e822919dd010e166804321bd27a623083e1099922fe0a08a5f0d8d1ce631a82af1e0915de20387391baa158c3c28f188087183c4f4809b008615da395c5470c7915de395857720ba3dfc48047a79bca18fa2bdc6511bd209d42bd83608e57295c7bf8966808727a413e809b13d2126424f80431e92412c10089048dc31b840a045779efe248a082c34f0915010e4f4809b0086041452b89451232307c7bf8940820b3f3c39581050f4e15da082c60d129e0414397891f0f561e4447e905d12bd1e9e7e784990f4e1e445ab8c1f123e247416f88be8f4f1e9c3d58dd50e5e04147624b5792be255c85688bf820a439c203472b9f9e1cac3078577893215dc4ad892305be101c3998e4f0f2222fc4b34791851e3d0a395c49f033e0f9430783cb1f9e126413e861b208e35ec493864385062412021c49913d2026c02186431efe250448c860f04fa412c60f89448c87026c3c886430c1e1cac4a947918c1e026c3c8868d0796026c13e872b11f624741418bf904c2352a395c45709321caa3c8c4570932411c4ab872b816e0414396872b08521e42021c9e90136127c0218f7f1282067c52b89448087117468c89e90086190e30785778796160c2a285d50eee1d4c22b86428087115c24c809b0086248c480904720ba259a021c60f07ca127c0cf857707962d5c13e811909320d8c8258905050635ec0218ddb025a35c41b58c5896af295c493457788ae12642bb860f12462d5c4b3827d11ae3b2c3108289217d15de307849f033e12641b18b57124e1f344828119050615dc0214b57851e40f255ec27d0cb9295e1478bfe93d3026c24c89ed12660f442c18abd125e183404489e9125a02dc48b905d1ee224da4f4c49f013627b44f4808908c20f8452b84cc957b026c4f6893307a2022455e892d06a602dc48b905d126e291c2d08d42957b026c4f689e901120f846148a578d2a417448b49e9813627b449989290a8a022422b891720be417449b46c787760e6a2bbc0e701d20f942db8da7017e02ec832410587960d4c7b7409b813627a42bb83d1020a41741308a56820b04142bb89e90136194408c8635054a1a2c2cd86c7058209ec73f46c78e1216ee3bc90368aef041424f809b0d8e3d244f4857720ba39045204577893e3d2432883630c6a0a94345905d0b76170c83e857708c2046424f84af07f634642458361003604bc5b846c7813604144f48e6d04c21b1c1e8905d14af171c1b185830b2a3582363c6c720ba194408c849f06c60aa47c48e831eea17f434546c78ca204641b182830552307c36385c3180a295c1e58d530516290252bce4115791b1e5ab8a570c1e186c3634e6d8ca2046431a82a50d16166c73683d11d0609ec16087090ef23cfa736c6510c6a0a9434581191cda3a0e3288e7f83d609d2736cbf90d1a194431a82a50d1604641b182830b86295c83e4dcb848e111252bc49f095e0fec22e848b025e295c7414c1f8d1a296e1548f9c94af186c85a90c700120d8237cc45d1d05026e0828f7f020a41a408289e914ae026c52d8201215508de16c8c1e813704641b1809b1b9603740778f930d921be470c860f046d026e1fd8119093e12bc13d812f0c1e382481a90b505da3da430c848b0bf20b0407783630e0e1d4c743863d081e14e40368e2b06c2026c13c828921d52dc61fd8119093e12bc7049035216a3d1417684f51ed217e42458279038e0d8252bc1051efe295a55cc27d1a9d295e4f4810514ae2ae430d90690c1e2b2413e8b711b0a0f2c2658d7a9573183c07783630232010c06e8f930d92386437c8237893209f432f90eb046e19141448e7e94af04144f4827b050603bc8358a5714b72b245474a5781de41ac24f8a9908ba03bc8358a73064a08141c24a1f8e4e386452d46c79ac6132c6b6410593d243b40824577893e046432884af07f6122c16d8fa7205e118431a82a521621a2c6f482750aee0d82082c1050d8e) (q (ReplayFast.packedGroup 6 0x17041d84377894a04dc1be841486070aa47b340e381c619b41ed905d1205038e3368139096e054c140829b01c6115408c84a51dc21944252811909660fec2458357092624543a2810b1be203bc1ed812d015e0ddc20a84311ece166c1818a848cdb12dc34982b721b904f66f88e4f0cda19bc237813c8d273b0434983db12691a4e760820707b63bf406e8171133225720b8c3db12ca0f644b484b70d26366c3a28df1021605c44aa825b0406250c4778561010e01dc2a48c349dfb0a0408c8ff712053a2e7458db2944301d45104ec188aa3b0477e4f3585b60b5c1c74efd827212dc0a9828102323fdc77e8a589e5b191c3304efd827212dc0a9828101de0f6c5f481191fee11547b887491d0e042403a8a709dbb01d45114e9d8cde109482044a788aa129a74ac6470cd93a3e1ab90909b6b115483a4d9b94660f644b24d5d81de1b425c8c0b7078a1d146f880ef1722119c09d4b9181de3e325b8c10b1be202dc0a0813f084e3cd2567c0ef02812ab622a8f709467124c25f4a1f8c6a0abc87f90aa9433357418d8d66941f03146104a0b8c8a3b9a395c60d0e5520fe14582be8f7b1d1c70c87bc90771294057858d071a0e3c17483f48f7b124c77347b987fa366a3b6c27d0262361231dc6212099188e14782ba8c1703742d545bb86ae0eb22d7c4b702a516ae08c8b708b3f03bc7c9458187b227ec260457f84fa36122abc35720e20ec21edc139096e01bc0a942978aae0d12082c3fb09620d5c1ef85af02090a162298f710e921d4c86d40ad89623b72037c20700de02b414289670c4a1db2142c4b7056e02b4142806f08a63dc43a487532112114c24980ef17224424307862d04122e8c06e8be916f5096e1ab83db221d08261ea80751df902b603780ad0926114c1ec84c10e921d4c3a38e190e8a393c6da860f0e5623c4104890482e302dc79640ad80de0adc22984b709263dc43a287470e92393c6ea8e190ea63bc41ec80ad1f22183c25e862d1f0a241c5678aad01ba2afc2518119050204dc5f4809f0afd02b6249806f096e1a4c1ec80ef1f1a114c7b887491de21d4c3a38e191baa1d1472782b70c1e12f43168f85120e03742cf84a304b604641408297026e027c50f80ad02e22d7a12dc49308a63dc43a487530e8a393c3a38e191f0a0f640778f8d096e1a4c50c858104b62c042c190bc8b3f186c519825b1ad916760e081e282e3046470485330a3641da056c2810232128c06e813717d23fdc056859d0c4a18fc30182350466106c178837d02e233a22cec2031449013e056804e8b0336cc3a48e8708a6160475e80dd17d22bd22c4cbe91ba203747eb458188a6151488283d30e923ee4747457f943e2b1a29fc0bb20f1130e389875c860b3dc42dd874a80df01bc08c82810ca20a6c13a82d31fd1038e15b80e286070f147884293816e3c9a071d05d14b1028e2298f710e921d4c83d406f81460e4c2cf8665096e038c037845307b213043a587790e8e386448d84910f7a1ee42c1860f0cb6192c32485d5206e14ec29f87550ee216aa037c4b70b3e01bc071c2b7052501be07784531ee21d247439045056e12dc037860f01c6287c062810881c7080c506406f87b203bc2298f710e923a1c3a987471c321d146f88493027611bc088810f0c1e196c2c1857f0b0220fc41d8f2902121bbc071806f0c45028e2cf82b7096e028c149c28515f9028e22983d909821d1c70c87270e8a042c6f88665056e124c31d87b90f7a246c48e85830b120d4c14984c31e2211bc088810f06e20c14181859d0cb6028c302860b0d5518ee22983d909821d2474380ef208a124c3a987471c321d140858df10c7602dc507463b81de04ec237860f0cb6160c57b87871e22109431d490780ea3a522cfd0870b3e170c8888a0b12323d2c48386291d393d2e14f86351e95282e843859f0b8644445054ee1826e3b0606e90749417114c1ec84c10e923a1c07790450c1e09ac1018a0a8b3f199415b859f08a60f6426087491d0e03bc82287451be2042c3a38e190ea6124c7608a0f8406283a760c0ef016e1e1c788813b084a11bc307863a8b3f114c1ec84c10e921d4c3a38e190e8a042c6f887b90f7a247424980b7052604ec37584c31e2211bc48c84250c76180c3068dd1123d0a4e05b849308a60f6426087490ea61d1c70c87450216109c21480f307360e7c236846b06aa167c770863b0526181430587550dfd18ee760863aa10f421c1e283d5160e2bc4889c5c32221421e22984c10e923a1c49180ef210e248a888c35707b63d927a5c2d30d1116261e2849109761d146f8810b1e9504162c481049d3713d41a78e9a9e970d4c05b8f4aa21f12941738be9025a0e22886c4a5080e102c16e80dd21df43bc1c4510b8426036a679c4851f01309e6138cf3031e344a884c48f01ca184431651078a2e38ba817c119205d198e025866291f3010c47c47738c221dca882c3d309811bb638086ec9e77105479d8e769ed73dac3855103809205a2880c0f30516050287fc16302be0962839c28f20e5379e2a38de6a1fb0a3c57a4939808624e287dc6030df140f631a903c830703f40c150f9a0ca3822876c16302c209ba875c0492131439e28b85151ce11cc639886db0275394e28b859089c313842c8470f9cde1c3c25d84070766394a50fc49308a60a142c183cd0976) (ReplayFast.packedGroup 6 0x20a3d1c0ef08b615141eb80750f463a921cdc3271d490906078824085db253415b82ed171e0e6c83e42ed829e0bb44ea439b8e923a1c778875322122e2c1cd84a316be01d41ea8ea511ee3c4a1cdc7491d0e1d4c22d839b01ba3e6a1cdc7490ea612dc70485330c06146c6e28db9158e188421281530946117c1fd87450216226444b84b5022603ec15688bf1e0e052c5c280b3078a0e6c1a8848b069e2c0239dc44f18590bb64a680ef04fa3c641458ac71f56127c44c8897208a3a947c98dd314562d7c06e8b8b08c23e9c20a8e77210a0bb47b486310bf2053c4ea8f1916020a2408c827902fa071c85146db81e21cea09ec28f02791b5e36d87af0dae1cbc05b8e9295ab01cc2148ad1883e0422565c0f508890e7e18083c1073d2b167348100956b3f445c84a41893a0f741c44a0387823d7a47bcef711ed266e60284be874f0a241d34911948224440fe8a028dc30a3c37086229223266c55a827d12212aa67438f829223266c55a8ad515a2244403982c10e0a1c1c6ea8e191d0e040406e8aa9097a2b2a554c18d13362b1455486f90c061a846a98ad6958b2aa44cd8499158a19b41074ad593362ad44fd8f7108aa24424cdc14d1336054456883db15a9394e27e8e5299eb047c32882ab04e9000e2928569000531266248cf503ae3192624c1df03b23122268ce2d1c1e37d42688174984f41cc6668193184d41ce0b28195184d074e14780ef03a541c6286858e8aaf12c4252855689130acc060868b090a12241d88441029527ce24b860d13e53bbe7778f029bdb18446f650418c1e17ea33cc67903f540761458aaaa033159c6f1808d047d3fae0188fe98ace02340528fe59c2a06fa7ebc16302c209e2234c3ff044103ce254862901e63c043c1810b0e7e11a48594f9d966a26ec7cac04316a139f63078e7c9edf183c30a89dc9d933b2442f4e059c0a0292270c4d709c13d3e3078615169139f630a88ae9743183c30a8ba08ceb12cc33a908286c315cc1d183609c8f18945d84cb38a5237742b0476799661d9c86c4cd78462335a69bc2271a71337e66f822b1a6d1d8e0d2816a8aa30f1c3b144fb805213ec18d840505c6130c2a84179805605e471e8dac9c7f07547f24de38a0a400a69ec5a1078e191c81b87750cd3042c7278e7d084a19a2675c28b1e31336e7a784f499b3107c7234451855a3dba1e9c45107a617543be8e6f220932e631289f081ab03540754caf9f2a1a2a356c2d50d59288671f817491db23b40398a2091db23b449e4cad8ace4062651c36506320b8230ec5610a1e378c2fc855b1f7e117c30e418b8866093c13f818b00ce1112650c0110012021264ecc9d1a7a32b41188223195d327664e8ca119d608b466c4ca1844a08cc66d4c9d993a32841138ca2995b34f4656822b197134f611a822f045234f27c8c011001202027c6c5cb203d3e2e19f8560800705dc00181be9eff11842664ea588b23a927b7c0fb01823d9e089814a9ec702dc3b190ca97c703945f184bc9e9732dc1148d3a9a7f34fc7a58ca5044a33727a5c22f044632c269fcced197608a469f4f29983a0c6c6ba4f278c1e3dba602cfeb019d243e155811f074e3014221890e843b17e410e4f11894a0d5c1ef8f9c9e1b13e4291831d0b9e153a77ec4fd0e9e0b84770c7130dd1353e0d68080884f0f1451944218556047c32884b30af50c9e2108427064d34e669c90c11a9d3b0625a81130f710e760858e4f07393aae3068efa993f00fc0b74999993e08b467247318c6a1a2a1cec39f073a10947554671878a1d8c3a289990e610e860a0813f084e10a4236846f07423a9c3384ebb8a1e3d142af4e5f804e13e41b58e5386360b826cdc073219932ce6598cb50462327a6aec9fb1f51188e13e862297af3aec724483b95ba0a3c585478795ce16845714763821637c41494731897e130423187308dd702dc6f8810b16e20a24344859b1e4d098e13182608d1f41cc80e440988961022343c45b1ec517ee22d8f28862b03c418a455587821baa1cbc44f0aa9080e72983888207115408180e307b6124c3b1820322262c241cb83c51cbd0e5e42c885508aa03bc25984a5096e2c2405b83c50276050425d810d05121d1408587871e220bfc2cd86870d1212042428431088618d431985fb15563c3450b8f8b07d220ec529420381c60f6c2498763020604e425b81530d1e080c58d839722262c221cbc7471baa1d140858df107b203bc3c38f11072e2f5c25e8b1097af2fa406e8d9a8ec7115407183db15e63b046ae87629723390c344425b892611543a48e870e8e386432d866104663af2101c9251b662c6a081c3db0206124c0718925162205c648a87471baa12f2081c3db01c6040c1018b0904b62bcc22884b70272054c0b880ef0411080e05b83c514661d1458f8eb11635040e07183db04060d5c08183e3124a3b0458880ef14b9040e101825b01c60f6c57983d507b6038c101825b14661d247438b9117ae03744928ec101de11540814bd787be3dfc20b842f17ad2e461fd835707be12940568127071a162c5294203827212dc0a980e307b62c241e28a33124a2e441018a169d832bcc03a89249b370f145198745021642cc20e907512491cc621087309333119c25f4731816e1cc41ce495d8b860c0a349c2f11ed119be1ea8ff88cdb04641418ff68b83))) (q (q (ReplayFast.packedGroup 6 0x11344fa457f824637a2054c01b01510a4614782908a6700e41724185830a095a262c4a5094638ba254c50b0b7a059a246c5051b5912266718193199508b6114822d1a05013e250804e885b3f9c652442b998a08a46a344198a0a40121dec4db1e150b4627f81950d4a1ad480242098566170c0608ab5091219cc657406f9b3236742e48d9e8043008420c820902721f2c3e284ef003a137400b8151077a1fc4061806f0f8e22ec0778625016e299443f85890c2e183c64282d119350ef610487cb00de05441048ce50f95008620c820902721f2c3e284ef003a137400b83bd004221ac43288a50ca2185c433860d0086030c43180b719361a541f58c93052e0f0442f4021877a106410487cb0042010c44687f11176106e1478f18804308243e580430412106443286510f96229401082090f961edc40f8eab101500861418119001e008430780eb1fee226477d87c28833106410481390f961f1400e80170186106c1ed884c883704e43df8a6510720a5c42883c70996131446287fe88330ef410487cb0f8a213402187bf10821ca45328838877b1f2c1ed8209883208241de884c87fb0ff467e4419885a05341de8209085a1f2c3e3845b0f8a21ac20c882f0c5210ac20d88a717621e0c7278e4911764174407441b85ae128c20d8f9b0c0619447808bd7117510ae3e3882f01e218a422d84a905ae13bc26e80dd0c323eb44538c2d04c2183c43f8ea3178a10aa20cc7cb04120ef43e3886b085a047c27784dd0f4a106430c812f0c1e1dbc34b857e88330b5c27784dd0832128c75644199e6e229a202c60d1cad0ef60a7842c86971cb43d483be841310b40a6820884ab18a4078873e841310b43e584530f8a0b5c16c82550f7e0824202806d09263c0c3a483bd0c061234422845f0696106429c8fb8891b09543df91090f950ef63e5845309263c0c3a48753096a0b647808db91046188407d8df707791016249845305ae3bbc06e8533077b442442242098f7e20e41de8ff90e923a1c77887530602114c03a8209064204047898405108a128c47b42558f961f1424682550be621dc312849308a6346422f885f1db23fea2f9c2550f961f142518ec10c8a114c1e287bd0981095612a87cb0c4a1f141e28f2684ab0954246887711621f2c3e285f305da0f1479880dd0cda207a2f9c48f1f3619143e584530f8a335c7ea4255891a11d425285f30f8a1f2c22987851faa1d1472784751e860a247e6825510151e162528475054e3f3440345f391321f143e584531faa1d243a98fe31e0220cc40f82a31f9912363288f9b09461f2c3288f9b091a114c78184b70e921d4c83790530c422ec4405442d8f0a1f143e587db0fd61ecc2498453078a12ec3a487530be6046416d83fd1a32128c216848b0ca242243fa45f38be61f9a3c2c8a502a21f7c3e587db0fce183424b88650ca21fd43128bb10f0a386472d48c585ae0b6c27584dd070e0e24418c0af0b211b5e1e386d68fff1374275858f10821f6c42880b70b06323a3f8c65109660b6c1fe81191ef51f2e3e581510fe11f2e3f888590f9621cc4328645114a228c45747f18f9621643e288b7078a41d43f8811f0ffe02cc3d28831054e052c22184931bfa1d14727814d10e6414c72488c48fff1f1442c87cb116e0f142498dfd0e8a1d443629073118a3ac445e82051f421ffa83ac7c510b222dc09c81530ce241cc46285a1040e22f2839d05d102d41be32882ab023e13bc01081c11ef2087c13c47fd8c1a229a3fbc7f70a8a152c3fe47f79102151c3fb4fe38c1a22c27e8c60d115930b622f8f22852f0b5c00782d9002e118414b83ed185938563f58ce58086223266bd06f0e8d32d607d8f66985b02041a349998c1a219a452c45d1a310a5e16b82d908c20fb414b43c988920f2244eccb51fc608ac4cc48439a72335c66f47e59c2a40823e2c7c5114a1f94421889b8ca22196257849f02321ee23e2cce510ca1f14323889d1136228e227827d1859227616b87e521ae30ca3f2c7e5114a339443287c5113a11547b887471c32191c2498ee711451f963f288a3113a210c3e286511f36128c884889a8fcb228c44e83db0fc91e0632387809f3712d408f87b884ab1834249845304a933960a8889d1f36228a65acfe3196a08a46724c9f8356327a7cdc06f029a1f9223dc48108f611126cdcd9b124d3e4e24e84cc9e37072c0b64a339cde28ca74fcf711553107c7a0480381e21e2e03a84591552042211bc34d06920bac11b43bf86020efc2d08f1b1005158e03a854507ae3a7c3c5878d0ac609a41cd4a7b952e010c53d4f8381ba167a0cfc68d033d27de1468dbb13ed0e861e383a09c7b38f48074e9d9c9e042c2d083c71d393cae0a8808887430a3c1d04f078772160c3238f2d0b4219a43ca43a18b421b5c05b83a09c7b38f48024e9188b23a4277bc30103a53bae15890a094cb02dc1e0830101de29947524e5386860fda205c4970815112e0168e528817112c2054ea180f23baa74cc03d01d53a4e0788ea49cd31154704c0f11d412a1e54c8a87020b12840824b9f9d122e7a2ebc50d0bae16422c9c56b0bba164a5c8c37d1e55225e2888dc88eb714842a788970eb505660ac808f00a61a7a56bc7410b512b1e2f8869c945700ec85749d580b6020245fc19d1d3105b601f816c912f38b43a747af8626) (ReplayFast.packedGroup 6 0x40dc58486eb0ee920ee24c8583124a03bc878479d8f3a0a241458aa12142170c0fb8faf15ed1e766b7891b01de07cc64480b715ee27a43c58ae88f0f267c334c79d15b501e63c380790cd11e760218ae48f2b126479643b98b0626ca03ccba713c201e46f68d6e80f336042ca849f03fa27846b783b9010e307403c8da3134101e63ca901121fa0a3c03c89268f2b1e7448b43b988c227a426683b30772268c4d78d5913490ee64e8883b077240441478927058202dc0398b868773126487a86610f2a0ee457349d193a22c025d3cba71bda37a26fec1a11aa137b64d58b1d051e2b8a6f4c9e11add2e9e4f08d6f0b061fd44e889a293c30ad40f381f503e607b411c8d271b0632246869023037127461478ada8f0f0544334c1530cd207fc2ca46699b021e1c3348afa8f0f27842c189d08cd3160c0218ba68caf2a442c18a78837b136c0de45798af2195a1dccae315ba1e1c1dc8668999f439c6674dc18c8e1cea0c2c6370309327e24e81dd03b62be250dc3511ed91e7603a807314351e3e2b1842904d51e1e3c38adc8dff412c76841c5869e0712376c647163d16ce1dc85b28c931b6c3d4464187ae0efa313cc9f1839169e29c86408aef15a402a852502ee1bb42d342958c96192414a86270c7a197437f84f90ea90c7e1eb831e873b16841ce45538aa224721dfc545077d01f62a983e700fa08da1c3c60d0a8a0f5c2bb82dd070e15f43ce463f8c52174e3c7863e877f16842e987750216393c1df41c5838a09d26d3c07500ee23c26d1c07500ee238a6acc4991e0d05e60c7817886c311fc1b04d578c02369a4b0c4f912c10b3e16790de831710e40c5490783263c321cfc2d9073d0aae32882aa91ef00ac47b43c986d6241a016c02d07910076008801c9723011c5c84d47814e1652387c3d70e1d1ad624786b48eb7064c3ad436188e60d8212ac45b04a91e160728dec8eaf14843ab43458f0a0d1269cc3950ffd048e091835b1d35309e8738ecc92b338dc6194675984e08621dacbf90cea2d5a1a9c35307690e7e26e84ef073d1aae16c82db0d55193e32789589a6f41b48304cfd81de1b9a1dac3b51ebd33966e0808099b70f5c74b411f823e0a9c66d4ce38c06105a66dcfd71eb1335e1a78cda876f0edc66b8fda99bf0fec8738e2499af3d3425f4ccf9c461642363c5b7199516b614789ac89ab0a34553439f8b5a0b6c7cf802086ab0f041808f5f073e1b1c1aa84d499970f7430f4cc5823e0a9c7d84baf83d2349a5c5cfb708891576288855c97131a345ee4b879ee61c225bfc58d20152cc624e8af987ba1d32344c69d0d110aae155811f04f12b0e5d78f7094ef03bc8334a618d3a3baa4e7c70708523bd2209c41308623e4a1a5c3d706963bc44e74a338a8e41142148640939f116c03a8ede928f1094530427180ea09c22d1c475090a0e2226ac5a309a91aae1d880208ccf0d5c2e18e43060518ae0518a8c878728cc3cf439d87860e72232c28d08aa0aec2328e7a8c27243c67a44278c262e1c2138b31029a18aa232c4651ed518ae33389ce8c271aac31581511661109e21386128d57053c4e7466787b62e22315c947171241a4309cb8b15f20aa43288fcd14ed00a6077828f0c8e188c30386130e061c1438389f10dce37c409e8e191d0e107c315810f02222b3c79681091d7a159402980290d55109e6628289051a0a3c6658af91586273c5bf80fb026a02cc0a78b87078a109c3a2839d0cce3c9c5c44cc58c8e09f46624ccb851a0a3c57c8ac31ffe273a662ccb9171132de22a8e5d1ee11c960c88bf48b67168432384990b060d4c33487250f2a16ca657c16302ba3272651cc1d19da06546bf47b9804212c43dc4631885e10c429b460185b20b6c1d480208b5b16dc01085ac842f13c43188023042e180264dc4530975324e7a58ce6990b35b4616ccb7046a339a602c11904e916fe2df863306052f5e03a8972978b0f646028db297630f642ea4a298c9a17d4345437984de0de413a468187b20f3c5144501890a1a041d844d58a0213525c9c65104f12d6e24b86470c4a183477f8bb096b30af4381870b1c9e39bc74f4acd9c763d0a4fac0fb055a3d624eccfab02111e5e22c8ef11d0e1e5a4b0c5c9203d241e281803305c11d5e2e4875691ef13fc0ca8dac918b02340c787be9177128405648b184961112453c513034a157244cc4471d863ef47e08449089e2582327c64d0c9e39944ec487f8a462882435d0e70b1d21966ab85c91ab121360f58d269087117476148338c1e1854566420384061652234c40108d1176e19c8f5a89a7176c7fe44c389a606fa0d4c4c30a9d05be0d4816e905f13fc0c885230a9d208e18980868f670c6c3d9481f8c2a3e3a403c4a507191ffe29290130dda16a23fac7cb16711fc62278da28fd70f541ec8b5a8fcf0fec84747df9a3e36940c98c388fb70f441ec8b588f970bb45c947c78f8e337c69c47c79a6e210a3e2c52502f11f0e0b98e1d0cd51efe2b4900f1c3a06fa3dec3170951103e789840e892b183424a47b78bca427a221c5e31fb9062e221818a8f6700b477e45bd892e16f2254c03909510f262818ca2815312441e4401d803a02a2299c50b0a65175e2b585d68f0b17d47334183855e060a39fc1d7205507860f08fec8e5b333c010470f88ae241a35ac4490e1d17ce23090b08b7b)) (q (ReplayFast.packedGroup 6 0x684693407b80a6056403d80df0919068685d8f970ea21b140b386dd1c1e068468681ef195a32220d0c4d1019d05e62e385ef0bc635fc6c1831b202900b66768c1d17922f2c1d9802d1aea011c0bc818d1946063c44b851106760cb46868d5120b214b40c58df704a2156c1c88201206505e60238505183a106437286af02db0f3c1ec90a70cd61612016cced0a0a307418c8365005a12a4378818f0ed634347c681f11b0501e603c8d750342145c0bc816d19da01e46ba81791fe635fc2a683391afa010401a84ff18b600c4103823f0d6e37e46d681911aa2343402e8d4e847f0f3c052417980f235d40bc81a103b219ea0bcc1a119da316c0bc8c1c834301e46ba854d0626068419c8ff3047e068c714402f811a159c65d8585005e382a11fcd7f1b0235f42e78c5b19da08fc68680c70ddd08fe0c8882f0592378a0d0cd8100f235d462d854d034230741898035096e08fc6be83371afe13e41998c890886360c2e4875b1a1a065c7144333818a316a11fc66918b506866768c1d062600d425b86691afa0cdc6bf8ca3018a32242218d830b921c7203cc1a10eb201e46c081f98a3205b60ec816c80f31d642a6831318b607e403c8d7d068635fc1e486f10ed6140c01a84b70cc225840458d830886322203cc3c90de21dac28186611f1a02340458d8300f2349a0d0cc5b0a9a1d6435d8d81040e33b42858313006a12dc33083671afa17ac199834307e635fc8688d270ec2360c2908609047e06440d0423f8ad208fc0b346099b0615a4285815518b600cc16a8c89076206e423984870de604dc701875501ba0b8c304877a8ec3110c0f88c891a1a064438cc4d10dba059a330c0330cc11aee019831303f20f2438c86bb040e02923acc54d0eb21d8443c85eb215121e60ec88788ec3307462d80330a9a0c4c6c0836b07921c6435d876090f30b743b183488ec303140528c89011a2eba3accc1d18b615341898ced0eb236040bcc0cb02f235f21d2c0c5191105e61038035096e05e46bf88f70dba383c0628c89088607a46c190171a4d05e62f58035096e143481c8d27018a0fcc64483a502f11d666768c1d06d612a40c787219a1a1c0606286ef83de3222356c31705c106ae29381ab0e4119ae2b38d268cc33814170454d8a9a021c302c1ad1aa116960fb8c888a9b316c330854d1b0230742f586568a9b171c60e8035096e032c6be85ef0bc6360c2a6839307dd15362b28d7f0a42307401a854d1aea384c6768ca308322b5c36e454d8aca148427c802706d60c6c72f88790e221bc435687410ec216942a68625092618143774207811a022c103466981963072330cc1d18b600d425b83f70caf032c6be45a98a2e3722103cbaf191107e61b4836b1afa069e19c8d74834307bc686417983de360c4628d0c80f307e46444035834201e40bc8035040e069a01ac03502a2083a246c12d197500d60e08d27093e04645e48bcb03fe00d40ef81d91c46316c09b8ced011a06dc3798df9091a3074043904308c201742668d0d06860ce46bf8d750322059a246c1c11a4e077c62d808d036e1bcc6fc81d919da23dc8388d7e806b349c5e48bcb1b0219ac37986f51bf2380c35c85a90626118432b8ced03c602ac0968cbb006a123469f8d511caa0974651824919c9195e0eb8c5b079238a46ba45a9810e30742d48ced0832158465145a983ae384c62d8d75011a009c1b580a48af702446444179834205440bc81fd011106fe328857a82f306fc6a8823902f114ee2a188ce837f0adc3ac41a1834206fc0a68205034d105633d8d74834f099c6a841a1837e01e420a8fff034d05e60d681a1035e066460e8ced1afe343427f852302f1105603c81bf0cae069c08c82a7018207043678378805300a435088df0c4504f615d813d0e0506fe03c841514b6081c33081bf1ade14ec1478b00837f171c0f981f503ce07b46448d831a4e343404785690a4a06fc37b8701016e16a2330c2011311105632b81ff02a501e603c814f00f21984156845101f6044c0a580b9017a24840108bcb1aa2212457d8b05162e0eec5648d7d161a0fbc2518fa708be419420a89f50656036c1248df68cc301e4330814d040a3bb2330c079029e069c330807889ab135458c4661829a11443ac464b822608220d3c3f31afa069c5c683bb172d069e1f98d7d07a2192a03cc07913c219843ac8ba7034e19a424f8ea9123624e45c78af315fe2c7c77b8b08971f0f946be8b8f07962bfa5c7cea915e524e6077804320d61f2a2a1c939128514f65c788cf00ee231a0d3c49f04723aa446589a100ea3074043817d1a1a26b40c68d510366069c6bf8ced0a7a150c70886e90dbe400c0b38dad18b635d4012812d218e3d6a5d3c7590e7219825c7c07317ad246e492804312352e1e5958a6516812c065c78043175527860a886618cc226a24e8c04315b520ee7ca8b348f3b24ac02189348eb309846a846eb83e2343203cc6eb00f205444d446eb8dd601e232bc5950cae3602375c1510cc32bec0218b168c970fcc5c083c71af914ee5998043169d01e603c81530f0e1bac4d589a3135a160c6c090a919da232c0aa83d10932160c16087050e0e1c243938e190ea63a1c3bc8ecb20c2198451985d505aa142c0b386050c9614ec3ac46eb893e1e740218b1b0f3a20ec144901d0c6a42841e8859b0b86) (ReplayFast.packedGroup 6 0xd46bf800319da01140c886ea808b00b40018d81006a35fc01d808518b500ee01d8ced008a075c06f803b19da07ac6938567014a30740f88d0d0a46068c0f88d0d03d6349c5158a211911029601d8ced03ae0d8c0f88d0d02d202946be416986c60df4070c7b31ae90296483875d0e26112c20a403b83e234340c8803983e2343429181eb1a4e159c51085a4806b3604001802d0bc2149c01d8d0d0072316c05288a7006a000c0f58d27011a00b41b1802702b1029601680030076343401c8c5b1b020d8c67680951fd6349a04ac1eb000500d660e8035067a0e2a042c3631bc61b8c35c80b1109900e629385e11b020d8c39f8ced03d6349c2b380a5031a063c60e81f71912015c04781750de600e40428d74807300e404a40a58e7e33b40f58d270a4e17840fb8c8909a21b7420c8167183a35d40d88085867a157201dc1f1000700b41b18d83000600ec0fc8c1d010a35fc0528d0d0326038462d87b31aea05561bd865681c3148460e836306fe0e0c6be8d751e52173427e81a908950296001803b03f230740cb81e10e02316a042c003007607643b1407989fe0d8c1bf83831afa35d401c86ac807f0f64516403b99da000c0168363010a35fc27f80e11a4e00ec6868191007e316c02ec0b11f92400a01fc36306fe0e0c03c8d7c8077000c0528c1d1b0615a401683631aa200fc02e803b1a9d0296016836311ee1b8c35c86f10162112c05240e199da02146bf84ff0006360c01681e919120794686819120261ba436f8167200602966ba838318b5021667680850006360c01683630bca0294693856901c206340aa8d0d1aa2063c60e8169007f316c103803e82d3083c51582c303f50556001850d0bca360c016836303de22fc644831303721bcc37a8e030d7202c462d83831aea00e428582e081c3349c6c183850362067460e8d0d118a403c62d86e907061b7c0b38d74814b000c2f28ced010a15c473940959c06055416a85330d4e100c06980e11d3232ea042c0031b0600b41b181df03a2316c69382070ad200fe7f280b08007360c6c0802d06c602146bf89610eca1da47078e030006025460e81a3007e029469381b9215e3222052c1a31e36072c28e851f1b0a35d42839103197502560018d83005a0d8c4b0876b0d721da470187651c5a112c6ba80950e9e343204ac02d06c6065c0f28dfb1a4e075c62d808d004e0292001cd83005a0d8c4b087651c1e38b467680951a4e06e464481ef1a1a064400140b1806237fa04ac02d06c625843b48df919da23dc60e875f0eca38b42e481e51a1a0644417901302ce0c4c6448d7500b21c6a042cd81010a189c39f8c5b005a0d8c0138169034a072c0b540859b02360c016836319da021460e80b118b600c404a81699fd2349a0acc7e5014902560168d831b02021404a8c1c816306c467685050aca0d8c04a8d27016232240dc86f70d5e3e342c28d7d0b8e4322058c50500b241540ac8313067a35f46ba8f8d00721c54170409599da14142b2836303d207946448d0d0a4a02546be85cb1f1a0e5456b8764812b06c42f790c8810b33b42828d83012a316c0428720812b14146c1802d0162349c04a802b0a0a0d8c0f7819d191206e437986f71c061abc7c68d7d06fa35d429982e10c2a0c4c75d8d84816314140f280959a1a02160c78e3c800300040bb40798f7a35d201ac3430bbe06aa016c03500f200b4042809519da068c0f0409583be021401d80b102d235fc04890a71a4e02540b685dd213d05b627f8d7d1912360c2e683950ad236fc3b8875f02da06347c8416d8a421ffc2a78d0d0626066c65041698bca351a04ac085007605a2042c1df010a01140f0873f0a3206340cb8d7f0b26360c0b48d7d0b9a360c6868045012a02c469380910ad234e4644416983be17ac6a380b0810b33b43db8d7f09fe328c0428d7d183a077c5e48bcb02d20d240238517098a385c2b6859682d30c7425b807b0b521f6c2ee8d751b0614842a7875d0e260f3c22540858bd6427a016c079006a00b48678d8119da02140c584b719da05a46be818d007614147f98d7500720d940d0831305c21bc43b5816c83433fcc6ba83650076429c693856700f641542e385e1191216142cc8d8282d305a40c5cd7f03221b2c686417984a21112042cd81096e02146be8605070a080434040858076429c69385050ace05a46bf808506260ce46ba876102ce360c3728743034102160b48d7f0076429c69383f70bc6360c290817920aa0214644805d144234320bcc03b214e349c0cd820b1a1a02c4510857a82d317bc72941598076409a03dc3cf0fd500b603c802d008a075c03d80df831a05a203dcd810e7e35fc0eb8045214e02c469380910ace32241c2819710fe3432016c079006a36046768505183a12dc0168d7d01be106403d86dd0dca2e4402387410e8635fc8538d2702b20c4c0d08d830886322426886ea82b335f425b83f707de171c2f183931b7e360a06fcced183a2f245e5818d1946063c2f78d0d1aa20fcc1fb81ef0a5a3e2c0c58307088a09441de863903e207b455a407b9aea0b546be8505183a00ac25b81670dba1b8c37286b30e8605e41fb83132176037c055838502b235fc0d08d83088607ac644807b1a4d06862e4901482b306bc6a840df9aea35f425b8c1d0a0a059c372874302f20fdc189809f214e))))) (q (q (q (ReplayFast.packedGroup 6 0xe1a18cc5831c3234dc18c4203895e0d5c57c82030ad60d9c71143998c8e0a3c07786e7057a119c740426b829e09aa18cc7271c323b2a135c423093e00e413d8319099604c4097826b037a0bce46589250c1e0b0438187050e0e38643a9865d0c7a15f42e4874d0aa506f615b869504f60a0c0de88c912063c64160828b0e0623ec47982f30aa109ae24f827b09f60d8c16087030e0a1c1c0858dd51c321d4c25e85070a32183c4f58f751e2609ac757863d0cba10943ab857d0b9e1d341cc89d717d2270a28cc9dd17d240d44e482dd00ea0f5c3cb450785821c146ea84bd0e0e3a1c3a98e190e060d8c0778ea509fe183c4f5863d0cba1d5c2be855107161d3458182e715d513fe5798be9162113ee13d8283037a0d8c16087030e0a1c1c0858e190ea63bc427d898d0c1e27ac7ba8eaf0c7a1c3c32e84250eae26142e7839889f70b043828dd5097a1c1c74387531c321c0c1b180ef1d4a13b430789eb0c7a19743ab857d0aa20e2c53f82e714d113b65388be9151913863ab839886330adc01c86950846132c2648319091a0a0c268c91b1195123646488f912050c66097812904f60c6423bc2c10e061c14383810b1baa38643a98ef1097a123423b8aff084e1f843f1860f1eea3abc6e2863d0e1e0fec81a865d084a265c2e489c105de173c2f983991399123616087051baa12f470c848d0086418487d8b10891b0b043838e8701de3a943828dd5097a1d4c70c870315fe109c420883d15d2183c6e2863d07f63e9c32e8aa10b9217cc2a88af6863309ec141859505821c0c38287070e12042c3938dd51c321d4c7438779097a0c644c1906313190c6624f86510f7203bc75282a91fae0c641e383d114ea29f45338dd71c550c6610c80730632160c0219061206e175465f8ecb0a4213ea18cca7d084e299c3078f751b8a0fec7d38319216628e42f98a7488ef418c4d64423829e108c01c844b050604bc4918c9f135603bc5838dd314ca2c3c5f48af088970adc1438901131606f4077812f1506374c5328a8b17d229ba211c03907920a0c20acb1b15fa010c4d543ef863a25921e4ca7b13150e9654c8283163906f608c849f095e0f741ab81310e9a0e2410182d709da06f21cac6030df22e82014c28f00510e4e2c18794805300a42338cfc87230f1c5b8437f85522e4a0dec3570e9a0e240de84e10406145c66b856b06cf10d430f424d849a22c2199c7770ba90c7646c804312910c6617f84250b4e0d3217cc9af1e2e2c4a172c5d90c010b866f880b3159d0b264518b6e858702cc5678df10e06188a128c27b0576263414185ac849f228c588423f9622191c4514237924a0a0c48141a796b6269a0d0c0ef1272374c2c58f1116260e2c58582e714ca2bd20a0c9270836232a070c6251e861ea43a98eae813326fc0218b3880cb1e7446640398342069c3468039029e02cc10282011536191c13d806505821c0c3838df11d0e0264147898c81332b3c4f88ad512ed019646d828f057a1c0c6f88e4f0846050201cc68d0402053c11f898f0d221a342f685f1034e081410081f3029e17a40f4823f093e12bc13d8043099204c4094812f0fea2be4070838d071611fc04c82dd0072030c009801500ca08dc2228621049e09e42fe85bd10862a3a127c9051b3607e211fc27b159a0a3c16087071192086e3a9820f8c4a3aba0d3c205034d081e30785d283f3116c07789d8834f17c434881a70262099c6058bdb018e2f820d5c92d136a026c59741a78be217b42f486910402069c1c28dfb069207e413381aa83f307842a58131029e0e2c03985430a7907860398077128506ae6af80c91905069e2f885ed034e04c40d58c8d018a318a0d5c0c90196310a0d3c201034e0e120d4cedd11dd069e0d38691032a17c41338ce0834f1a440ca80c904ce31d20d0c69113d906760ce8c91019631120cec0c9018a319a0cdc19b18a2032461f419b818a032c63e418b8626157a045c08b031505e61278178832f036410d418b9aee306418d8d7082ef1294877417580223e8a0b6c00d003e03aa0b5c1370226054a0b4c31307ed059e26886dd0831055602d8c2a81c311d471a40df88ee3d82058c5730a5e19fc2e240ad894a02b204ac3d70fb5022e0458d73063a305a049c08d0cc1022e18b8319183500b609385730059021625a8aca80f303d40a540459dc20b92016c133012600b201dcccb085e0a6201cc061018500d60a48152805f0c4c17c402d8266049c2454003805e00d40fc8c1d005a00e462d8155005a0d8c001802f006a07640fc8c1d0ec635fc0f880e11a1900e66fe81e0806b000c0178ced006a06340f88d0d0322090c6bf403599da00bc001802d06c600d460e80951a4e00e462d803101621adc6fc8dad02ce13fc6ba8d7f03620cf4726403983e2343467681df03ee32242eb8d7f0a4601e47708df4806b000c01a8d7d0192169201acced005e00b41b1837b06fe35d462d850b012a349c0588fc9200900be001802d06c6360401a8d7f09f200ec62d8045007206340428c1d011635f41c585cf0a3e3c6c718802f1a4d022e0018085183a00e40c6802d1b0200d46bf803b18b60d8c0fb81eb1912349c04590210dea1ae46ff8033034e021a01cc0031b0200d401c8d7e810b00d46bf802d0006360401d8c5b010a0e92052c6a90e9d02160fb8002808b) (q (ReplayFast.packedGroup 6 0x3abc30783c7084a1974270863c872b00e4394814f0592127425782871cd604645fc83a704c22f1c09784c709160dcc154903b1ab6260430d828b106635b2164c14f00721ca413d82c10e0e1d4c1ca83a505060b221d2caf520d22bca164c0390e521274257827b050e04641648c2908ba04bc421903b09b6138c27884e906e6346474d42c9859229ca1cac9cb041e272211fc0390991041e2578395020e1174094812f20761be41b982f11ed21f9a083c14f020e08fc01c87290c362e846b6826104ce18d41d28075035a30e2203cbf90c362e848454395847e041c0a780390e523e4c614812f08620e9403a8c29072a186c61c8d6d035a021a1d3c03908250e965bc89c716da1dcc1d38af0847f00e408383eb17ba10c4209849d1f96121473041a198ae35940638c8682eb02dc1e08c2f192a05d48034107829e06841d2814f034200e413d8647020e08fc1418ded19722c6a083c7291652041c4dd8a6518520f7459f423f952e41a44c541a1807204c427f83eb18521ca413d8415050e08fc2078af500ea101c0d0848c847f09ec290827b0ae208fa20ac283007230a413d8415081e29cc03a840703f212365f18ba4882b186c13d855d091a14f47a784151b42032c638455d8c8e186c13d82c90a3e2d6c65c828f13ae3dbc1e08da08593191c1648b5b19720a3c4e242918d1e0a420d3c1a70b591536077854b80ea297227fc039053210bc36344c98b8600ea0dec07507ae30ba0d5c3d70582158c2a289470e0d04ae38d8e6280bf053c032403980720b2c0de84ff122d016e02f8dde807306f416580390992016c2a5812b107606ac021854c835703bc09c849f00da2cdc431886114ba116c3078ef30f1e109c0848ab116420fec22e8deb0d9a17cc36085530355152e02d84c9037a0b2c01c806d04f6152c0a789bd13660ee4831860f08b612643cf855f11ad152e0a789ba825713242b641078a962d4a02dc4c9037a127c165803900da12bc34a855d0ad611746f58d190aca020c4bf801500be016c6ef86210ce618cc3179085170e037409581070fce180c37f456b859615740de803909fe2b7c077806d14b9157601c814f099206f4165806d137626f4307855d136e15943c789b08acb04bc5f4455d88b6125c2c944c9837a0b2c01c806d04f61a340a784c9013213b420a854d95ca13fe0de854c89db26f44d9845b0c1e1b4a264c039029e1a340de82cb00da09ec2bd840f091a105429e448d9b822d2220ac0ef08b61894846440f96963c844df420387ba127c101440797c6277a1e4cbe313b90bce2578564837b053c0de82f30792236c48d828309190f260a781bd05e60f2418cc27b05821c141358e1905062ffc48d88d085e706f41e4814f080e09ec1798283025e11da179c27b007201b41e481bd05e62f8c160870514fa2a341e8831885f30bcc4e982c117c60f44382831913b90bce16087070ea63a1c20741bd882a0f240a782f904f606f417989250897183c16087070ea618f42a2891885e70b2c1e4814f05f210540de8287015e127c13d83e705e510561e4814f007201b413d82c10e0e1d4c743810101ba0394207851901de3a9427f828309d9103e307840e87930be40a7844b082a0be40a7844b05060f22225c2f9029e1324225892289930be4203803900da2f8c24f84c9025e0e542ae8b1b1de6244431a8b0f1bd62fa402d80828abb0be40a7844b8506112a203c56d05f3101c2b5868d0aba2c7c17c856b0d1a157402182ed0af62c4a203c14f0ad61a342ae89ae85f3053c2b5868d0aba0b2c2018585080e132c09882f8880f25a4127c6ed049d0be624b8403050e183c226804305da162c1c582dd080e1cf435882f9124d164e07284bd0e6a1e122b5c14f0d1a157424f82cb007201b42c987f50b2a166422e8deb025e15aa2ccc95f13be026c5d245958b0a2f8c02189688b27164c2bdc03908ba04bc37c903b210a2fa42bd871a8b270a0c346855d00722a3c0368be3120916164f38f3711b915b616586948acb0f9c8264203826204a4101455d829e15b42b2803904f6249432385ad00da15722b6c66505961a542b68565093e00e4264812f0a3e37ac84286f9010615ee2fa805a8adb159424f803908c204bc2b6851f8c8e0a0c13d851e8acb00e413d814f0aca15c409786f9099242142fa849f1bd6016c04082cb0ae707f414345718c8e18944f881a7851e069a2b2c2cb0cca1a540a7849f0072132409785650adb37ac2b5c6f9210a17d402d82050101016e02d805f1bc1159e14789f28acb191c141862504f62d6c4f8828f130d09e632282788abf10a47c3455d9dd20aec4e789f08aa70f1c5b2451f8a3e240a2a7c5c319e60ea228fc73b1519147646e8043129909ae47c88c88073053c165849f04d600e413d851f16a224cc4dd80ef00862cd43078f37168e14745948a651d4a2cfc36483dd06ae38640988e588a3f147c135854d8596420228fc131059609ac265812f050e1e1c48b854d17d2147c0fe82668a9b2b64572860f0f1d152e6e08b46813302645aa45439366274459b453d9b8226da148c29115cd14ce1fd8cce8a43245c211cadf21ea1cea148c2910845147622d851d17d21e3406e90968a3f3d3c30d8c131ac6032c62a451d9ba242fc1c3450780ea272227dc0b30ccd108e80d8992870f0f9c82f4367892e) (ReplayFast.packedGroup 6 0x34641da8e4517f2085417884cb057a04b41c541c78086117468c841b095e200447a8a4b14aa03bc5c48a510f46292467583e70b1218ec51a407d80fa2a3c0e38477130e0a3c78c8a8c88ef11dc0a78a88838f11dc7958a8880fb11dc5448f2b149a11dc54488fd056e00644058809023219440a78987183e0aa45458a8d213609cc0e480430f46071c675842714d628f42308213042a01f430d881f04ce2ae223bc477130e293426480890c5628f42608a8f13f209ec2498d5d215a2a2a260c477130e29343158a3d11fa11547ff8a7f078a13043a48753041e2a32264c477029a261a246cfa1070911de1ed8a8c87830f1c1e08b2888b330d40c78d1a8847108c10c444b8b9a172c67d8d17031e30c2211cd2d19f234546cf88c518d110561ac838c882707ac0f486aa8727124c1c940959806088c5f6407b80f602521e5cdf3159d025604a8b7307962e32207c4a3015604b479d4407815635e2202ce870ea641021f5c61501ca1fc210dc21b0e910f263e38dc30ecd04761e48441061e04721e4cbef0762121c03c43c388de1e621dfc3d71f310ede248848f084d0e9e6e68e08874b439465743a3889a10121cfc51d12d1087e10f87c68727115407786d112290d9e1b38392873b11ec3454399886218bc761439587f622ea1b3c3cd07850d8686285da863b00646a54167831e059a18cc0190d39048e279839e8037006c09142f989220eda10bc4ef042d0b260c787c4857b126c421426b818200847ab41c98caa0722131c45f0db50946059839d161108fe1ed8a9a846f058c0b082ab106904a62498ac281ff0ac465a40878566170c0608ab48033054400c405f8b8643da01ccc73190208a463c4019846e127c01c805f010e12bc1fd8c2908ba053c094812f210a40ec274862f0c9a1a0c342848b07460d8400c801100123cec1958de1055e03fa11bc03900be08fc11b8b49126a3ed455b8bf915c908de0a7823f007208dc30d805f010e09ec097825117f20a0c1308a8d0c2a35b2128c2511236236a128c477163508fe0a7803900be09445fc823e84a3053c11b808704a2019479b8ade84a304bc02f808704f6094418c831c84a33cdc213804308ee276a11bc49f0072017c043819f1d52053c11b873904a22d0459589bd14ca24d2128c25104c6236c489894312aa3f0c1458cbc84c726741318dd316de29945ca42638a0e0f22128cb5d084e252c03a8be2846f053c11b823f84c2186c01c823f0072021c213824f8c2235b211fc61b00863dbc6b642378e72017a0d3cc2517be0dac61b413d83222fea083c28f0279017e0a88107034e2b940d3808700be041c0d382370136021c13d814f09da026211bc087029e150a0d3c107034e24940d38107163e069c083808704f6053c2d686ed15fe1264127812f0df2180c32f82038f421c3415e41a7820e069c043814f09a1069e083808704f6069c0a7845b1272126482389ae834f24e40a789a2820f42040838283120600e404381a70506041c13d82031536127c0a78a7d150a160c4f483990a0e0be2101c1070506069c54d8283150a2a5c01c83e51852147a0d3c283020e2a6c481814f131a05d607780b70dc1041e141808704f6041c17680430283053c4c74107820e053c135410788b624e40a780f3a08e12644c1408782a2021c083814102ea053c466823f125a00e4394892907ae245c01c872912520c0449a845717f2183c079890882eb05040838087126a24dc01c87291252171c3208203125905060838087007224cc1f584ff125a30a4497872904c624a2083c087046e00e43948087020e050413d844b00722fe4164861b04c2424a0a0c1070b8e021c01c872904f6053c0a081a704a2080c0ba89548407327c101417582ea255a128c49d11b6234c1ee835718520d9c46a41a7928a233c4a18175851e2b320a0c0390e520f1c0ba81a7074225a40a083c700721ca40ba81a70742190a0d3c8dd077e236a0bac9450742233a083c107010e09444918039029e08fc39481a712320fac61481751239094601c81070592101c1f58412834f00e439488db119e236446983eb078230a47a988d4820f09ec01c808704a2041c1ee8c2909fe259c4b2856712b5041e083845d072a04bc81d86930df1041e043825104f6041c4aa89570ace253a083c08704a209ec0a78107074a05d41f5896712ca37b44f9895a82eb0f0405b80390e5209ec0ba8c9500ee07bc0f481f303ee34546968d871b3e069c2bb43a5820e094401c814f0e520a0c48083eb02ea098c10288ec84c7186c1e080390c2a3682128c27b0072053c46d88dd11b20fac6148b5b11a9041e01c872904f625144a083eb128630a40a7893d0ace233a043c10700721ca41288075074a0e9c30d8f4f1872021c1318bf90ae5098e1318d6c874b041c13d908108460e5409785f70df10b2624e8395025e194c421425180721ca48408ad8820f0b2403a814f020e09ec0d58251074a0f241d3c49d072a04bc326884284a309ec0d5807504a20e96077807508b22762128c9e7079209442018707025e14620d5c07508b206aa1cac039095e30a422e8129025e1f9c1b9903a859309ec08380390e52053c16087070ea61c0c0858df1059208fc1b1839505060e940778af315d63abc1e38f04874b0b043838e870ea61c1470c8703021627244e18f751466))) (q (q (ReplayFast.packedGroup 6 0x31c4102849308a61fdc25d818d0e8e375412d88ad1102102c305885084b70b5c6ca84fd0a8a1984254808d1a06072c69a4205840a096c09ac13500f9096e11e825b116e1ff427784dd0c2e1a7410284eb09ca16440ef81d103ba06fc3c48fef1b49096e0768205840a048c44688b70ffa08f427784dd0c2e13ac459858f0d3a3a1211fcfd1117908f60ff807c841b0084066c3e50199081670a88b6826b02bc09a41e3892609f46ae41bf80420b5c16d84a5015e3eca09ac4a51e69041682e807c8207008416b82db148103ce1db84be81db00841ef80cd8b6e1802044c1e300fb033403e828701e601f40a68a5307b625f203ec0f3096e03341408153011203b406680f308aa3dc43a38dd5096e12f403e84a30502414c097839881db0224066828101e612dc48180a31db623ca044c13901e60334140808904f604d440c881d120a2a6c071c4551ee21d4438682bb0e921d4c3a38e1909263abc3078ee701460a52066c0cd026a24140668903019a03cc07180a311e5038e06680e313f223d2071c0cd01e6038c08181050c6a2d5c2cd88c90ce203b2082c105019a240a082c23d131a06fc4bd4103819a23d2076c95d11f5038e09a8104819b03b410680cd0b5e03ca066c0e3040a1e940598103041a08fc03e84a3026a03cc25b87490ea21b1412d80dd02d6027c1318a7300ea0f5406642639f4e2fa4531425b820604d42028a9a847f04d407991091535083609a8103029a04164c7823f01e5040e102811901c603cc22a84b30c6a0a945ab86510b3627e410684b91ee21d143a4810b0ea604141fd84a30fce15fc1a8895d076a040c4c6898b130a3abc1ec90f2820b0414079420d841a03ca082c10500f908361028ec501c508161028089029a08344be423d87b603ca106c0f307b6294a102c0ed02b71d44386817081db2ab407940e381e612dc0718153041a056c67a890f01c602240798455096e3dc43a487511d0e1c34362869d040a03b20adc15b01e6028c529415b841a28d407984551ee21d243a980e3096e290c52f8eae82af055c0ad823c841b04d45228a9b037f028c079418581e23c52071c0e3056e053452c8a53094603cc1ed897b1ea2260422f84f70db63eec4c140e3856e03cc22a80e3029a29644bd84a3131a3dc47a8874904c62602071c0f308aa3dc43a38dd5097a01f425183fb0232038c6da80dd030a12cc14d81bf073225720c2c0f307b62a6c09ac0f3026a061446484551ee21d243a9820f131906160c2808901e6124c32383db1206040c1c9891514fa01cc12d8583070a083454b418581e604d425b82b702a504d60c2814d011204d475b88f2830b04d4079845111f60f1448186251e4d04d60a68089026a03cc22a8493208d04d604480f308aa04d403e88131022205440b8a530926191c7b88eb704fa1d143a38a43025235740858e190f4a180c3038f2d016602f422880b9150a43e41aa8a7082eb1124247904682830a840c28e44826b0504044878101e503b61c280f31cd201cc15f8a3502120a2407681350166030424683c5147505c613e82c08283100c15b8a58820b123c0b840f3820a3cac0798903063e0d1417980f302820c7c0828a7107da240c0ba8a85060e0a3c2db82c3075d05d618f80f3120605d40a042f3863e050407982b705e6041424f8695152e0e5453889e907422a121cac31f01e6240c1a2c0ef02820a3c3c5432584fa354218fc10501e6053c4c6414181e60bcc54d40f3820a03cc192831f1e4204141798140863f0c7c0824325820a03cc24b844d208e0bcc482431f81e6125c226904685e70c7c47a8105063e053c46482f30032046432882a51cfe2d5a18fc105063e3cdc079431f820a053c481898d01de294c23b8dd300f90bce1798089020a23cc145890301e61834314844d0f4d0bce0a88105949e23fc0828089063e0bcc5494105820a05344c4410595260c940828a951526010c53c84a50536194425982810232203440783fb072a15fc5408a6514da13dc5f4903d147d0416549810501120c7c179c2f31311041654986250232203440782b7029a29644c4804301de29e42c48a6d14ca158c540810515210bce1798a3f08b60534307808904fa18fa179ca4f029a02245498edb152a03ec089880d101e1894156845111fe052c540845b016602e405e90471d5e3cdc23184990f0601f453c810b20ca280c17943259e6e01f218fc325063e293a192c2b702720c9451f431f9d060adc09c831f15290c964c4808919d62a4a18fc98901120a3c47f80e115250bce5f48a6c81e703cc03e41c78f223bec3d486031d0e3e0c37c40f3829e0544044831f038e117424d87d30fa223244c0845b064a3d241f68141098225ec07982e71ba20bcc21f8344864b0c7c0e389810936262c20d89e90e5226144c18d3d064a263a20dc151038e1a54192c47712f90c7e0a881c70836022422e849b064a15141eb81ab0f1e0c7c32c8332864b117424d8325070a071c0a78205131513063248e488837053c46441c79e56071c20d845d1a32010c08c847710361f2c48280ef098229142648a7314ca1e8c54344c98b12188417944c18836071c23b8e41120911de08c845d093600642578651183e0aa413a82730a6611dc260862f03d60c0a260cdaf057911de24d801907f60aa42bf8651205e046413985bf08ba) (ReplayFast.packedGroup 6 0x3fdc03e429b8b0e01f20ecc1d900f907760ee807c83ab075403e41d783ae01f20edc1db00f9077e0ef807c815f02bc03e40ab815601f20e5c1cb00f907460e8807c839f073c03e41cd839a01f20e1c1c300f9029e053807c8417082c03e4201840201f214bc58b00f90a562c6807c82a305440d4c23d03510a0e1068e06835306a45d4807d20ba2c520d4c6650d322d340d4827d0005078652b807c835301f41418b14828307840d4400f801e0502143c00f080d0a06007853e823b003c08e427b801e3f7a042c00f010901e60078078838b003c0e24279801e2dfa131c00f13e9096e0078f58847f003c32740f5801e03d211bc00f143d08b60078e9a841b003c8324205801e1e4a090c00f024107fe00785b883fb003c75c41c1801e39e20cfc00f1c1905b60078dd882bb003c1a7414b801e13d2011c00f004504d632383ea8253359c67381951829048e0e0807c81d701f407583c902521672075c3c90ece1f1c06b8daf0ca603ac21e811908663c8c27484db087238dc0918597213a07442f485eb04ea30a40a38152825304b43b3412389d2136c0ff85968037003c252801a823f14546f7411b825e3212081c11b02060eec1e28b8c82370f1c1e883d91701040e5cb83cf1705007e08d826a801b007c11e8871047a007c3e0800d21ca183c24984b707b618b43ee823701ba1a5c0ae816321c502a62498453208d007e054827b001a040c00f811f0512048c76987c9092609ec22a89fb1e05048e3f981130f9a1154091860f1185048e0b08163025209e442d411f801a124c054827b023e048c20f8e6d003e1f32091c49304f63fd208fc4551fe9007e081801f0fae03ce08c80f2803f0034081801f015209ec0b0816305560aec3858e6f155a1eea00fc6650512047c3eb801f0146215208fc16102c604645c94103801a0f6c42a80210153003405483a501ba1eec22a8f710e92101442a40a9801a02a4876828904fa2d62054c0a921da0a2413e82bb0e1639bc55687cc81e705840b1837e81db04bc44e401f90b601ec410400d803e00340b08163109204641bf407b8c6a057c0b182b101f6096200fc00d003202a403d90e5195e1eec42a827d003e116c06e80ef1ce902a6328902e80f708f4434807b003213c40ae84df02c61864746407b847a003443487c100f60064278815d09be058c34680a90c3221b443887c70086183c13388610f1e06b40d7838710b901ee11e80f2801b08f400680ed020601ec43840a989e2137c054407b847a03843e0400d801a03b4081814f00f61ec407087ee80f7040c076800d0032057426f8163023e048c81782bf00f603747b48c9c824741a442a411f81da3c643e4410381da00340a787f3047a21d478c88c281db003400c816102c60a24137885b02c2058c0068019051209bc11e80ed106903ce0a787dc81db05840b18019051209bc147801f829e1f5a006c00f047a13c400f800d10d222e413e80ed05120a3c14687e9105a212407d811f21da43fc09784750c4222d444c820681db22e411e886904fa191c15c87031c9e380445a40cd845a10b2054c61902da32ba043cfcd00f901ee3838e870e06393c6f88ef919b23af2010c28300f9003e0078123010e229400bc23d02a5003e04388a5004208f4043869d1a32021c16b800f09ca137400b844708be020c03d855907ee36646c88c2f0c023fbc18d859b10f60c144404021847a021c01088a502a6030404384a1004208f445281531d82044c68c843309620b640a58501054e0ff2052c0dd0809021e73e8021010e02940078017093e27a404184dd09ca03342ac84ef0c2e0b5c6d28c391b2a0c6c44281bf0fed02960438021014a02a41f282e48153029426e84eb0152163a052c0cd014a03b486940a5814a0adc0668695010e1cb426e80211b6e03cc44d883881e7021c39680cd014a0adc34a80f31136214442c8eb3108903ce043889b1081029611e80a5133221ca066c20d010d02960438021019a0294054823d10c502a604384eb09ba1cb44188102814b0294076823d015103b6043802105b60f846e381f70c0102a6439886710be3acc43740a5810e00840cf83e50c02166c05280a90d2221cc433887710be20145fb849481530294010808707ca0d8c27784dd0c2e0b5c2758d951b420d946d4859703fe3b22052c297010f008416d823d040a03b4052887310ce218c30680a910be0f8c04340a59cfa08140768087024607f401085b70c020ecc07987471c321c9c16d83e30926029432d846b0c8e0db409a888a83fb22541ed87e2814b021c102823d004216dc16d83e309de137430b80a50d2e04d609a88af01522212052c2d71b2a0dac3b68c70810f03b41028493047a13bc26e861700420b5c275858f0d3a029445e88ad047e224c22983db1b2a36a41b284bb0fda1d2404387531c8e2302052c413047a1a7426e80ed09d6163c102849307b23ea43a487510e961d4c362877900fa07f412d8583206e2ec4698859b0ad21aac6d881ef01661bcc68e80a501a1096e44a84270e561fe20dfc1fd00f904d6102849308a618041d984bb0e921d4c7808135015221145ab882a826b20e45ab882881db03b427584dd026a16442be8363040a08f400782db094a02bc0df8f5d076639f412d88af10e61ad43cf8abc84b713bc26e861709ca156411e869d1b4a)) (q (ReplayFast.packedGroup 6 0x36a14fc231045e331a119cd03053e08cc6524131847a04c2215c23d040227f46a9823d0856280447089ff140a281c834814f12d910ae11e89ff04fa09740ee89fd047a12dc0828696885309f465b4427847a1a5c210c27d00050026006801100123f1c0cf42cb890e04da114c0d304521724165408b98da32640628c36803300640454177803205da192c0190649087e00c821e879300641e4439580320e520b1c01902c50aae00c82aa85b7006416d441f8032184a075c01901d505ae00c816a801f0064007441b8032426a172c01905c9071600c81c486f300641bc441980323272209c0191a7d103e00c842088030064870437780320dda1fbc01922190f8e00c90ec86d700646554369803215fa15bc019056d0d5600c8b9c868b006475f432180323e2218fc01913f1067e00c819e863300643b742d3803235ea166c0191ae10b2e00c8d82853f006467640898032022213bc019197504de00c813684eb006413a4273803209ca137c01918b1099e00c8ce884bf006413b4247803209ba122c0191a4908ee00c8c06845700646be4229803235fa0eec0191aa1076e00c8d8483ab0d6c87441cd803230120d6ca09202225ba001c0190005069e5f8844b0ce9019e188844500ce14da000c5231bf21aa40008f32833308f412f4173853e0acc0a9413180323bb2069c019026206fc13380d282630b4c6c0412f8626198a069c0191a99033600c827d0c2a35ea041c4e31ca100e600c8e8c803b006400e40319a1600c43928bec806306542444027981e30241b58bda803308f409781d50031008618d8d2e8033077409880190106073416581db004234d461c8d0318e203346d481ad1a3e063c80c402183b6020c16580210802009c0188bf319a207bc06280388063009c01081310062066413340318596341c1148ca6804f076c010840103ba0b2c0698031059a07cc01c802701060b2c0628bf28063077404181cd0596009c66a8bf31a02337402a823b0f85009e01390190061034e713813080630b2c2154027839a0b2c18f402183b6077404181cd0596008466a8c4b17e634040138e1f0a363fa41b58cf08043076c0ee8083039a0b2c0108c0117be30dc70f80310a36069c7f44021839a04c4010821d048a33246de80d30472076c0ee82cb02e6341468e8c4f0a0a387c287851b1a3634440ca836b00b905ce01581db03ba07341658055031e08ac6988c6d011a05cc3748e1b09861a8a115c18f00aa40a420c413183aa0b2c0988c5703ba35a404181cd1a46339c1f1840e8033006409782cb03aa30b200cc1d50c060b2c09780cd003206b60cc8e4a8033180c0ee8131059604bc06681cd064206b4010822b0106006418c84130472091c124841b06aa063c5df8c4b1a02009c7f4836306d60da467883451bba17bc1fb441b80aa05cc37486df1c36106c28490048837312c8008d00882706fc12f43198596329c1658318881f04a480c41ad81060b2c5f98beb046a30e2041c083035a046e11e826680730b2c01c40839c7e0b2c207811b0bf204bc0108dbd0026002c041861b08be421208dc23d023606b4133411b9c7e046a207c12f1925102e09f89e4880f08f4571411b8596046a200c2cb18a6312c1148c4682df01240b7435585960d540c987df046a06545f5431999a208d468f42cb85960c62095c46902550c66100831887fb319463185c918cd0fbe22a8e8a87cb21946aa43e3825e0f8c6428e2119260f8e165801921bd09661588258860b07f4345425981f609620a8c2010d3905365a9814d02a20c144f243df837e099a1ddc4cb07750f565e68bd10b922f3a095c12b09150f061e08b3f07ae2c8a1e4c49f1e110eee1408d56872b0aa484d421f872a087a116c15f204a08b21dbc28d051625e20c9ccff19a2064c5f943b583d20dfa1d2c2d3158d0e660538022813b027401143958ece035c3e3437f887210d4200837e87270814772802286b311545cf8aac82970d640a54387958a0afa084c2bf0e061c1c7278e87021210a47a04385829e2722084c06d15520422179c0ef051e0afc76387030e0e11bc7278e8715a212aa0e4c0af05e506162278184825717fc0954163854243b40ae8273039208540a5413382c617e40a5402d826600b20e2d0ed0389081e22d827d040d00a613e802886ff01ac011426d815e0a5c1c5412b84da15e2076ca2512e6288c83488e680b703b43e34059893a0c4c1ab83dd19b60164095808280b3016402d436d8aa61af46f8810b0aa90d9601e8204832f03ec0cb435599fe330c11a8da48643335465482351a6908ae2348bc3177a08ac5ec42598c6a0962066c0cd19ba0c846a4435185220ad46c78cef045635021a7c23d04c10d1667c8da1046a3302190c23519610c7e690822919510c161ed8bac86031d247788745021601d4501830114360c8206dc0db0045013e074804e850f185459d4203840641fc4b34203827e125c11e8933050e2364147827d0c2a080c3504287850e053c0d4413f8cca0a1c0d4815112b624cc22e89650d2a053c46c83ef051e1e4414c87290f561eb44a989410e5e1b6405b8a0308da04fa143c23d126602a44b2407d850e01f2179c40f00f90b967e9807c838b071403e427984f201f216dccc500f90b66624807c85af3c4403e42c38cda01f215cc5ab00f90ade23e807c8557) (ReplayFast.packedGroup 6 0x5d60d48175032b085c1ed81c882eb06a40c989e502ea278a0c9c1a907b62eb41478781085204fa09ec19308b2065409e4419886a43521f6c3ed00750f9e1f3803a873f317c5078c8a82f305e40cc437d88ee0e7c4d7809b163d092613184630cf103ae1248dca80b7016c0758b8a8523088420c425386fa38ba11ac3e1007508ce144829104a606b20edc233046a076a12fc11904bd123e2478f468963046c50c8c1487d30fa401d41ff83fe0ec2255c5e704c5015602a82c58a460644162434987a20f1c51340198692006401d430d87f625620e2c119038a0c3404384850b81000e13e800285f3166c17c44a9860e00ea234c0d7209211a2001c2630005007e00f816c893709f422d80dd1ce91186230803a80c73dfc01d400782be001c008806300f108f614b828c82a308f40a84495847a40c2246c23d1f390a1e11e828686a308f41a84291847a0a420d6c23d0359026611e809880cb08f403243b9847a0ee201ac23d0069122611e868888fb08f45304477847a1fd2237c23d21bd11ae11e8f78813708f404d4469847a414a231c23d0ae9115e11e8b38889b08f4597444b847a26ca223c23d166d10fe11e8ab0887b08f45994433847a2d02216c23d1675103e11e8b4287e308f449643ef847a28721efc23d15b90f7611e89b4878308f455943a3847a2cf21ccc23d15bd0e1611e8b4486d308f45a44321847a1a7218fc23d12e10c6611e892a85e708f449842d3847a2392163c23d15c90b0611e8a9c857b08f456d42b5847a245a152c23d15c10a3611e869484c708f434d4261847a26f212bc23d1371085e11e89ba842b08f44db4211847a267a0f1c23d137d077611e82b4839308f45a841c7847a2d3a0d5c23d168d05c611e8ae682b7186c10b4153847a1a5a0a0c349007503ce5f4803a81cb08f40e340a986ae3d9401d40a58a8a115c03a81ab0f1e196438f407f87ae40fa034c5490a82017201dc20100762bc401d80a9040204145bd403b814a041401d89a100fe246403480f10076268408980f301520fbc06e8dcf01ca128c09b809f014e02ac5e280f7816605b2072c91901ca2bb2079c0a501e620da03fc14f02a501a607b80690076053c4ca403b8272029401d814102b60a2c41f853b0e0637c41c88919220213ec03f415b828201a4485414182822bcc01d80691c822a7a0a0c105014b00ec0548945014a01a455f828b057e09045be40a5815202940a9814f139501a603480f782a602960f1803a80d301a40548af5029e251405280a9139603bc01d81190556037413e8e7508b62df2052c23d00d202a40a789cb128a2d7c04d8b7c80d300ec03480a507b6054c02180f700fe041457483c70282166c7c090f709963f6413e860f05a5050607b807f007602942a8870302e103de31a80f712ba246207bc03b04fa01a4052814101ee350c79b8aec82830b0401d40f787b6054c22e80430e0a1c1c70c8e870b3e037437c86030cba15f40e483c916622ba2052c0a5029e03da052c03b00d2029431a814080d301a41c280f7139105064ae89a080d32bcc11e8141128603bc441849f0c6a12cc3288119054a09cc10a8dd316de0fec22e82bd06d203a41068205088a01a41ef8256828308f42e3869d17f22bca07bc0ff0076044c18c80f715e503b60ad8aac815302a401d8141040203b44e3906903b903b601d81410c4a02a40768207119d03b601d8de70cca06fc0764141815200ec4e4894305e606fc0a040a98076053c0a980a9128611541008b79041309f42c041dd8402080a01dc23d0076054c0ee8b2d125211547b887490ea6083c59541dd847a2cac11e81dd0076054c0518ad9063e2aba0eec23d136200ec0a983db165500ee11e803b1642053c4d8892901362caa01dc23d03ba00ec2e18ccb087e257456c403b847a08040ee82090d2a00ea104c59b047a2cb40ee83dd04022cac34a8c2907462c920eec23d15b208f40ee81051659077611e814f136201fc10083c11652168436b82930e5e1eac5238b2a815302a40a9c23d02a608f457781dd02722dd45938119041202920eec23d02722dd459381dd1576114405241dd847a2ddc593828d16ee09845ba416b81560e62052c16b014a005a0b5c0a503ba084449f8b7704c20a241468aef157632d405c80bd02d63cdc5b5416b847a03ec43e8113094608340b5910b0156098a130c0e1127d08460ee80a9110e2224108894483bb02940ee80f704c10a7e11e869d000503de13e860f01ee191432889ef15dd03de11e82c71dae03da130c6651576242c4138825042309f407141dd847a08e4130827d02a20772052c0a5053e053c03f89c507e2272c3068fcf1eee26544d08497054a0c8413e80e504221bea1f8c201074616844e340a5814a0a7e0a788ce838f080434a40a5847a116c22e807f038e080434a8c29029e0fc44e589c7148e16843d48e57014a338a0e3c105029e268203fc07f16d20414575407f847a2d9c03f8b6312762c8c14f89c31d56071c5b0429f80fe053c5b1407f96ce01fc5b0860d184624ea03fcb6707f6128c49d860f08a63dc43a48e870ea62bac14f89c3022601fc2fd8b6901ba0aac207429f87b62d9a13bc1230111099611e8181031209920edc1db04ed08d614f823283b708d40ed4413801636f4209425d847a044c78f825c82db044c03c40db82da)))) (q (q (ReplayFast.packedGroup 6 0x55c02185830b8e127c07180ef001218d415780e304fa374c0698c271621017e25482350a9d016600e804310aa038c0778a651612016406e8e910d921b346ea8779081240dc588859b00be03a407383ba803b002409c89a3135a029407183d10146052a004c1570272038c25280090fae26b40528017015e03c400e8137090e04540ba854500ea0f5c2ea810f0ef905d6252846107ce0e240c982eb004503c607180dd04fa183c20290c2814b160c0ab813901c602944d180f101de01cc343865903f102960718157015e15f409c8009002e2cc44d280a507ce037c1c582ab05ce037479c89a682b7038c09c80a301e200240a5c1bf12dd03c60df8a0c814703c42a3833280b304e400b800915fe0f442c180a3206e01642cd90f71f02132c20081df197d028e57f83d101c603bc3be82690d8606fc50b80731d423e842a980b3161208d40ba405980122bfc2c183d10272005c81b859b1f02100487b84cb013e077c16c822f01a5002609c801701c603bc00480750f460db402c8b08801311841f380a3025a0494004800d094a0e2423f838b1dc6168c2e3814b0c6a12cc18483650889052e77180db020e09e4106815b007a05040df83bc8013028c25284b305ce012c10b8193001a002421a80db0382122c0ea815b0295002625280090c6a12cc1c94193842e18d425980fd020e05f623d844507fe08da051c4a50c6a12cc00e800d015e04dc04b8177022a0bac01182050145055e09c82c70422055c01b8043057a04ec0be80e314ca061602c83de82fb11840be82e7207504ee16380e301ba04b40be860f080a1e3c36a879b07ce0b9c09d838b08ce0f0a0bec17d01c504ee07180ef1efa04ec1ef80b30952377a0becf210731055e163813907b6084209cc6350b8e0ac40a7848903ee03fa088c3570325043e1348723073501b630683f90c52371477985bd0f0601b418a82dd04aa0bfc18440f18ea63a1c51940e380e23f8449282b504fa27ac0df88e281c30aac0898016816b0a5c00140a3820e111204bc471090604da00fc27d003d013e17383e90715007e00f8925014600da00fc0b5006e013c00f80f1012e05341ac842901ba0a2470390850b6a28a200fc0b5006e119407080f1012e053408984a30472216c55683590ea203743868e07026e0aec10e80ab014e0a2400f40e1806e03844658465135a1f543ec80e281c300dc2538d61124902f6057802e816b00dc05a891f13f62ab205ac0371f6a0a144924037962e0a9401b8aa71242116c13e860f0c7d00de4908b17016a284c01b817d017226a412c846b0c1e3cdc23a864d161a3b3c761814d0f1e01c205cc139002d02d658b82a504fa183c4f580718402000a01bc9211632211c42582a5006e00a44d4403792422c5c22d8b1902260a9442480e11e6e411c26a8b0d09323c7c05e80b915f6083415540058272005c14582bf0e0637c456780b501661bf40ab87071d0e1c143938391048242dc088810f08da119c0868803027208e401b8ebd070e113c03880c9018a001457f80af07ce31740ba81dc800b0dc41b7850305aa001201bc49f01ba04dc04f82ab15fe0f441b8836f0a060b5401b869f0e22061417141759612170c09fc4a9075d01ee0a686da809f000c22a82088007013c0ca800302e9013e0ca81a900f60f1409f804f0c962c1a03dc04f040604fc197807b01fe06540d48f3d0e8e375417c804f017202f410684bd161d0be60278113055604fc57e804f065e03fc059813f032a06a43258b0705f211f2197c1bf009e080c488813f0c9606540d48b07142a0f147348e891e790cb601d905706110b2628482c882eb05d42034195829e013a0bac04f029e06a41018175027f013c20f814f0641013e02781a9027e06520c9c4a9075504fe0c9804f809e04fc20342718b8638e41d480b304e212a2186c4af0619025604a823a865711242474001832200020eac4a503a9094e023825286270c4c1fa42f586260bd217dc31305f50bde18982f686170c4c2b0403b869a00ea184c34700750bbe177803a860f0cdc01d42ed867200ea173c2e700750bae175803a85d30cec01d42e1865e00ea14cc32d00750a3e195803a842f0ba401d420f867e00ea103c3310075074e19e803a83930d0c01d41ab866a00ea0c1c3410075053622f803a820f0c2c01d40db861200ea027c13f029a013c488828b0355013e0a681071636080c04d8afd109e03bc79b8b0f093611740279085082e007410285f90306036a0d5cf191635064e1908420829b26ac09fc105020f04fc0838203092e374c25e861501de1cdc4f2879b1cb504fe09f814d091a0a34394414d8406085c08380ef0a9600ea083c107080e046409f810703561174101821701de053414681c9091a30a4312860f12d603741bb41078406064c08388ab115200a45d14107827e1174101820f020e03943948299007629941474107827e081c10180ef020e1e2c01d410784fa04fc101820f040e074c1f08307020e0aec2cd870305c20eba0e9c203041e0bb40e9828e85db22444478028851f227c450802883a7074c2128a76841f04fc1038f191759081e22e8203051e0a345d6804305da1ca414c803b14ca2e6a0c9c9e50406278c3128206827f109c0d4813f02eb11547b887490ea6053410781c8827f05d409f8193081504fe0ba813f0299) (q (ReplayFast.packedGroup 6 0xae407b802f05ea117402584131c0d00e66358c97018a30d2005c49f01ee002c28d812f029e009c044816109960ae410081bf03ca079c0f481eb104609ec0734027808e02f2005c0f70072042c0448201037e002c082830b03ca208c08d8027006201d4471410b808e02bc17b400b8072127c07b810b05ee0bd400580470096136c15c8290821706fc411820101ee02bc0a7808903ca079c09181e90996039e08d830b073e00c40d6403981ee080401c837305e2039c0df830a81cf02bc044814f0006003422e8e07093e12bc2658125037e079c09181eb1046046c11f812b025208cc1f2403988ba381c09680f708ba381c025802f09b6039c2658277044200e207fc45d025a381a009c01301ce067a007c145001d03ee1598262801f052400740eb896a03aa07bc1bf1c5103ce191841d065102560fe828c804f01340ec8c0f004e304c32c823a809b08ec01380f31825009e0138bfd03962fb411d822f17ce025409181ba804f03dc026851b004e2fb411d822f1bde10445f340f7804e0252026c027012a388460480ff004e303c07d804d0be23052026cc0d17da000c2e48c1103e207dc5fa80310e322f82013c0ff03ae0134604802702150136026823b1bb603da026c3630216302402681bf2131042e07f8c0f03ae2f6c046803302b103fe0ec8ed5012903ee6058c0d18120c5c0a040f797ce0a741128c0281e708c45f640eb895e005a074c0af0b1d037e32582628107003c07d811306aa0012034c00f01f6044c041819702460d52014c3c707b22542007c14f001e044c002802908d2054a014c02904e5019e08183f30431003e0028123001d016e6258bf3019633e2007c00f02263d9c0a7812d00ce012401e800500b602241238355023e08e4060820103ee07bc1f9810301e5003e0338049025a044c0368089052a01a40df800506aa046c00740a39ad2359c2e48d6a80cf01a403380d70107028c002406987c60012033c26b1ecd016e08980e701d2003412d404580ce0a5c0418067008a0c841468125061a01463288004808b019c001804505ce0d8c028852d03b207441eb8d9918d233e40348d2c80a301142068f9300ce0b9c06f8045081a019c00182e7010603a41fd805100b607640e883d70f5e36646cf8cf91a5a0b44617405b800614c402d834f07ae36841158bd501d6089c6a2405b80060f5c6b2405180ce0c4400180510a6e10ec31b81d9069e016a028c52f07ae31a45ea8155036a08640628c94808b020c07484a10806019c006836318663b8c738820d029a014407b80ff0c6216c4001832107ae366468a8c691b2215242a090090066011207fc4e3030209940c48e33043d03de25080831ce2053461980670a5a037e29380de81e7368468a8c2f1b3e0b2467c40df8bca11bc001830b07ae07640e881b10845020e041806681b7097c002407988c2117417d4067837e0804057838b1c52022406f84e3001a201c155847f08f20d6c02581e703d207ac0f2812300f23b3c7a280db0c62019c31b8633051a0d4206dc04b06160ba47df82e701a9019e02584d70a6e019c06d820d05f503c66488c8d0b92323a077c1d706d503b62548235022207dc66540e385520012055c46109520cb2052c1050009028e15382e480f70b9c619406d82460012031c4cd037a118202cc0db0075013e144841b000900a63288152803f2d5c002401d848e0012004c47305950016027801f000a0804004801f01c600a422d801d0006016404d8aa10f460f9c03180f3154a125c30680af05560fdc08684870e6609c46f88f7d1545018e0278029003e038c077849a80b3007c0318028803f080400f4037813e02ac05380f71335007e004801f1322038c02c804e803f000c071804f0052007c0a7817f029500a6004804f1556007c014814f135900a60278009155600161008003000a038a004c029002e0074004873900050026004801c805301b400e807b094a038c0a7803708aa03fc0598113055602bc14b82d701ba3dc40518b09078a0c041f4802904da2c4416e832a8147038c0a7803708aa01ec08982ab01ba3dc4202874880db01b4001407b81c6013c03d8aff003a053c01b84551ee2124c3a38e19141611aa03dc01d00da000c79f801d029e00dc071845501fe02cc828806d00060f3c3a886c51f421d243a987471c321d14085849101f618d4259848108a201ec6f2835305fe1094222814d0416038c50b8a110c1a36e203dc645009e3b9c584406d82720072031c3db006d013e00e804f001201c2027c04f006e0b1c160814f0422010c15e8201000612b4071806d08c20f9c031406d8402000c79780e2809f038c16382c11ea2013c071406380da04ec0798398809f3c9402784a30731013e071845b1ee23c943a4807b073100a6057804e803b01c42e3828d003a05c416380e3005200dc24f814f0422010c15e805f06960612014c0e3058e086c6d9401d8b8e0a34071801d005201640718017135e127c1be87a300bf0f9c0314029803a171c14680e30c4a158c834802900b3053c07680368053005c24f8461099a0f9c11a89a31a7a269200ec6ed163e3ad45558029003a26b2014c0e30226053c01b8db30e8a11441288f1e803b214c42b802901c500260048139002d002600e800901c6016457f80a50f46056c02f83c715ed016602c8461003a) (ReplayFast.packedGroup 6 0x16e00580070402000c016821901e201bc06283fd039e07ec0b9826280af00940038056805b0094003802d00af0ebc1d6813f0b7610bc187835f05ee00bc26f851b050500b60a7800b005a01b40fd405598f60314626402d805a002c1008003037e001c07b828903ce016c02b83ef063e0154169405783ce00b400581bf000e03dc02b405b83ce00b400581bf000e03dc02d805780ce33dc63b8ccd19a6149402b81b90de61aa40bd823900e706646704067805a12bc0058025040206fc00380670a220c2c14c807903a608640c7807280cf03dc00381bf001600b40f384af0402000c33a80670a92064423082e100e72f04684824d0331019e0058007005a06fc6cb8d13191a357c695852500ae06e437986a902f608e40cc405b837e079c144802d00160804001800701ee012c02d88c7072202dc35e80cf18f631dc6488c7d118a034202dc1bf03ce0a24016800b0402000c00380f700aa016c3818e9d014a25e202dc289057d01561c880b70d7a033c63d8c77192231f446283ca809725d44758a2f20d200141548a30805b002c1008003037e001c1eb83d1078e04fc03681fb0512053c00282a9054200b40238975146227dc2154047857e1c0c3838e87008e234c4ab8dbb1219011e039810101ba0b0c56089cd13ee2e12016c3dd07de11341f8840f07820b9c1d3844f0859002e00281ef000e0804001802d07ae04fc1ec83c7004a06fc07b800b0a5a14d4816804a801707b40f2824703de001c1008003005a0f5c09f83d9078e057c01281bf01ee40b4023804b0a22002a025c03b086211841818263023604a4516404787ae057c07b810704fe04840b182130a2e008c0538088805b011c3658005008e02bc00380470432012c0f6815f004a0154717814d005a002a02ac04703be08040df8511020a0a3403e404b83da07bc1008003037e001c03b8075015e021c0828485075a369c4748d3d11d5011e07b81e50112145c0f681ef02be0094100804700aa016c025800480b707b40af81870016001202ac0f70112145c0af838106ea0a6c00282b7048e035c02a8011023208b202ac1210139011e0f281ed008d012e28b8e2f07f60adc1a281210add011e002834505710096012804703da012c2008053810e0012012c047004a144410081bf01ee136418582eb000a048c2c78088804b012c012804185860012012c04b008e014c00382010006010402a83d7043205440124055837e03dc003820100060214020805b09520d240338321004b01040238025000e03dc02a405b8096011c0df80f7000e080400180850012010401283a90692019c190805580b6345402a8d98810b012c02080470cea0f5c1758085095200241d4408587b20f1c1e88053170101ae262819e809f03647df8132805b14b402c400b82ba021a003c0070996002c0038307051e0bb40d580f700d600b409e818d095e05e4094402d809e06fc005800707da0c1c016807d8006046c051402d837e002c003814f009e08d41d980f70b3607d40f58089013e00b43e78f630ff500b6005828f0356001c257849f07ce08d403580f7009e022401683ed024e02c423d807d016211ec04283790009021606c801c80d70214003814f09020fec21b8439009e002c00383ed00060c1c14782ed035606fc04b806b008e029c12981cf09be0dfc0f981f707aa07341ce81ac812f120421b905b03da07940f883d5039a06b2042c481010a07b40f281cd0009021600580f705da0c1c09e406b809e002c17680f7012e0224025816103860ed2029c3c90009013e005800707ce0fb424f84af00a6013c00240538a2e0fec17e810a809f04642b7403198f22fcc0628c4a8057079c015400780da001a015c1c302c205b400b400781ee04340278443000e002c18382ed040207c40fa83f30b8600c41318d0f0056362c6458c2102ce33ba018c0f7021a00c2027c0f70402013c07a8016809f0034005828f01ee043410083f30762121c2398419209e06fc18382ed0356013c06f805305de01ac6ed813703be000c00b8f1f010a09240cc80a280d739dc106806b01f2005a06fc00b01ee080400183070a2e146c1d282291b56196478e404f801608040018007060e07b40278517064236246c685c91b15013e005828f01ee043410083f3076207b402982ef009d014e24384731f8a094c09b402b99aa30046978c7f1a0a00ac02982c4809f005c10080f50239001e06f8005009e0a240e68485090204641f18345056e0b9407b810d000e002c14781bf04020fcc2b783b10112030405f816b042610ac1db849481bf0014027828901ee043401881f7039a194c10083f3038a146c0448263025a076a018c51709a5001e00b80f700160c1c1768007027a17c407a803103d6043406f83f281eb07a4060810d07e500c6005830705da03dc003813d0be203ec005830705da03dc003813d0be20a3c0fd86cf02c2070c06f83f305d6008c07a806a800f00c4005828f02be08040f781f103ca07b400b86cf021e044c1f98007076205ac2398136821f03dc086c0af06f60222018c18d00160c1c17680f7021a00c400b800f04b904360f680e682170fec7e2809681cf01a400b400b8402002c07b831302d202bc1bd808903ce07a40f58f5508823d9c00b40bd976a2ecc0628bb68017002c28b837b099600bc013849f0096))) (q (q (ReplayFast.packedGroup 6 0x1c201fc0710006403201ecf8500e100e62d08070806f160c03840318006115a017c003089900b6001844a8043000c223401f800610fa00ec0030879006e1e68070802f0f44038401587b201c2009c0030631003e052807107b20f440078003084e10f2007c07107ae0ecc24f8461002a1332004c069006e1002002c257000610f402181c6800706fc0018071014a0052001c00f093a01c4002800300be0f5c4118009043201dc03f88ee801f005c0078001029e07d400d400f801e02bc001838b016a053c00982b300d205da007c00f02263c7c0578003037e06640d0401b81ce0382002c005000602bc00e8089008e0e2a002c0b500361294002823d003e017c0d7803c803f00140d78005002e003c12e401d815e001400180f702de05da00dc005003606bc0cc401b80e214340028003003a006c22080fd004206cc00f8309001a0b9c175838301aa01aa010c50d005e0134002801d0036092c00182430e6200042d1401d8c6a007401e824308c20abc016401f8a1a00fc293801e8037143400d852b099e00760d78004803718d4259850d02f9003e089800f055500260018cda800b01c4002804f07ae000c00481f70221002603680050072149c001800900410016036804f07ae0f1c020801b000602bc05480a50002168c01a801d01b600c47d281bf002e01ec00283f1085a0f7420783c1050e0e5a002c289014a0d8c002804a809f000c05280151ac9011e0f58000800702bc0014005808e0012026c5c701d101262e3886a808b171c0b4403f8b8e3fc201ec5c7061500ee2e3829e80730e54002403585b60012018c1e1000900be2e384d8805b171c244402b8b8e3892014c5c72171009e2e3909c804b171c852402397f20012010c5c70b89007613a80048037046400240158b8e0a32009c5c704c5002e15380048007000c1f3800b002306fc411400b8006002c0df820107ce0c2c1f380070961002e26580038022005400980e10092005c0758069028e00d40018183000e068c87580811e463c3a001c00707d2000c1b1801b017a0764045800b007207d400e400b840e083c0d285130016111200ec5c909f234cc6c9809318dd006e1f480fa8027005400980e10022022400b8069006a007400d8030803b0fa4003836303920c846788c4b19aa33fc04684fd0cc1005602b80e08027005c0b280e1002a004c044401b856612aa00ac05501c1004e00981bf00d200d415982ad095604c41118dc304ba34ea008c005094a001c100831306ae0e3c14a801702260aac0348149002200f43d78015061e006c747859b051215f400183b3054617443ba877d1c9e39bc1348e950cde258c7498ad280370d5c28081ff07fe02b2008c4a5000e08041898357071e005c08982ab00d2052400884ab0cee19f42ab4011802e044c155806902920a2406e84a5000e08041898357071e15f400183b303b2074401880110a7217541e9877d0efe09a4391870d003a0c9c748801a803b01a4144807500370afc179401186c600e400885410a920174630831b17bd004e00b82a700d1004669480211801002e294855a80131294057829b0829000600380f7037e0804012801103d2000425780090016118410b80ed029e02bc85780890536004c02c803b020e030c00d8004802706fc1008025002207cc0f480010012002c14c80f7015e022414d8217093a017c173846109ce08f404a8305073a0354200400b81ee002c17d8517015e0222005c00307ae03dc24e84af0166001c16e83fb05e230a422e802701120a6c005814f1046086403a87b5118e0b4c04a8013036a0a04011806b11d6075402283a1038223c2005c3d7077e1afc03b85491de203ca004c001002207a401280f7001200bc17b85170a3603fc0444009800212bc00881e9004a08040df800701ee1184004849f029e42bc005803b065a0fec01480c30122007404440298a220184659855a803b045c66f400b886a041c0618091022e0224711886b220d0026008800709520ea4000846106ba11fc05f80bb004a06fc040803b0156002c004800d0419002e2888001002212bc0128201037e04b437c84e70502046c02780ee800300440f9800103d2080400b80830182050c15581028003054400881e903e6002c10081bf000e03dc5e98bd519f208ac68a8d9f003a34b435286f3000236646b2861d04623682008c02d002e00ac01680250402000c0df800713aa00441eb83c707b204fc1d18f6700520a241598109173100460df8025005602040df8007040200b40128011002a05b4159825d04c63592015c02d001608040df803f009a00ac0fd8017056612d42888007028e156c1318bd3196500ae016802500550136026803f0a2200b401282010006001c07b83d707a20f1c1ec813f17021314057838d0112002402bc01700ab079c034404d807e00b40058201000606fc00380f703be01541eb83c707b204fc516804d00ae032c61d818f1879015e5f282cf17c1013606380c9009a0b3c5ef4055801607440fd81df007e06fc00380f7043206740cd805500b601dc0c782e905322eec5dc8ce1049a01ca01fc02d001608040df800701ee00fc0ef81d100ae086433a819d0336015402dc7bf011e0234620405780060f5c1e383d9027e28b4190813c807f00b40058201000606fc00380f7034e015c02d83c7007d) (ReplayFast.packedGroup 4 0x5411a80370c8e10cc02b83eb0015005624f866501ca0182009c4cb000e3092007c009093e053c332862501360394030804707ba013c11a400d800a0022005c00906d2026c10a4009801209f401d800904fa003c024831c80130024005814f0059002e05280310012191c009800f0062127c01080e50c4a013c23084cd046a00bc01c804d00963a9c1494009803a0054249802102a2114c64d87450e8e1d247278e190ea6183c38b803d003e008c02a4005801600240248037002e05446b48005022612d40a88d65000e0034251802b007d00360e38151070a0094127400981720022005c04902a20c92004c0090016003424c801b19361d1c70c80370cb6191401a400d8c1e0022005c4990036002464d87490ea61d1c70c87451c9e114c0218499014a078c307803c8013002413080a513ce09f402f40098036126400680350016002201fcf23186601140a640018a2e00fc0004049837e046a015c515004a0fec015400380e2000c024404580060114038406180c601c201dc03b00e1017e1b3807080bb000c04c405b8006019202cc003077201c202bc5b300e101560018476805701c4001802a809f158c038404d946e01c2025c6d700e1011e69e8070805301c4001802880872ffc038404180060d82013c003004e01c2012c003004a)) (q (ReplayFast.packedGroup 3 0x32002c001005206fc41180050031003600381b70489002e0018033004e1bcc70181d904ce142c1718403212a0332003c003001a132c21040058a1a062a001c0070006001402e805100a5001e001800501c60172002c14f0019000e001800d029e016a001c009000a00240038003046a003c02384328007004400140078012001c33280e5002e127c0a784cd1b3a30a423080590a9a002a003c0030cca0394003814f001615f409a400f8012053c04d804707b9001e013849f08ba30a487380410c3200fa001c009093e053c332800f00ea039403080370026131c0038c3705be002c01f90b50005003e004800f029e) (ReplayFast.packedGroup 1 0x12005c0048003000200dc13e80d28003000c13e8009000e00140ef826f00020b340e880a10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25690 : (runProg 6 (evenMask 217) (s25690,get4 s25690 0) p25690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h29 h62 h64 h76 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4326 u22 22) u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5358,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6817 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4608,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u78 Z1548 78),(R Z5489 u22 22),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2323 109),(R Z7127 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3252⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4962 u22 22) u76 76),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),(R Z5731 u29 29),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z7485 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z972,(R Z5213 u22 22),Z972,Z972⟩,⟨Z1986,Z5818,Z1986,Z1986⟩,⟨(R u62 Z2745 62),(R Z7793 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4470 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1305 u90 90),Z5384,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),(R Z6862 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨(R u8 Z251 8),Z4659,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1609 87),(R Z5655 u29 29),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),Z7193,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨(R u109 Z663 109),(R (R Z5007 u29 29) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,Z5753,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z7587 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨(R u88 Z1026 88),(R Z5259 u29 29),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2022,(R Z5857 u124 124),Z2022,Z2022⟩,⟨Z2795,(R Z7842 u64 64),Z2795,Z2795⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4524 u29 29),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1383 u28 28),(R Z5450 u22 22),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2239 107),Z6895,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u87 Z346 87),Z4720,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),Z5680,(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7282 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R Z749 u16 16),(R Z5025 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1881,(R Z5771 u124 124),Z1881,Z1881⟩,⟨Z2640,(R Z7711 u64 64),Z2640,Z2640⟩,Z3722⟩,⟨⟨(R u87 Z1070 87),Z5277,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u8 Z2056 8),Z6378,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2832 87),(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4558,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5469 u22 22),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z7021 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u26 Z469 26),(R Z4940 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1754,(R Z5712 u29 29),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7447 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5048 u76 76) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,Z5796,Z1939,Z1939⟩,⟨(R Z2679 u124 124),(R Z7755 u28 28),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3799⟩,⟨⟨Z1140,Z5303,Z1140,Z1140⟩,⟨Z2080,(R Z6738 u28 28),Z2080,Z2080⟩,(R u88 Z2873 88),Z4222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4346 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1238 88),(R Z5363 u29 29),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2177,(R Z6841 u28 28),Z2177,Z2177⟩,(R u26 Z2956 26)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4619,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1572,(R Z5494 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z7144 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3262⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4992 u76 76),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),(R (R Z5735 u29 29) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z7525 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z982,(R Z5217 u22 22),Z982,Z982⟩,⟨Z1991,(R Z5825 u124 124),Z1991,Z1991⟩,⟨Z2772,(R Z7811 u64 64),Z2772,Z2772⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1315 26),Z5393,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2224 43),Z6870,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z282 78),Z4677,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1613 87),(R Z5659 u29 29),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7226 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3322⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5012 u76 76),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1863,Z5757,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7617 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩,⟨⟨Z1030,(R Z5263 u29 29),Z1030,Z1030⟩,⟨Z2043,Z5865,Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R Z7851 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4534 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1390,(R (R Z5455 u22 22) u29 29),Z1390,Z1390⟩,⟨(R u43 Z2243 43),Z6940,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u8 Z360 8),(R (R Z4922 u22 22) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u80 Z1663 80),Z5693,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u80 Z2480 80),Z7398,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3433⟩,⟨⟨(R u80 Z758 80),(R Z5032 u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1886,(R Z5776 u124 124),Z1886,Z1886⟩,⟨Z2647,(R Z7732 u64 64),Z2647,Z2647⟩,Z3760⟩,⟨⟨(R u87 Z1083 87),(R Z5282 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2060,(R Z6598 u64 64),Z2060,Z2060⟩,Z2841,(R (R Z4110 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1497,(R Z5474 u22 22),Z1497,Z1497⟩,⟨(R u45 Z2306 45),(R Z7026 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z503 78),(R Z4944 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1769,(R Z5717 u29 29),Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z7455,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨(R Z930 u90 90),(R (R Z5055 u76 76) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1959,Z5801,Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R (R Z7765 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3813⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z5315 u22 22),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2087,Z6758,Z2087,Z2087⟩,(R u88 Z2881 88),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4357 u22 22) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R Z5367 u29 29),Z1254,Z1254⟩,⟨Z2201,(R Z6845 u28 28),Z2201,Z2201⟩,(R u26 Z2962 26)⟩,⟨⟨(R u65 Z221 65),Z4635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1591,(R Z5499 u22 22),Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z7160,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3310⟩,⟨⟨(R u45 Z633 45),(R Z4998 u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1830 107),(R (R Z5740 u29 29) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),(R Z7551 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z993,(R Z5247 u29 29),Z993,Z993⟩,⟨Z1995,Z5834,Z1995,Z1995⟩,⟨(R Z2782 u126 126),(R Z7822 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4504 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1325 26),Z5402,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2229 107),Z6874,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z296 u72 72),Z4692,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1617,Z5664,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3339⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5016 u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1869,Z5762,Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z7629 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩,⟨⟨(R u88 Z1034 88),Z5268,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,(R u87 Z2820 87),(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4540 u29 29),Z88,Z88⟩,⟨Z1395,(R (R Z5460 u22 22) u29 29),Z1395,Z1395⟩,⟨(R u43 Z2247 43),Z6965,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4929 u76 76),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u80 Z1670 80),Z5698,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2495 49),(R Z7410 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3439⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5037 u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1890,(R Z5783 u124 124),Z1890,Z1890⟩,⟨Z2652,(R (R Z7740 u28 28) u64 64),Z2652,Z2652⟩,Z3764⟩,⟨⟨(R u88 Z1125 88),Z5287,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u8 Z2065 8),Z6618,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R (R Z2864 u24 24) u64 64),(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4578 u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1514,(R (R Z5478 u22 22) u124 124),Z1514,Z1514⟩,⟨(R u109 Z2314 109),(R Z7036 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨(R u43 Z522 43),(R Z4951 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1774,(R Z5721 u29 29),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z7473 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩,⟨⟨(R Z934 u90 90),Z5198,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1967,Z5806,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7776,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3821⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z5320 u22 22),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R Z2098 u72 72),Z6790,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u88 Z2886 88),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4365 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1299,(R Z5372 u29 29),Z1299,Z1299⟩,⟨Z2205,Z6850,Z2205,Z2205⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1600 87),(R Z5505 u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7169 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5003 u29 29) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1850,(R Z5746 u29 29),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z7558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨(R u88 Z1020 88),Z5253,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2017,Z5846,Z2017,Z2017⟩,⟨(R Z2786 u126 126),(R Z7836 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4520 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R Z5446 u22 22),Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R Z6883 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u87 Z340 87),Z4706,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),Z5671,(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),Z7263,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3378⟩,⟨⟨Z724,(R Z5021 u76 76),Z724,Z724⟩,⟨Z1876,Z5767,Z1876,Z1876⟩,⟨Z2628,(R Z7695 u28 28),Z2628,Z2628⟩,Z3712⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5272,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2052,Z6326,Z2052,Z2052⟩,Z2827,(R (R Z4077 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4544 u29 29) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,(R Z5465 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z7003,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u65 Z446 65),(R Z4933 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5708 u29 29),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z7435,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z5791,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u124 124),(R Z7745 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3774⟩,⟨⟨(R u88 Z1134 88),Z5298,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u8 Z2069 8),(R Z6710 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2868,(R Z4211 u29 29)⟩⟩,⟨⟨⟨Z161,Z4589,Z161,Z161⟩,⟨Z1518,(R Z5483 u22 22),Z1518,Z1518⟩,⟨(R u109 Z2319 109),(R Z7081 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R u107 Z556 107),(R (R Z4958 u22 22) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1780,(R Z5726 u29 29),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z7478 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3564⟩,⟨⟨Z960,Z5207,Z960,Z960⟩,⟨Z1979,(R Z5811 u124 124),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z7783,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3829⟩,⟨⟨(R u87 Z1190 87),(R (R Z5324 u22 22) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113),Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4330 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5359,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2155,(R Z6829 u28 28),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4610 u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u78 Z1553 78),(R Z5490 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2324 109),(R Z7132 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3258⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4963 u22 22) u76 76) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1801 43),(R Z5732 u29 29),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),(R Z7488 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨(R u87 Z979 87),(R Z5214 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1988,Z5819,Z1988,Z1988⟩,⟨(R u62 Z2748 62),(R Z7795 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4472 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1312 26),(R Z5387 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2221 43),Z6863,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u8 Z260 8),(R Z4664 u124 124),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1610,(R Z5656 u29 29),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7200,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3319⟩,⟨⟨(R u109 Z664 109),(R (R Z5008 u29 29) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1860,Z5754,Z1860,Z1860⟩,⟨(R u49 Z2579 49),(R (R Z7596 u28 28) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3658⟩,⟨⟨(R u88 Z1027 88),(R Z5260 u29 29),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨Z2804,(R Z7845 u64 64),Z2804,Z2804⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4528 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1387,(R (R Z5451 u22 22) u124 124),Z1387,Z1387⟩,⟨(R u107 Z2240 107),Z6896,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z348 u72 72),(R Z4726 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u88 Z1656 88),Z5681,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u80 Z2476 80),(R Z7286 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3397⟩,⟨⟨(R u80 Z752 80),(R (R Z5026 u76 76) u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1882,Z5773,Z1882,Z1882⟩,⟨Z2642,Z7719,Z2642,Z2642⟩,Z3756⟩,⟨⟨(R u87 Z1071 87),Z5278,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2057,(R Z6530 u64 64),Z2057,Z2057⟩,(R u87 Z2833 87),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R Z5470 u22 22) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z7022,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u26 Z473 26),(R (R Z4941 u29 29) u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1755,(R Z5713 u29 29),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7448 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨(R Z2680 u124 124),(R Z7757 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3800⟩,⟨⟨Z1146,(R Z5307 u124 124),Z1146,Z1146⟩,⟨Z2081,Z6742,Z2081,Z2081⟩,(R u88 Z2876 88),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4348 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1240 88),(R Z5364 u29 29),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2178,(R Z6842 u28 28),Z2178,Z2178⟩,(R u62 Z2957 62)⟩,⟨⟨(R u1 Z195 1),Z4620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1578,(R Z5495 u22 22),Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R Z7151 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4993 u76 76),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1819 107),(R Z5737 u29 29),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R Z7526 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z986,(R Z5218 u22 22),Z986,Z986⟩,⟨Z1992,Z5827,Z1992,Z1992⟩,⟨Z2776,(R Z7814 u64 64),Z2776,Z2776⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1316 26),Z5396,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2225 43),Z6871,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u78 Z290 78),Z4679,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1614,(R (R Z5660 u29 29) u124 124),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7238 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨(R u78 Z703 78),(R Z5013 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1864,(R Z5758 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z7618,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3682⟩,⟨⟨Z1031,(R Z5264 u29 29),Z1031,Z1031⟩,⟨Z2044,(R Z5867 u124 124),Z2044,Z2044⟩,⟨(R Z2813 u23 23),(R Z7852 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4535 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,(R (R Z5456 u22 22) u29 29),Z1392,Z1392⟩,⟨(R u43 Z2244 43),(R Z6945 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u8 Z366 8),(R (R Z4926 u29 29) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u80 Z1667 80),Z5694,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u80 Z2481 80),(R Z7401 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3434⟩,⟨⟨Z776,(R (R Z5033 u76 76) u124 124),Z776,Z776⟩,⟨Z1887,Z5778,Z1887,Z1887⟩,⟨Z2648,(R Z7735 u28 28),Z2648,Z2648⟩,Z3761⟩,⟨⟨(R u88 Z1122 88),Z5284,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u8 Z2062 8),(R Z6600 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2843,(R (R Z4112 u76 76) u124 124)⟩⟩,⟨⟨⟨Z139,Z4572,Z139,Z139⟩,⟨Z1509,(R Z5475 u22 22),Z1509,Z1509⟩,⟨(R u45 Z2309 45),(R Z7030 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4945 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1770,(R Z5718 u29 29),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z7459,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩,⟨⟨(R Z931 u90 90),(R Z5193 u22 22),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7767 u28 28) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3816⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5316 u22 22) u29 29),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2089,(R Z6763 u64 64),Z2089,Z2089⟩,(R u88 Z2882 88),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4358 u22 22) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,(R Z5368 u29 29),Z1292,Z1292⟩,⟨Z2202,(R Z6846 u28 28),Z2202,Z2202⟩,(R u62 (R u26 Z2964 26) 62)⟩,⟨⟨(R u65 Z225 65),Z4636,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5500 u22 22) u124 124),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7161,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4999 u76 76) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1837,(R Z5742 u29 29),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z999,Z5248,Z999,Z999⟩,⟨Z1996,(R Z5836 u124 124),Z1996,Z1996⟩,⟨Z2783,(R Z7831 u64 64),Z2783,Z2783⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1326 26),Z5407,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2230 107),Z6875,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨(R u87 Z1618 87),Z5665,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7248 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3357⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5017 u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1870,Z5763,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z7631 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩,⟨⟨Z1035,Z5269,Z1035,Z1035⟩,⟨Z2049,(R Z6026 u64 64),Z2049,Z2049⟩,Z2821,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4541 u29 29) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1407,(R (R (R Z5461 u22 22) u29 29) u124 124),Z1407,Z1407⟩,⟨(R u43 Z2248 43),(R Z6991 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z406,(R Z4930 u76 76),Z406,Z406⟩,⟨(R u88 (R u80 Z1671 80) 88),Z5701,(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨(R u49 Z2500 49),Z7417,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3460⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5038 u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u45 Z1892 45),Z5785,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,(R Z7742 u28 28),Z2664,Z2664⟩,Z3765⟩,⟨⟨Z1127,(R Z5289 u124 124),Z1127,Z1127⟩,⟨Z2066,(R Z6670 u64 64),Z2066,Z2066⟩,(R (R Z2865 u24 24) u64 64),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4580 u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1515,(R Z5480 u22 22),Z1515,Z1515⟩,⟨(R u109 Z2315 109),(R Z7052 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3238⟩,⟨⟨(R u43 Z531 43),(R (R Z4954 u22 22) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1775,(R (R Z5722 u29 29) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2520 113),Z7474,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3521⟩,⟨⟨(R Z957 u23 23),Z5199,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z7777,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3825⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z5321 u22 22),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R Z2099 u72 72),(R Z6792 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u49 Z2902 49),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4366 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1301 u90 90),Z5373,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2206,Z6851,Z2206,Z2206⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1602,(R (R Z5507 u22 22) u124 124),Z1602,Z1602⟩,⟨(R u109 Z2356 109),(R Z7172 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u109 Z657 109),(R (R Z5004 u29 29) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,(R (R Z5747 u29 29) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7560 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3652⟩,⟨⟨(R u88 Z1021 88),Z5254,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2018,Z5849,Z2018,Z2018⟩,⟨Z2787,Z7838,Z2787,Z2787⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4521 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1371,(R Z5447 u22 22),Z1371,Z1371⟩,⟨(R u107 Z2236 107),Z6886,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u87 Z342 87),Z4708,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5675,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R Z2457 u16 16),(R Z7264 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3380⟩,⟨⟨(R Z746 u16 16),(R Z5022 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨Z2633,(R (R Z7696 u28 28) u64 64),Z2633,Z2633⟩,Z3713⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5273,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u8 Z2053 8),Z6328,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2828 87),(R (R Z4078 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4550 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1444,(R Z5466 u22 22),Z1444,Z1444⟩,⟨(R u43 Z2252 43),(R Z7008 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z455,(R (R Z4934 u76 76) u124 124),Z455,Z455⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5709 u29 29),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z5792,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2676 u124 124),(R (R Z7747 u28 28) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3793⟩,⟨⟨(R u88 Z1135 88),Z5299,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2076,(R Z6721 u28 28),Z2076,Z2076⟩,Z2869,(R Z4212 u29 29)⟩⟩,⟨⟨⟨Z165,Z4592,Z165,Z165⟩,⟨Z1519,(R Z5484 u22 22),Z1519,Z1519⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3244⟩,⟨⟨(R u107 Z557 107),(R (R Z4959 u22 22) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1781,(R Z5727 u29 29),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z7479,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3569⟩,⟨⟨(R Z962 u23 23),(R Z5210 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1981,Z5813,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7785,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩,⟨⟨(R u87 Z1200 87),(R Z5326 u22 22),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2930 113),Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4332 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5360 u124 124),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2175,Z6833,Z2175,Z2175⟩,(R u62 Z2947 62)⟩,⟨⟨(R Z190 u72 72),(R Z4612 u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u78 Z1559 78),(R (R Z5491 u22 22) u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),(R Z7135 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3260⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4965 u22 22) u76 76),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u43 Z1802 43),(R Z5733 u29 29),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),(R Z7500 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R u87 Z980 87),(R Z5215 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1989,Z5822,Z1989,Z1989⟩,⟨(R Z2757 u22 22),(R Z7796 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3859⟩⟩,⟨⟨⟨Z35,Z4477,Z35,Z35⟩,⟨(R u26 Z1313 26),Z5389,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2222 43),(R Z6868 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4672,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1611,(R Z5657 u29 29),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7201 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3320⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z5009 u29 29) u76 76) u124 124),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1861,Z5755,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z7599,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩,⟨⟨(R u88 Z1028 88),(R Z5261 u29 29),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2032,(R Z5861 u124 124),Z2032,Z2032⟩,⟨Z2808,(R Z7848 u64 64),Z2808,Z2808⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4532 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1388,(R Z5453 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6898,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3105⟩,⟨⟨(R u8 Z354 8),(R Z4728 u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u80 Z1657 80),Z5683,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u80 Z2477 80),(R Z7289 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3399⟩,⟨⟨(R u80 Z755 80),(R Z5028 u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1884,Z5774,Z1884,Z1884⟩,⟨Z2645,(R Z7722 u64 64),Z2645,Z2645⟩,Z3758⟩,⟨⟨Z1077,Z5279,Z1077,Z1077⟩,⟨(R u8 Z2058 8),(R Z6561 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2834,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5472 u22 22),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),Z7023,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨(R u26 Z475 26),(R Z4942 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1756,(R (R Z5714 u29 29) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7451 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z883,(R (R Z5051 u76 76) u124 124),Z883,Z883⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R (R Z7758 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z5309,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2083,(R Z6747 u64 64),Z2083,Z2083⟩,(R u88 Z2879 88),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1245 88),(R Z5365 u29 29),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2196,(R Z6843 u28 28),Z2196,Z2196⟩,(R u62 Z2958 62)⟩,⟨⟨(R u1 Z200 1),Z4632,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1579,(R (R Z5496 u22 22) u124 124),Z1579,Z1579⟩,⟨Z2329,Z7158,Z2329,Z2329⟩,Z3298⟩,⟨⟨Z618,(R Z4995 u76 76),Z618,Z618⟩,⟨(R u107 Z1827 107),(R Z5738 u29 29),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z7538 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z989,(R (R Z5219 u22 22) u124 124),Z989,Z989⟩,⟨Z1993,Z5828,Z1993,Z1993⟩,⟨Z2779,(R Z7816 u64 64),Z2779,Z2779⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1317 26),Z5398,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2227 107),Z6872,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z291 78),Z4680,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1615 87),(R Z5662 u29 29),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7239,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5014 u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1866,Z5760,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7622 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3683⟩,⟨⟨(R u88 Z1032 88),(R (R Z5265 u29 29) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2046,(R Z5870 u124 124),Z2046,Z2046⟩,(R u87 Z2817 87),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4536 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R (R Z5458 u22 22) u29 29),Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z6953,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4927 u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u88 (R u80 Z1668 80) 88),(R Z5695 u124 124),(R u88 (R u80 Z1668 80) 88),(R u88 (R u80 Z1668 80) 88)⟩,⟨Z2482,Z7405,Z2482,Z2482⟩,Z3436⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z5035 u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1888,Z5779,Z1888,Z1888⟩,⟨Z2649,(R Z7737 u28 28),Z2649,Z2649⟩,Z3762⟩,⟨⟨(R u88 Z1123 88),Z5285,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2063,Z6610,Z2063,Z2063⟩,Z2846,(R Z4118 u76 76)⟩⟩,⟨⟨⟨Z141,Z4574,Z141,Z141⟩,⟨Z1510,(R Z5476 u22 22),Z1510,Z1510⟩,⟨(R u45 Z2310 45),(R Z7033 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z512,(R Z4946 u76 76),Z512,Z512⟩,⟨Z1771,(R Z5719 u29 29),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7460 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨Z1964,Z5803,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3817⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z5317 u22 22),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2092,(R Z6783 u28 28),Z2092,Z2092⟩,(R u88 Z2884 88),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4359 u22 22) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1293,(R Z5369 u29 29),Z1293,Z1293⟩,⟨Z2203,(R (R Z6847 u28 28) u64 64),Z2203,Z2203⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u65 Z226 65),(R Z4640 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1598 u23 23) u29 29),(R Z5502 u22 22),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,⟨(R u45 Z2334 45),(R Z7162 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5001 u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1841,(R Z5743 u29 29),Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z7556 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨Z1005,Z5249,Z1005,Z1005⟩,⟨Z2006,(R Z5840 u124 124),Z2006,Z2006⟩,⟨(R Z2784 u126 126),(R Z7832 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4514 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1327 26),(R (R Z5443 u22 22) u29 29),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2232 107),(R Z6877 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u8 Z305 8),(R Z4698 u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1621,Z5668,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7255 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩,⟨⟨(R u78 Z714 78),(R (R Z5018 u76 76) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1874,Z5764,Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R Z7632 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩,⟨⟨Z1042,Z5270,Z1042,Z1042⟩,⟨Z2050,(R Z6098 u64 64),Z2050,Z2050⟩,(R u87 Z2822 87),(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4542 u29 29) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,(R (R Z5463 u22 22) u29 29),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R Z6999 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z434 65),(R Z4931 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5702 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7422 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5039 u76 76) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1904 45),(R Z5787 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2670,(R Z7743 u28 28),Z2670,Z2670⟩,Z3769⟩,⟨⟨(R u88 Z1132 88),Z5291,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u8 Z2067 8),(R Z6672 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R (R Z2866 u24 24) u64 64),(R Z4209 u29 29)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4586,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1516,(R Z5481 u22 22),Z1516,Z1516⟩,⟨(R u109 Z2316 109),(R Z7072 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3239⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4955 u22 22) u29 29) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1778,(R Z5724 u29 29),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z7475,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3524⟩,⟨⟨(R Z958 u23 23),Z5201,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1975,(R Z5808 u124 124),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7781 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R Z5322 u22 22),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R Z2100 u72 72),(R Z6796 u28 28),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2921 113),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4367 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1302 u90 90),Z5375,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2212 43),(R Z6855 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z244,Z4656,Z244,Z244⟩,⟨Z1605,(R Z5653 u29 29),Z1605,Z1605⟩,⟨(R u109 Z2357 109),Z7191,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u109 Z659 109),(R (R Z5005 u29 29) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,(R Z5749 u29 29),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7563 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩,⟨⟨(R u88 Z1022 88),(R Z5255 u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2020,(R Z5854 u124 124),Z2020,Z2020⟩,⟨Z2790,(R Z7839 u64 64),Z2790,Z2790⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4522 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1381 u28 28),(R Z5448 u22 22),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2237 107),Z6887,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z4712 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5676,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7271 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R Z747 u16 16),(R Z5023 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨Z2636,Z7703,Z2636,Z2636⟩,Z3715⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5274 u124 124),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2054,(R Z6346 u64 64),Z2054,Z2054⟩,Z2830,(R (R Z4079 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4554,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5467 u22 22),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2269 107),Z7010,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z459,(R Z4936 u76 76),Z459,Z459⟩,⟨Z1731,(R Z5710 u29 29),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7443 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5044 u76 76) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5793 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,(R (R Z7753 u28 28) u64 64),Z2677,Z2677⟩,Z3794⟩,⟨⟨(R u88 Z1136 88),(R Z5300 u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2077,Z6725,Z2077,Z2077⟩,(R u88 Z2870 88),Z4214⟩⟩,⟨⟨⟨Z177,Z4602,Z177,Z177⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z5485 u22 22) u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2321 109),Z7101,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨(R u107 Z558 107),(R (R Z4960 u22 22) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1782,(R Z5728 u29 29),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7480,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩,⟨⟨(R u87 Z967 87),(R (R Z5211 u22 22) u29 29),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1982,(R Z5815 u124 124),Z1982,Z1982⟩,⟨Z2734,(R Z7786 u64 64),Z2734,Z2734⟩,Z3831⟩,⟨⟨(R u88 (R u87 Z1228 87) 88),(R Z5352 u29 29),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6808 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2934 113),Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4340 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5362,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2176,(R Z6839 u28 28),Z2176,Z2176⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4617,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5493 u22 22),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2326 109),(R (R Z7136 u28 28) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3261⟩,⟨⟨(R Z589 u28 28),(R (R Z4991 u29 29) u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1815 107),(R Z5734 u29 29),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z7521 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R u87 Z981 87),(R Z5216 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1990,Z5823,Z1990,Z1990⟩,⟨Z2770,(R Z7807 u64 64),Z2770,Z2770⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4479,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1314 26),Z5390,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2223 43),Z6869,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z281 78),Z4676,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1612 87),(R Z5658 u29 29),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7214 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3321⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5011 u29 29) u76 76),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1862,Z5756,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z7604 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨Z1029,(R Z5262 u29 29),Z1029,Z1029⟩,⟨Z2038,(R Z5863 u124 124),Z2038,Z2038⟩,⟨(R Z2809 u23 23),(R Z7850 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4533 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,(R (R Z5454 u22 22) u29 29),Z1389,Z1389⟩,⟨Z2242,(R Z6916 u64 64),Z2242,Z2242⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u8 Z357 8),(R Z4921 u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u88 Z1662 88),Z5686,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u80 Z2479 80),(R Z7292 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3432⟩,⟨⟨(R u80 Z756 80),(R Z5030 u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨Z2646,(R Z7729 u64 64),Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u87 Z1082 87),Z5281,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2059 8),(R (R Z6566 u28 28) u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2840,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4568,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5473 u22 22),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2301 45),Z7024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3229⟩,⟨⟨(R u78 Z492 78),(R Z4943 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1768,(R Z5716 u29 29),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨(R Z906 u22 22),(R Z5053 u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1956,(R Z5799 u124 124),Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R (R Z7762 u28 28) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3811⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z5311 u124 124),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2086,(R Z6754 u28 28),Z2086,Z2086⟩,Z2880,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z5366 u29 29),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2197,(R Z6844 u28 28),Z2197,Z2197⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨(R u1 Z206 1),Z4633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1582,(R Z5498 u22 22),Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z7159,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3299⟩,⟨⟨(R u45 Z631 45),(R Z4997 u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1828 107),(R Z5739 u29 29),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z7545 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z992,(R Z5221 u22 22),Z992,Z992⟩,⟨Z1994,Z5831,Z1994,Z1994⟩,⟨(R Z2781 u126 126),(R Z7817 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1324 26),(R Z5400 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2228 107),(R Z6873 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z293 78),(R Z4684 u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1616 87),Z5663,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7246,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3328⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5015 u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1867,Z5761,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z7626 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩,⟨⟨(R u88 Z1033 88),(R Z5267 u29 29),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,Z2819,Z3886⟩⟩,⟨⟨⟨Z87,(R Z4538 u29 29),Z87,Z87⟩,⟨Z1394,(R (R Z5459 u22 22) u29 29),Z1394,Z1394⟩,⟨(R u43 Z2246 43),(R Z6958 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4928 u76 76),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u88 Z1669 88),Z5697,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2490 49),Z7408,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3437⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5036 u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1889,(R Z5780 u124 124),Z1889,Z1889⟩,⟨Z2651,(R Z7739 u28 28),Z2651,Z2651⟩,Z3763⟩,⟨⟨(R u88 Z1124 88),Z5286,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u8 Z2064 8),Z6614,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2852,Z4190⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4576,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1513,(R Z5477 u22 22),Z1513,Z1513⟩,⟨(R u45 Z2311 45),(R Z7035 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z4949 u76 76) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1772,(R Z5720 u29 29),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7467 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩,⟨⟨(R Z933 u90 90),(R Z5197 u29 29),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1965,(R Z5804 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2713 113),(R Z7775 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3818⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z5318 u22 22),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R Z2097 u72 72),Z6787,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u88 Z2885 88),(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4360 u22 22) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1296,(R (R Z5370 u29 29) u124 124),Z1296,Z1296⟩,⟨Z2204,Z6849,Z2204,Z2204⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z227 65),Z4646,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1599,(R (R Z5503 u22 22) u124 124),Z1599,Z1599⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7166 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5002 u29 29) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1849,(R (R Z5744 u29 29) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z7557,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨(R u88 Z1016 88),Z5250,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2008,Z5843,Z2008,Z2008⟩,⟨(R Z2785 u126 126),Z7834,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4518 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5444 u22 22),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u107 Z2233 107),(R Z6880 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u8 Z309 8),(R Z4700 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1625,(R Z5669 u124 124),Z1625,Z1625⟩,⟨Z2435,(R (R Z7256 u28 28) u64 64),Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u78 Z722 78),(R Z5020 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1875,(R Z5765 u124 124),Z1875,Z1875⟩,⟨Z2626,(R Z7688 u28 28),Z2626,Z2626⟩,Z3710⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5271,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2051,(R Z6166 u64 64),Z2051,Z2051⟩,(R u87 Z2823 87),(R (R Z4064 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4543 u29 29) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,(R Z5464 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2250 43),(R (R Z7000 u28 28) u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4932 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5704,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7434 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),Z5789,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z7744 u28 28),Z2673,Z2673⟩,Z3773⟩,⟨⟨(R u88 Z1133 88),Z5292,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u8 Z2068 8),(R Z6698 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2867,(R Z4210 u29 29)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4588,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1517,(R Z5482 u22 22),Z1517,Z1517⟩,⟨(R u109 Z2317 109),Z7076,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3241⟩,⟨⟨(R u107 Z554 107),(R (R Z4956 u22 22) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1779,(R Z5725 u29 29),Z1779,Z1779⟩,⟨Z2522,Z7476,Z2522,Z2522⟩,Z3525⟩,⟨⟨(R Z959 u23 23),(R Z5205 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7782,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3828⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R Z5323 u22 22),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2101 u72 72),Z6800,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2924 113),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4368 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1304 u90 90),Z5381,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),Z6857,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z247,Z4657,Z247,Z247⟩,⟨(R u87 Z1607 87),(R Z5654 u29 29),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7192 u28 28),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3317⟩,⟨⟨(R u109 Z660 109),(R (R Z5006 u29 29) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1858,(R (R Z5751 u29 29) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7566 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩,⟨⟨Z1024,(R Z5258 u29 29),Z1024,Z1024⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨Z2793,(R Z7841 u64 64),Z2793,Z2793⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4523 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1382 u28 28),(R Z5449 u22 22),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2238 107),Z6888,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u87 Z345 87),Z4718,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z5679,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7279,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3394⟩,⟨⟨(R Z748 u16 16),(R Z5024 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1880,Z5770,Z1880,Z1880⟩,⟨Z2639,(R Z7704 u64 64),Z2639,Z2639⟩,Z3716⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5276,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2055,(R Z6348 u64 64),Z2055,Z2055⟩,(R u87 Z2831 87),(R (R Z4080 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4556,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5468 u22 22),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R Z7015 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z463,(R (R Z4937 u22 22) u76 76),Z463,Z463⟩,⟨Z1742,(R Z5711 u29 29),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z7444 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z5795,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),(R Z7754 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3795⟩,⟨⟨(R u88 Z1137 88),Z5302,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2078,(R Z6730 u64 64),Z2078,Z2078⟩,Z2872,Z4216⟩⟩,⟨⟨⟨Z183,Z4604,Z183,Z183⟩,⟨Z1547,(R Z5488 u22 22),Z1547,Z1547⟩,⟨(R u109 Z2322 109),(R Z7106 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3248⟩,⟨⟨(R Z559 u76 76),(R (R Z4961 u22 22) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1784,(R (R Z5729 u29 29) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z7482 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3609⟩,⟨⟨Z971,(R Z5212 u22 22),Z971,Z971⟩,⟨Z1985,Z5817,Z1985,Z1985⟩,⟨(R u62 Z2736 62),(R Z7790 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3832⟩,⟨⟨(R u88 (R u87 Z1229 87) 88),Z5353,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113),(R Z4304 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25690 ok25690)
