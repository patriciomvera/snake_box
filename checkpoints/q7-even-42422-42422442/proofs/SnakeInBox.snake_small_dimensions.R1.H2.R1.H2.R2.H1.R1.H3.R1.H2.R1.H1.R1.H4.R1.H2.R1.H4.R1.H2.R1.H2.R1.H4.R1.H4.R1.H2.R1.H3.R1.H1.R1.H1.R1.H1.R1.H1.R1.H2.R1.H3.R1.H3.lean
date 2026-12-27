import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080956277062172696) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 918833288083767348) (lf 130303739125925) (lf 130303739125925)) (node (lf 614427) (lf 1310776) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 10403029131) (lf 927833887449874460) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 87970057486344) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443547813) (lf 96768163708966) (lf 16443547813) (lf 16443547813)) (lf 3375425)) (node (node (lf 1261038683667218452) (lf 6715425577628246376478) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228309023) (lf 846773496364531724) (lf 4228309023) (lf 4228309023)) (node (lf 139104127393965) (lf 1062953972912341048) (lf 139104127393965) (lf 139104127393965)) (lf 3219847)) (node (node (lf 1035920284480454790) (lf 918828888426643500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 8707655917696434176020) (lf 112713566560397) (lf 112713566560397)) (lf 13724936103172250566708) (lf 13087801408))) (node (node (node (lf 1335443) (lf 589848) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 918834387595395126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1810637) (lf 1099005863165591656) (lf 1810637) (lf 1810637)) (lf 3375385)) (node (node (lf 112159649513604) (lf 13690830876) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 9127264264) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 108807751488355205487820840) (lf 9002812842170206535722) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391821)) (node (node (lf 1302559) (lf 11275272232) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 9002866868873060663308) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507192058063) (lf 15570796648) (lf 132507192058063) (lf 132507192058063)) (lf 1597464)) (node (node (lf 57727649128485) (lf 12080382004) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556239) (lf 129752305074196) (lf 61028197556239) (lf 61028197556239)) (lf 13872496543863466164280) (lf 98962489499700))) (node (node (node (lf 11074084997) (lf 918834384642424856) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607913) (lf 1080976068271931468) (lf 132504104607913) (lf 132504104607913)) (node (lf 1892581) (lf 9002776810074652622884) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 5436219407) (lf 131948912115740) (lf 5436219407) (lf 5436219407)) (node (lf 35737953542169) (lf 747685508469276684) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449960491) (lf 8707664940288851722288) (lf 7449960491) (lf 7449960491)) (lf 3162467)) (node (node (lf 319523) (lf 918826689403387944) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9529917454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722499121) (lf 134156257230956) (lf 62129722499121) (lf 62129722499121)) (lf 13087211548)) (node (node (lf 128104447385737) (lf 12885884992) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 936839992696242214) (lf 6510223439) (lf 6510223439)) (lf 2072701) (lf 112163273244748))) (node (node (node (lf 2751668233) (lf 8053850136) (lf 2751668233) (lf 2751668233)) (node (lf 31339638579237) (lf 13959323728) (lf 31339638579237) (lf 31339638579237)) (node (lf 7047258181) (lf 1044925280483213348) (lf 7047258181) (lf 7047258181)) (lf 3326257)) (node (node (lf 15944596496389) (lf 6641584558137745408030) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532353863706) (lf 846766899294666764) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 110016824881924623630630988) (lf 9003074054247129382960) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3285391)) (node (node (lf 125906229469349) (lf 131952938975276) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532530700077023240) (lf 6493992585651732906004) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1085498367919587504) (lf 918828887084392492)) (node (node (lf 26941055131685) (lf 17046683744) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107839694) (lf 96767761121328) (lf 16107839694) (lf 16107839694)) (lf 14093884496544902529118) (lf 6442680344)))) (node (node (node (node (lf 1106053) (lf 810742494416699416) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 1080962874132398132) (lf 103915728511141) (lf 103915728511141)) (node (lf 2056413) (lf 127555966599272) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 11476787339) (lf 1144006672784883740) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 1098966279136378888) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449944167) (lf 107763280150566) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 2080612379) (lf 819742001653530654) (lf 2080612379) (lf 2080612379)) (node (lf 106115691372703) (lf 96766418878476) (lf 106115691372703) (lf 106115691372703)) (node (lf 9298240007368015970476) (lf 15570108472) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539325)) (node (node (lf 26940786663461) (lf 927836087681400876) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 7010564470111323176980) (lf 114912724033677) (lf 114912724033677)) (lf 16980549813) (lf 786467))) (node (node (node (lf 872488965) (lf 16912449560) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 1080969471201968192) (lf 35737416605737) (lf 35737416605737)) (node (lf 778319) (lf 15973220462) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 112161729912964) (lf 983068) (lf 112161729912964) (lf 112161729912964)) (node (lf 12752183474) (lf 130851011411976) (lf 12752183474) (lf 12752183474)) (node (lf 108807751488355205353373736) (lf 1098971775351849002) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424599)) (node (node (lf 10551960982613777367054) (lf 7084360464600666636328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304816) (lf 127552744914956) (lf 106115624304816) (lf 106115624304816)) (node (lf 1080995317913796814) (lf 16376103028) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 10939531288)) (node (node (lf 31339370061833) (lf 139650057355316) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967695) (lf 792723705108496420) (lf 131405666967695) (lf 131405666967695)) (lf 8523849851) (lf 1135014320561684532))) (node (node (node (lf 13221601413) (lf 105561169854488) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1135039055815114848) (lf 1466419) (lf 1466419)) (node (lf 1876131) (lf 846773497975144484) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 5436219401) (lf 1135019264605519900) (lf 5436219401) (lf 5436219401)) (node (lf 66524279119897) (lf 87970325921804) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906726059) (lf 1044931877552980016) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 1368227) (lf 1134999473396383784) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 738678309751390228) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13577312604388730732592) (lf 1144021518340046878)) (node (node (lf 8560081976655523119240) (lf 16107044936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192781) (lf 11141382182) (lf 62128917192781) (lf 62128917192781)) (lf 139105067245805) (lf 131954482479200))) (node (node (node (lf 79791760605869319544422404) (lf 1144046255204073496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412517) (lf 846753704886501384) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315693605) (lf 1062952877159186468) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 10182836931262867980292) (lf 774706002158518302) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100905971885) (lf 90169349013516) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104396091627) (lf 103366038847538) (lf 139104396091627) (lf 139104396091627)) (lf 3178869)) (node (node (lf 8412490009117514285188) (lf 6715425585324827770924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 8707601874500905631764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7852679219) (lf 94566053412899)) (node (node (lf 59926403964965) (lf 16912449656) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443285653) (lf 1098975076840013872) (lf 16443285653) (lf 16443285653)) (lf 140204511707326) (lf 139646432673816)))) (node (node (node (node (lf 1597573) (lf 927836086473162776) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 1080962874669400116) (lf 130304812916909) (lf 130304812916909)) (node (lf 2056347) (lf 1062953976402378814) (lf 2056347) (lf 2056347)) (lf 3293453)) (node (node (lf 1946263563) (lf 918828887084204060) (lf 1946263563) (lf 1946263563)) (node (lf 1098981675319574676) (lf 747672308692598792) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15638257831) (lf 792726996664057898) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 10671579283) (lf 94569274638376) (lf 10671579283) (lf 10671579283)) (node (lf 139650863194294) (lf 97865930522636) (lf 139650863194294) (lf 139650863194294)) (node (lf 69826572574799) (lf 12752224318) (lf 69826572574799) (lf 69826572574799)) (lf 3441023)) (node (node (lf 31339370061863) (lf 1080958476622889004) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629901) (lf 855765297222058004) (lf 130306960629901) (lf 130306960629901)) (lf 8121147495) (lf 1335416))) (node (node (node (lf 1409392645) (lf 98960878764056) (lf 1409392645) (lf 1409392645)) (node (lf 7583703085) (lf 105561170116672) (lf 7583703085) (lf 7583703085)) (node (lf 1585320401457348688) (lf 8560036937906308562980) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077)) (node (node (lf 113259295359110) (lf 98964099989532) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772813337) (lf 6272559594774731063308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1080992019110461608) (lf 8707718980185845383210) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3318163)) (node (node (lf 855771900802187406) (lf 810740298346299432) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1597507) (lf 738678309348737038) (lf 1597507) (lf 1597507)) (node (lf 62129856946281) (lf 114362363281476) (lf 62129856946281) (lf 62129856946281)) (lf 138551552344088)) (node (node (lf 97318121824421) (lf 12214599734) (lf 97318121824421) (lf 97318121824421)) (node (lf 130855776895118) (lf 1062939682751217700) (lf 130855776895118) (lf 130855776895118)) (lf 8523833459) (lf 918839888039215168))) (node (node (node (lf 1006706695) (lf 8053653528) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 9127485448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990891) (lf 9002803831672416895012) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 1225023082331209736) (lf 8053850140) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 66524279021593) (lf 1044923083876270092) (lf 66524279021593) (lf 66524279021593)) (node (lf 15772246187) (lf 936852088397889584) (lf 15772246187) (lf 15772246187)) (lf 3309929)) (node (node (lf 29140078370853) (lf 9372080988917983051816) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912794631) (lf 87970862792724) (lf 6912794631) (lf 6912794631)) (lf 132507192074449) (lf 1080956277062393896)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 103365502828586) (lf 6510223433) (lf 6510223433)) (lf 139104664395965) (lf 1144052856904466556))) (node (node (node (lf 11275411590) (lf 10603446300) (lf 11275411590) (lf 11275411590)) (node (lf 64325255864341) (lf 78074452492296) (lf 64325255864341) (lf 64325255864341)) (node (lf 15906709733) (lf 104464611000356) (lf 15906709733) (lf 15906709733)) (lf 3178809)) (node (node (lf 1677910023) (lf 98966650126366) (lf 1677910023) (lf 1677910023)) (node (lf 138551150149804) (lf 765688906225369100) (lf 138551150149804) (lf 138551150149804)) (node (lf 132507057823949) (lf 12617924658) (lf 132507057823949) (lf 132507057823949)) (lf 3342709)) (node (node (lf 10846928731713944436742) (lf 819749695013699628) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928551710733) (lf 6567806583544469602324) (lf 59928551710733) (lf 59928551710733)) (lf 137455330025650) (lf 1144021519279570988)) (node (node (lf 59926672416781) (lf 819754094670823476) (lf 59926672416781) (lf 59926672416781)) (node (lf 679959) (lf 1044932980823097394) (lf 679959) (lf 679959)) (lf 3187075) (lf 819741997224149016)))) (node (node (node (node (lf 1597575) (lf 1144008871808172056) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 864791188845625398) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510321693) (lf 1044949473497514064) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 5167751181) (lf 12080021532) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 846773496096096264) (lf 1499191) (lf 1499191)) (node (lf 66528037642313) (lf 9002803834970951778346) (lf 66528037642313) (lf 66528037642313)) (lf 3408201)) (node (node (lf 10478164980977407000588) (lf 11274879016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 936852085981970444) (lf 175926223028280) (lf 175926223028280)) (node (lf 13503584177088541573222) (lf 1071971073140834384) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 94560953065496)) (node (node (lf 57728185999399) (lf 105565196386356) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 12617678868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528440393785) (lf 17046683715))) (node (node (node (lf 4630683653) (lf 98964099989528) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 112158239719496) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 876645) (lf 765702100364902436) (lf 876645) (lf 876645)) (lf 3490079)) (node (node (lf 3288457229) (lf 1144014369366392860) (lf 3288457229) (lf 3288457229)) (node (lf 31339772715033) (lf 8707529812508821061644) (lf 31339772715033) (lf 31339772715033)) (node (lf 131957033566376) (lf 129753781469226) (lf 131957033566376) (lf 131957033566376)) (lf 3473761)) (node (node (lf 1319070) (lf 819747497601056808) (lf 1319070) (lf 1319070)) (node (lf 1614019) (lf 10738581518) (lf 1614019) (lf 1614019)) (node (lf 62129856913457) (lf 129756331606096) (lf 62129856913457) (lf 62129856913457)) (lf 13086818332)) (node (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412361) (lf 792724804620124198) (lf 53331750412361) (lf 53331750412361)) (lf 16980599019) (lf 131954482479176))) (node (node (node (lf 9597689991) (lf 1080976068271767576) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 1310815) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929278100447367282850) (lf 8707664933691781955620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 12013707411) (lf 1144046255204073500) (lf 12013707411) (lf 12013707411)) (node (lf 8254906411) (lf 6272631652368769122316) (lf 8254906411) (lf 8254906411)) (node (lf 68727060930637) (lf 104465416306736) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 11543314476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 1062937482922655764) (lf 57729259970569) (lf 57729259970569)) (lf 132507057856689) (lf 94568939323436)) (node (node (lf 1053936882281627786) (lf 13825212494) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131955422773452) (lf 1062942981286101034) (lf 131955422773452) (lf 131955422773452)) (lf 1139548161054572732) (lf 98959536390168))) (node (node (node (lf 2885787659) (lf 1144001175226662940) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995749) (lf 747685508200841224) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 31337759301653) (lf 131951999451166) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592287) (lf 9002776796880513089548) (lf 4362592287) (lf 4362592287)) (node (lf 132507057627309) (lf 9003074055346641010738) (lf 132507057627309) (lf 132507057627309)) (lf 3424633)) (node (node (lf 100616656707719) (lf 94564443029548) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 93468420816916) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867061) (lf 12214255651)) (node (node (lf 97318390292621) (lf 864790092555223092) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422855913029654) (lf 114359947362360) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3285391) (lf 810740295393411096))))) (node (node (node (node (node (lf 90117) (lf 92367030124568) (lf 90117) (lf 90117)) (node (lf 103915460059277) (lf 9371864822732938641460) (lf 103915460059277) (lf 103915460059277)) (node (lf 1007643) (lf 104466222415934) (lf 1007643) (lf 1007643)) (lf 3178761)) (node (node (lf 11476770955) (lf 92365419511836) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 103364831543304) (lf 134702322573461) (lf 134702322573461)) (node (lf 15369543845) (lf 1044926379994841126) (lf 15369543845) (lf 15369543845)) (lf 3408193)) (node (node (lf 1261038683667218440) (lf 810734799177547806) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341879) (lf 7010555458514021908492) (lf 8523341879) (lf 8523341879)) (node (lf 9298240007368016167116) (lf 1098982770468175928) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 8855355984270085161004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871693) (lf 9002803822876323872788) (lf 130305886871693) (lf 130305886871693)) (lf 16980549875) (lf 1597512))) (node (node (node (lf 1597587) (lf 786456) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 927841586850152502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2072797) (lf 15570567272) (lf 2072797) (lf 2072797)) (lf 3408153)) (node (node (lf 918828891447050372) (lf 13825064988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 12617580552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 108807456308923179341512744) (lf 97867943788586) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 138549740404776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691323553) (lf 104463000387596) (lf 106115691323553) (lf 106115691323553)) (node (lf 140203907735759) (lf 1071986466303623276) (lf 140203907735759) (lf 140203907735759)) (lf 107214463729688)) (node (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 134150351650836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1693419988264484920) (lf 107214464090164))) (node (node (node (lf 13221568645) (lf 100062001020952) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011240) (lf 1135019264605683788) (lf 131953275011240) (lf 131953275011240)) (node (lf 1925349) (lf 93469494558756) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 3288440841) (lf 112156629106716) (lf 3288440841) (lf 3288440841)) (node (lf 66524816023605) (lf 765699906978791436) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040960235) (lf 9002812845468741419056) (lf 16040960235) (lf 16040960235)) (lf 3195235)) (node (node (lf 352291) (lf 8855355982071061905448) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 12617629710) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129454063665) (lf 13087522846)) (node (node (lf 128104984289417) (lf 138551351017536) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965263) (lf 1044926383753330726) (lf 7583965263) (lf 7583965263)) (lf 14020088513050675347548) (lf 1135019269370642508))) (node (node (node (lf 4899151881) (lf 138546787385368) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579221) (lf 720652915320127496) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047258149) (lf 1062939679261130788) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 29139004497941) (lf 7084306415907579953182) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557138605) (lf 7010501415318493364236) (lf 106115557138605) (lf 106115557138605)) (node (lf 110016824881924623630630956) (lf 129754184122416) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342703)) (node (node (lf 99517413499013) (lf 11543707692) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077006856) (lf 6567779561946705330196) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1085498367919390896) (lf 918841537910636588)) (node (node (lf 26941055131661) (lf 16107110512) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107839692) (lf 103365905481776) (lf 16107839692) (lf 16107839692)) (lf 14093884496544902398014) (lf 131948911755288)))) (node (node (node (node (lf 1138821) (lf 819749693805658136) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 98964100350004) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810587) (lf 129754989854828) (lf 1810587) (lf 1810587)) (lf 3178765)) (node (node (lf 11476885643) (lf 11543085084) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 10738532360) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047274535) (lf 127554489745446) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 237595) (lf 864777994706092062) (lf 237595) (lf 237595)) (node (lf 140200686117047) (lf 801717703244398604) (lf 140200686117047) (lf 140200686117047)) (node (lf 9298226494919463764140) (lf 1099008059235991608) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359103)) (node (node (lf 31338833174565) (lf 927836089292013612) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 8707664924895688933396) (lf 130306155323533) (lf 130306155323533)) (lf 16443547829) (lf 786499))) (node (node (node (lf 1409359877) (lf 17046683672) (lf 1409359877) (lf 1409359877)) (node (lf 3288703017) (lf 1144019866924679232) (lf 3288703017) (lf 3288703017)) (node (lf 1040479) (lf 16375873652) (lf 1040479) (lf 1040479)) (lf 3391773)) (node (node (lf 1171471) (lf 16912449564) (lf 1171471) (lf 1171471)) (node (lf 12752183462) (lf 846754804666581004) (lf 12752183462) (lf 12752183462)) (node (lf 132506789404841) (lf 11408965674) (lf 132506789404841) (lf 132506789404841)) (lf 3359067)) (node (node (lf 105014166282383) (lf 810740296735686696) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115624304800) (lf 9003074034455920082956) (lf 106115624304800) (lf 106115624304800)) (node (lf 1144046262788374734) (lf 9003074061943710777406) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 13087014936)) (node (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 130855844045002) (lf 801730904363253796) (lf 130855844045002) (lf 130855844045002)) (lf 8389615731) (lf 1144021519816441908))) (node (node (node (lf 11074183301) (lf 1144019866924613656) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 138546787582048) (lf 3691421747) (lf 3691421747)) (node (lf 1925351) (lf 7010555471708161441828) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1225023080049508360) (lf 113256140750876) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737953443865) (lf 103364831576076) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846282987) (lf 1062946276330897456) (lf 16846282987) (lf 16846282987)) (lf 3178857)) (node (node (lf 1400995) (lf 9298239969427482083368) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 747685509006147604) (lf 5302198343) (lf 5302198343)) (lf 132507192107241) (lf 13087604776)) (node (node (lf 1044928033423917192) (lf 983112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223437) (lf 792727003643379754) (lf 6510223437) (lf 6510223437)) (lf 139105067245757) (lf 13087211616))) (node (node (node (lf 92368171745412) (lf 139646433427480) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987412501) (lf 76974940848136) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852564549) (lf 12617809956) (lf 7852564549) (lf 7852564549)) (lf 3408183)) (node (node (lf 12147925125) (lf 7527046288075924013086) (lf 12147925125) (lf 12147925125)) (node (lf 105565801316524) (lf 91268860657676) (lf 105565801316524) (lf 105565801316524)) (node (lf 139104127639757) (lf 1062947375842525234) (lf 139104127639757) (lf 139104127639757)) (lf 3195253)) (node (node (lf 8412526037914533249156) (lf 810742497369554988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 9002749779680795328532) (lf 13893214411) (lf 13893214411)) (lf 16846332147) (lf 94568939716652)) (node (node (lf 59926403964941) (lf 17046683768) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184144532) (lf 11812470832) (lf 134155184144532) (lf 134155184144532)) (lf 17114710206) (lf 774706000279355416)))) (node (node (node (node (lf 1138823) (lf 94564442800152) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 9372026952319524274228) (lf 130304007577741) (lf 130304007577741)) (node (lf 137453719077018) (lf 12751994942) (lf 137453719077018) (lf 137453719077018)) (lf 3457297)) (node (node (lf 1946263557) (lf 1080958476085461020) (lf 1946263557) (lf 1946263557)) (node (lf 1098977826827436180) (lf 93467615510536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16040911015) (lf 846773498377797674) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 10671579275) (lf 98967321215016) (lf 10671579275) (lf 10671579275)) (node (lf 139650796011678) (lf 855760899175546892) (lf 139650796011678) (lf 139650796011678)) (node (lf 69826438324303) (lf 13154877508) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 26940786663433) (lf 9372026947921477763116) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 1062930883168108564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147447) (lf 1597560))) (node (node (node (lf 2483134469) (lf 918833285130780696) (lf 2483134469) (lf 2483134469)) (node (lf 4362477609) (lf 9372026958916594040896) (lf 4362477609) (lf 4362477609)) (node (lf 193520556818524) (lf 91270471270436) (lf 193520556818524) (lf 193520556818524)) (lf 3522845)) (node (node (lf 113260302033034) (lf 864791188308672540) (lf 113260302033034) (lf 113260302033034)) (node (lf 66524279136309) (lf 6493920523659648335884) (lf 66524279136309) (lf 66524279136309)) (node (lf 1080992019110461608) (lf 104465013653546) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375457)) (node (node (lf 104464343359630) (lf 8855247895680004816936) (lf 104464343359630) (lf 104464343359630)) (node (lf 565315) (lf 747685508603494414) (lf 565315) (lf 565315)) (node (lf 62129856946257) (lf 127556503011396) (lf 62129856946257) (lf 62129856946257)) (lf 139651063988248)) (node (node (lf 92919941079177) (lf 131953610063926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1098968479770247204) (lf 1712209) (lf 1712209)) (lf 1040507) (lf 112155286896675))) (node (node (node (lf 2617319431) (lf 138546787188760) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 9395920908) (lf 133602945179827) (lf 133602945179827)) (node (lf 1925315) (lf 96768029491236) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 1204243) (lf 138546787385372) (lf 1204243) (lf 1204243)) (node (lf 94298575369917379513745432) (lf 1062937482385784844) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1941613) (lf 1062952877964492848) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 24741763391493) (lf 98967589650476) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259987013) (lf 103364831641620) (lf 57729259987013) (lf 57729259987013)) (lf 132507192074417) (lf 1135014319756378152)) (node (node (lf 10994736873683535806474) (lf 13691191372) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965257) (lf 882798996190953514) (lf 7583965257) (lf 7583965257)) (lf 139104127525053) (lf 86863432089624))) (node (node (node (lf 11275411588) (lf 86866250678300) (lf 11275411588) (lf 11275411588)) (node (lf 64324987297813) (lf 720657313366704136) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443580645) (lf 107763145932836) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 3691192343) (lf 10603790366) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898681516) (lf 846770197829599244) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 132507057823917) (lf 8707718984583891894322) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 10847144912192706764834) (lf 7527091331768779194412) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928820162629) (lf 765693304271880212) (lf 59928820162629) (lf 59928820162629)) (lf 2007157) (lf 12080021539)) (node (node (lf 59926403915789) (lf 819754096281436212) (lf 59926403915789) (lf 59926403915789)) (node (lf 974919) (lf 1062947379332612146) (lf 974919) (lf 974919)) (lf 3195139) (lf 86867861291032)))) (node (node (node (node (lf 1204363) (lf 12080021528) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 7527136373262611120182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8389369933) (lf 1098992669026058320) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 42334217805837) (lf 12214255644) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 7010555456314998652936) (lf 31339772796967) (lf 31339772796967)) (node (lf 66528037642281) (lf 96768432144426) (lf 66528037642281) (lf 66528037642281)) (lf 3424585)) (node (node (lf 1279072873654468628) (lf 112161460944936) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 1062952875548573708) (lf 175926223028272) (lf 175926223028272)) (node (lf 13503521126143666995278) (lf 13960183888) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 94568939094040)) (node (node (lf 57727112241161) (lf 12080185396) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 104463537258516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528306077753) (lf 17047249022))) (node (node (node (lf 4630814725) (lf 1144013269854748696) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 131948912312392) (lf 106114751766697) (lf 106114751766697)) (node (lf 876647) (lf 846770199440212004) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 5435940877) (lf 105561169854492) (lf 5435940877) (lf 5435940877)) (node (lf 66524279136297) (lf 9002677717688710758412) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449976939) (lf 134151828045866) (lf 7449976939) (lf 7449976939)) (lf 3490145)) (node (node (lf 12886220958) (lf 864783493874843688) (lf 12886220958) (lf 12886220958)) (node (lf 1663171) (lf 90169483231246) (lf 1663171) (lf 1663171)) (node (lf 62129856716849) (lf 129757942218856) (lf 62129856716849) (lf 62129856716849)) (lf 112161125400604)) (node (node (lf 128104447402121) (lf 112163071557696) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 801732003874881574) (lf 62127843434569) (lf 62127843434569)) (lf 17114816755) (lf 13087211592))) (node (node (node (lf 11208302727) (lf 112158239719448) (lf 11208302727) (lf 11208302727)) (node (lf 1089970077883973778) (lf 792726998475997226) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1876069) (lf 9002812838871671652388) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 12013756563) (lf 138546787581980) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357364789274) (lf 6493992581253686394892) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 68727060930605) (lf 107763951239216) (lf 68727060930605) (lf 68727060930605)) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 112161729380396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 1098966279941685268) (lf 57729796874249) (lf 57729796874249)) (lf 132507057660081) (lf 107213927022636)) (node (node (lf 1053936882281627786) (lf 16107044960) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027440332) (lf 1098971778305130538) (lf 14027440332) (lf 14027440332)) (lf 1139548160517701820) (lf 100059182235672))) (node (node (node (lf 5033271307) (lf 11274616860) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 765699906710355976) (lf 103915996995733) (lf 103915996995733)) (node (lf 15906676933) (lf 792724797640802342) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 31337759301641) (lf 10604183582) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 93467883945996) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590605) (lf 129754318340146) (lf 139104127590605) (lf 139104127590605)) (lf 3449251)) (node (node (lf 127005875314855) (lf 1080958476085690412) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344237589254090412032012) (lf 6567833605142233874452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 112434676557187077582389300) (lf 12214362166)) (node (node (lf 130304007577771) (lf 98962489540660) (lf 130304007577771) (lf 130304007577771)) (node (lf 1007709) (lf 127554087092280) (lf 1007709) (lf 1007709)) (lf 3293443) (lf 864783491727163416))))) (node (node (node (node (node (lf 90119) (lf 1144006672784883736) (lf 90119) (lf 90119)) (node (lf 130304812884139) (lf 927840487338524724) (lf 130304812884139) (lf 130304812884139)) (node (lf 104576584825608356753915930) (lf 107764757299268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211529)) (node (node (lf 13624254603) (lf 92367030124572) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 1044923083607834632) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003074085041038983332) (lf 11140530214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440961)) (node (node (lf 1261038683667202056) (lf 810734802398773278) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8523341855) (lf 8707655913298387664908) (lf 8523341855) (lf 8523341855)) (node (lf 9298240007368016167084) (lf 12751192120) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 918828890037256236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 96766955749396) (lf 121510062301381) (lf 121510062301381)) (lf 139104664576181) (lf 13691805772))) (node (node (node (lf 7158066364012550996100) (lf 16107044888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 100063611977782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16980353229) (lf 1099008062188847212) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 112161729912970) (lf 786460) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015642841255) (lf 104462731952136) (lf 105015642841255) (lf 105015642841255)) (node (lf 108807751456828358694338600) (lf 855777391849963562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359055)) (node (node (lf 10551960982613777399830) (lf 139649252048936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557105825) (lf 107761535320076) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203773452495) (lf 15839232108) (lf 140203773452495) (lf 140203773452495)) (lf 13086818328)) (node (node (lf 57728185999397) (lf 12080578612) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 747687708834709540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1693419988130267192) (lf 1080971125033140276))) (node (node (node (lf 10000375941) (lf 100063611633688) (lf 10000375941) (lf 10000375941)) (node (lf 131954281685164) (lf 9298239989218691383372) (lf 131954281685164) (lf 131954281685164)) (node (lf 1990885) (lf 6567833613938326896676) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 5435924489) (lf 1080976068271767580) (lf 5435924489) (lf 5435924489)) (node (lf 31339638497305) (lf 792721504743063564) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846266603) (lf 97868346441776) (lf 16846266603) (lf 16846266603)) (lf 3228003)) (node (node (lf 417827) (lf 1080956277062631464) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 127552879132686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13577312605488510992464) (lf 918841536971112478)) (node (node (lf 792726454291169416) (lf 139650862661696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 1062940782262845478) (lf 53331750395977) (lf 53331750395977)) (lf 1711436586065756252) (lf 1144026468625399884))) (node (node (node (lf 4899282953) (lf 139646433230872) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864371) (lf 6051162634893771505672) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852630117) (lf 1098968476816965668) (lf 7852630117) (lf 7852630117)) (lf 3391797)) (node (node (lf 83417800140907063963435012) (lf 94568603549726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472885) (lf 8707601870102859120652) (lf 139101174472885) (lf 139101174472885)) (node (lf 110016382146554406048989228) (lf 130853695766576) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457393)) (node (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 738671706507608084) (lf 5302231115) (lf 5302231115)) (lf 1085498367650955440) (lf 94568939520044)) (node (node (lf 59926672416811) (lf 138554572243056) (lf 59926672416811) (lf 59926672416811)) (node (lf 680003) (lf 1044931881311469616) (lf 680003) (lf 680003)) (lf 17114808558) (lf 8053293080)))) (node (node (node (node (lf 1204357) (lf 94562832187416) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1135006070466150452) (lf 130304007577765) (lf 130304007577765)) (node (lf 2056395) (lf 134153036365940) (lf 2056395) (lf 2056395)) (lf 3195149)) (node (node (lf 13624500363) (lf 810742494416699420) (lf 13624500363) (lf 13624500363)) (node (lf 846776247694688404) (lf 738665109437841416) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7449927719) (lf 129753513033766) (lf 7449927719) (lf 7449927719)) (lf 3178821)) (node (node (lf 253979) (lf 1080950779504492574) (lf 253979) (lf 253979)) (node (lf 140200686117023) (lf 8707664920497642422284) (lf 140200686117023) (lf 140200686117023)) (node (lf 9298240007367613317292) (lf 15838576696) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3383707)) (node (node (lf 22542605918217) (lf 1080958476085887020) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 9002812830075578630164) (lf 121509793800333) (lf 121509793800333)) (lf 1135041812513980596) (lf 1597536))) (node (node (node (lf 2483101701) (lf 819754091852234776) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 9371864829330008408128) (lf 4362477613) (lf 4362477613)) (node (lf 778271) (lf 6494001601647080685604) (lf 778271) (lf 778271)) (lf 3440925)) (node (node (lf 5301854223) (lf 17046683676) (lf 5301854223) (lf 5301854223)) (node (lf 104465887019174) (lf 720657313635139596) (lf 104465887019174) (lf 104465887019174)) (node (lf 132506789388457) (lf 1062952877561839658) (lf 132506789388457) (lf 132506789388457)) (lf 3391835)) (node (node (lf 87971601793166) (lf 7527082322370501181480) (lf 87971601793166) (lf 87971601793166)) (node (lf 106115624206496) (lf 129751768203276) (lf 106115624206496) (lf 106115624206496)) (node (lf 1144046262788341966) (lf 129755123646526) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 131954482479128)) (node (node (lf 57727649128457) (lf 12214403126) (lf 57727649128457) (lf 57727649128457)) (node (lf 114363102478478) (lf 90170691354660) (lf 114363102478478) (lf 114363102478478)) (lf 8389615723) (lf 107214598504502))) (node (node (node (lf 13221798021) (lf 6443040792) (lf 13221798021) (lf 13221798021)) (node (lf 3691405331) (lf 139646433427552) (lf 3691405331) (lf 3691405331)) (node (lf 1990887) (lf 8560081973902582349860) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 1225023082331226124) (lf 1080977167783411740) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 66524816023593) (lf 882793497290637324) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943787) (lf 1098975073886732336) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 1466531) (lf 9372026945722454507560) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 765699907515662356) (lf 6912811079) (lf 6912811079)) (lf 132507192107217) (lf 918841537642201128)) (node (node (lf 1044931881915957384) (lf 16912449608) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965261) (lf 801734202898137130) (lf 7583965261) (lf 7583965261)) (lf 139105067180221) (lf 138551552344160))) (node (node (node (lf 9195012228) (lf 756691601501437980) (lf 9195012228) (lf 9195012228)) (node (lf 31339638464533) (lf 720654014831771656) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852564517) (lf 8707718976887310499876) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 98966046916740) (lf 8855211861385427648542) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351550132) (lf 6494019602851450667020) (lf 138551351550132) (lf 138551351550132)) (node (lf 139104127639725) (lf 1098976173398360114) (lf 139104127639725) (lf 139104127639725)) (lf 3277173)) (node (node (lf 8412526040113556504708) (lf 810742498980167724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 90169885884436) (lf 13758980235) (lf 13758980235)) (lf 16443662515) (lf 94566053601324)) (node (node (lf 26941055082509) (lf 139654889193596) (lf 26941055082509) (lf 26941055082509)) (node (lf 680007) (lf 103366039699506) (lf 680007) (lf 680007)) (lf 140204511707326) (lf 10603446296)))) (node (node (node (node (lf 1204359) (lf 1080958476085461016) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1144013269855305780) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510321741) (lf 1062957274937262148) (lf 6510321741) (lf 6510321741)) (lf 3522833)) (node (node (lf 3020136461) (lf 94566053412892) (lf 3020136461) (lf 3020136461)) (node (lf 9002857884217955877012) (lf 6567833598545164107784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130857454854310) (lf 7010555475006696325162) (lf 130857454854310) (lf 130857454854310)) (lf 3293509)) (node (node (lf 86871821664394) (lf 100066832859176) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581121) (lf 1062926485121597452) (lf 1581121) (lf 1581121)) (node (lf 69826438291535) (lf 1044949475376562256) (lf 69826438291535) (lf 69826438291535)) (lf 112163272884259)) (node (node (lf 57727649128487) (lf 1144008871808794668) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 1098959680723943444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986896951) (lf 16913031292))) (node (node (node (lf 4630618117) (lf 98962489376792) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 1144019866925072448) (lf 7583703081) (lf 7583703081)) (node (lf 193520556818512) (lf 6494019616045590200356) (lf 193520556818512) (lf 193520556818512)) (lf 3359007)) (node (node (lf 113260302033030) (lf 100062001020956) (lf 113260302033030) (lf 113260302033030)) (node (lf 35737953558553) (lf 6567707499954620760076) (lf 35737953558553) (lf 35737953558553)) (node (lf 128108541542568) (lf 127554758180906) (lf 128108541542568) (lf 128108541542568)) (lf 3408225)) (node (node (lf 104464276209806) (lf 810740299956912168) (lf 104464276209806) (lf 104464276209806)) (node (lf 581699) (lf 765699907113009166) (lf 581699) (lf 581699)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225)) (lf 1335324)) (node (node (lf 128104447402149) (lf 12214796342) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 11007164452) (lf 44535523156041) (lf 44535523156041)) (lf 17114833147) (lf 112163272884296))) (node (node (node (lf 2617368583) (lf 139646433034264) (lf 2617368583) (lf 2617368583)) (node (lf 819754100241744018) (lf 9396019212) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1925283) (lf 801730897383931940) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 3422724115) (lf 131949449314332) (lf 3422724115) (lf 3422724115)) (node (lf 94300641405253634983526424) (lf 1098966279404814348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68727060930667) (lf 12617908272) (lf 68727060930667) (lf 68727060930667)) (lf 3178861)) (node (node (lf 88255274414894044227608610) (lf 100067101294636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 936836693356052500) (lf 57729796874309) (lf 57729796874309)) (lf 132507191877809) (lf 11543085091)) (node (node (lf 94569476931722) (lf 138552156323916) (lf 94569476931722) (lf 94569476931722)) (node (lf 7584096337) (lf 936842191719497770) (lf 7584096337) (lf 7584096337)) (lf 1139548161054703836) (lf 92361661317144))) (node (node (node (lf 1138699) (lf 1080950779503951900) (lf 1138699) (lf 1138699)) (node (lf 11363446580124630417428) (lf 6493920521460625080328) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15638241477) (lf 9003074047650059616292) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 7010528436916257636364) (lf 1564735) (lf 1564735)) (node (lf 139104396091597) (lf 104465550524466) (lf 139104396091597) (lf 139104396091597)) (lf 3375481)) (node (node (lf 10847144904496058220550) (lf 819749696624312364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 8707628896098669903892) (lf 44535388872717) (lf 44535388872717)) (lf 68727597867123) (lf 12080930868)) (node (node (lf 97318390292645) (lf 9297978767246163886132) (lf 97318390292645) (lf 97318390292645)) (node (lf 581655) (lf 11946688562) (lf 581655) (lf 581655)) (lf 3227907) (lf 86869471903768)))) (node (node (node (node (lf 1335435) (lf 12214255640) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 864791190456238134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6241755165) (lf 13959954512) (lf 6241755165) (lf 6241755165)) (lf 3293461)) (node (node (lf 81000834017453136196747268) (lf 12885426204) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638441930791) (lf 7231916385199915925512) (lf 34638441930791) (lf 34638441930791)) (node (lf 66527500509225) (lf 801734195918815274) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 1279072873654468620) (lf 11275075624) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926222979120) (lf 12617613324) (lf 175926222979120) (lf 175926222979120)) (node (lf 140203907735787) (lf 1062977068025610344) (lf 140203907735787) (lf 140203907735787)) (lf 107213926793240)) (node (node (lf 31339370061861) (lf 112162266251316) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 107762072190996) (lf 1695823) (lf 1695823)) (lf 1693419988264583272) (lf 107214463893556))) (node (node (node (lf 9463472261) (lf 864791188308672536) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833321) (lf 138546787385416) (lf 132503030833321) (lf 132503030833321)) (node (lf 942183) (lf 7010528450110397169700) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 3288457225) (lf 1144019866924613660) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136281) (lf 81373255860236) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742795) (lf 801737494453698608) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 1573025) (lf 864783495485456424) (lf 1573025) (lf 1573025)) (node (lf 1613893) (lf 846773496498749454) (lf 1613893) (lf 1613893)) (node (lf 62129722695761) (lf 130857453863016) (lf 62129722695761) (lf 62129722695761)) (lf 13087014940)) (node (node (lf 97318121808009) (lf 12885688384) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465225) (lf 91270202982438) (lf 5436465225) (lf 5436465225)) (lf 17114816747) (lf 138551552344136))) (node (node (node (lf 11208351879) (lf 1144026463994478616) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 1540179) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7315726437) (lf 97867541135396) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 1220629) (lf 139646433427484) (lf 1220629) (lf 1220629)) (node (lf 1414197357364723738) (lf 6567779557548658819084) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 62129722466349) (lf 114361021104176) (lf 62129722466349) (lf 62129722466349)) (lf 3342701)) (node (node (lf 99517413531813) (lf 113261241024556) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532530700077023300) (lf 10738630676) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 132506789224625) (lf 918828887084204067)) (node (node (lf 128654337392778) (lf 983136) (lf 128654337392778) (lf 128654337392778)) (node (lf 131955422773452) (lf 11409817642) (lf 131955422773452) (lf 131955422773452)) (lf 9335178535360133824700) (lf 105557411463192))) (node (node (node (lf 2885804043) (lf 810740295393411100) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 792721504474628104) (lf 134702859460787) (lf 134702859460787)) (node (lf 15906676901) (lf 7010555472807673069606) (lf 15906676901) (lf 15906676901)) (lf 3522875)) (node (node (lf 31337759285257) (lf 138549069316126) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356211743) (lf 6567833600744187363340) (lf 35738356211743) (lf 35738356211743)) (node (lf 139104127590573) (lf 134152364916786) (lf 139104127590573) (lf 139104127590573)) (lf 3506553)) (node (node (lf 819747502366670982) (lf 94566053642284) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 792714902036152340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13724918087124272316468) (lf 13087719478)) (node (node (lf 103915460059301) (lf 1080962874132201524) (lf 103915460059301) (lf 103915460059301)) (node (lf 761883) (lf 129753110380600) (lf 761883) (lf 761883)) (lf 3318163) (lf 92363808899096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543085080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 9371873829932193398836) (lf 130303739125901) (lf 130303739125901)) (node (lf 1810635) (lf 114361827065936) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 10403045515) (lf 1134999473395925020) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 1062937482117349384) (lf 134702859460773) (lf 134702859460773)) (node (lf 1892455) (lf 12617826342) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 1269787) (lf 819742000042917918) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 9002803818478277361676) (lf 69823216672799) (lf 69823216672799)) (node (lf 8855504637150434525356) (lf 13153894456) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506557)) (node (node (lf 1384489) (lf 9371864818334892130348) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 801722101290909716) (lf 130306155323589) (lf 130306155323589)) (lf 16980549861) (lf 13826023502))) (node (node (node (lf 1089541) (lf 983064) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 105559559307328) (lf 1450033) (lf 1450033)) (node (lf 794719) (lf 15839002732) (lf 794719) (lf 794719)) (lf 3490073)) (node (node (lf 918828891447050372) (lf 16107044892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465887019174) (lf 114358336749576) (lf 104465887019174) (lf 104465887019174)) (node (lf 108807751488355205487591464) (lf 1062942977796014122) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 6715425583125804515368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305052832) (lf 114358605185036) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1144046262788374758) (lf 15973449838) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 112163272884248)) (node (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 765702107344224292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315) (lf 107214464286772))) (node (node (node (lf 11074117765) (lf 1144014369366392856) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685160) (lf 131949449314400) (lf 131954281685160) (lf 131954281685160)) (node (lf 1876163) (lf 792723698129174564) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 5436219405) (lf 112158239719452) (lf 5436219405) (lf 5436219405)) (node (lf 66524279119913) (lf 801728703997820940) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906726091) (lf 855780690384846896) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 1351843) (lf 92367030583336) (lf 1351843) (lf 1351843)) (node (lf 15369609413) (lf 129751902421006) (lf 15369609413) (lf 15369609413)) (lf 13577312605488242360368) (lf 1135014319085289502)) (node (node (lf 1044931881915957412) (lf 786504) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436448841) (lf 1098969579281874982) (lf 5436448841) (lf 5436448841)) (lf 1711436586065690716) (lf 113262784675918))) (node (node (node (lf 40134926082057) (lf 131949449314328) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 630578718380752904) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315693637) (lf 11006312484) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 10182836929063844724740) (lf 6715389548831227346974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139101174472877) (lf 9002749775282748817420) (lf 139101174472877) (lf 139101174472877)) (node (lf 110016824868412175078228012) (lf 134152230699056) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3482023)) (node (node (lf 8412526040113757855906) (lf 139649520484396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5167996939) (lf 7010501419716539875348) (lf 5167996939) (lf 5167996939)) (lf 1085497268139327664) (lf 107213927219244)) (node (node (lf 24741897609229) (lf 139654083887216) (lf 24741897609229) (lf 24741897609229)) (node (lf 2007237) (lf 1062946279820984368) (lf 2007237) (lf 2007237)) (lf 17114808510) (lf 138546786828312)))) (node (node (node (node (lf 1335429) (lf 918828887084204056) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1144013269855109172) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663131) (lf 1540256) (lf 1663131) (lf 1663131)) (lf 3244301)) (node (node (lf 1155085) (lf 819749693805658140) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 90169080578056) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16040927463) (lf 6567833617236861780010) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 221195) (lf 86869472444446) (lf 221195) (lf 221195)) (node (lf 140200551833759) (lf 9002812825677532119052) (lf 140200551833759) (lf 140200551833759)) (node (lf 1957999) (lf 16375513144) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 57727112241189) (lf 94566053838892) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 97866467393556) (lf 130305886822541) (lf 130305886822541)) (lf 8523817079) (lf 16107724912))) (node (node (node (lf 4630585349) (lf 864790088797028376) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 1080969471202164800) (lf 62126769446957) (lf 62126769446957)) (node (lf 1585320401457348688) (lf 747687701855387684) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473693)) (node (node (lf 86871016292486) (lf 819754091852234780) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 6051198665889813790732) (lf 35737953558581) (lf 35737953558581)) (node (lf 131957033582820) (lf 12617859114) (lf 131957033582820) (lf 131957033582820)) (lf 3490139)) (node (node (lf 104464343359642) (lf 7600869298665473605672) (lf 104464343359642) (lf 104464343359642)) (node (lf 106115489988768) (lf 134149814779916) (lf 106115489988768) (lf 106115489988768)) (node (lf 1974385) (lf 134153170223166) (lf 1974385) (lf 1974385)) (lf 13087211544)) (node (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071971074416656526) (lf 103365100175396) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1024123) (lf 1135014320695902262))) (node (node (node (lf 1105927) (lf 131948912115736) (lf 1105927) (lf 1105927)) (node (lf 7717969971) (lf 1144052852273938552) (lf 7717969971) (lf 7717969971)) (node (lf 1892547) (lf 8707655926492527198244) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 1225023082331226120) (lf 131948912312348) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524816023577) (lf 936836692819181580) (lf 66524816023577) (lf 66524816023577)) (node (lf 16846250155) (lf 11811618864) (lf 16846250155) (lf 16846250155)) (lf 3228009)) (node (node (lf 1351717) (lf 1144006672785539112) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 792721505279934484) (lf 4899528711) (lf 4899528711)) (lf 132507192107185) (lf 92365419733032)) (node (node (lf 1044931881915941000) (lf 13690994764) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192777) (lf 93469226237994) (lf 62128917192777) (lf 62128917192777)) (lf 139104664527037) (lf 138551552344184))) (node (node (node (lf 92368171745412) (lf 774706000279355420) (lf 92368171745412) (lf 92368171745412)) (node (lf 64325255864357) (lf 846754804398145544) (lf 64325255864357) (lf 64325255864357)) (node (lf 6778560549) (lf 9002866882067200196644) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 2080579607) (lf 774706005379743774) (lf 2080579607) (lf 2080579607)) (node (lf 138551351550124) (lf 6567806579146423091212) (lf 138551351550124) (lf 138551351550124)) (node (lf 139104396091621) (lf 11945836594) (lf 139104396091621) (lf 139104396091621)) (lf 3309941)) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 6494019607249497178132) (lf 1679437) (lf 1679437)) (lf 16846315699) (lf 107213927415852)) (node (node (lf 59926672416805) (lf 819754093060210740) (lf 59926672416805) (lf 59926672416805)) (node (lf 974931) (lf 936846589766008882) (lf 974931) (lf 974931)) (lf 3162371) (lf 810734797835190296)))) (node (node (node (node (lf 1335431) (lf 94566053412888) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 9372080995515052818484) (lf 130304812884133) (lf 130304812884133)) (node (lf 8389402717) (lf 13154648132) (lf 8389402717) (lf 8389402717)) (lf 3178773)) (node (node (lf 5167620109) (lf 1144008871808172060) (lf 5167620109) (lf 5167620109)) (node (lf 1098981675319459988) (lf 792708304966385672) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1908841) (lf 8707655929791062081578) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 1279038238836817932) (lf 105564391079976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356228145) (lf 9395699724) (lf 35738356228145) (lf 35738356228145)) (node (lf 110621361578709332567834702) (lf 1062963873886077008) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 13086457880)) (node (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 9932570644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800631) (lf 17046683683))) (node (node (node (lf 2483200005) (lf 1080962874132037656) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 1080976068271767624) (lf 7583834161) (lf 7583834161)) (node (lf 843877) (lf 6567806592340562624548) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 1006739465) (lf 100063611633692) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023607) (lf 666609714423037964) (lf 66524816023607) (lf 66524816023607)) (node (lf 131957033582760) (lf 9003074050948594499626) (lf 131957033582760) (lf 131957033582760)) (lf 3440993)) (node (node (lf 12886220958) (lf 9371756729744811786280) (lf 12886220958) (lf 12886220958)) (node (lf 614467) (lf 792721504877281294) (lf 614467) (lf 614467)) (node (lf 62129856913489) (lf 127557308317776) (lf 62129856913489) (lf 62129856913489)) (lf 1597468)) (node (node (lf 97318121824393) (lf 138550679928886) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412365) (lf 765703206855852070) (lf 53331750412365) (lf 53331750412365)) (lf 16980599027) (lf 13087014984))) (node (node (node (lf 2617434119) (lf 112156629106712) (lf 2617434119) (lf 2617434119)) (node (lf 1089971177462849698) (lf 1310803) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1990851) (lf 7010564478907416199204) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 10403094675) (lf 1135039055815114780) (lf 10403094675) (lf 10403094675)) (node (lf 4228276267) (lf 10738565132) (lf 4228276267) (lf 4228276267)) (node (lf 68727060930661) (lf 8707718983484380266544) (lf 68727060930661) (lf 68727060930661)) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 1044923084413141012) (lf 44535120437257) (lf 44535120437257)) (lf 132507057856721) (lf 13087637548)) (node (node (lf 128654404575394) (lf 139651667968076) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178595533) (lf 1044928582776586282) (lf 132505178595533) (lf 132505178595533)) (lf 1139548161054703804) (lf 229400))) (node (node (node (lf 1006739467) (lf 86869471903772) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741415444) (lf 738678308946083848) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15638241445) (lf 129753378816036) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 3691175943) (lf 10603986974) (lf 3691175943) (lf 3691175943)) (node (lf 4362592311) (lf 8707628891700623392780) (lf 4362592311) (lf 4362592311)) (node (lf 139104396091565) (lf 127555295051826) (lf 139104396091565) (lf 139104396091565)) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 918828887084433452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 9002776801278559600660) (lf 59928820162573) (lf 59928820162573)) (lf 68727597867109) (lf 13087703092)) (node (node (lf 103915728511147) (lf 9371765743541136310324) (lf 103915728511147) (lf 103915728511147)) (node (lf 974871) (lf 12617777208) (lf 974871) (lf 974871)) (lf 3252619) (lf 11274616856)))) (node (node (node (node (lf 1597579) (lf 12885426200) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 100062001168438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8389369885) (lf 1062977066146562152) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 94567463469188) (lf 589852) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 96766150443016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108807751488355205487820872) (lf 8707664936990316838954) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342667)) (node (node (lf 1279072873654419468) (lf 131952670539816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691421873) (lf 8707718963693170966540) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203907735783) (lf 1071984267280367720) (lf 140203907735783) (lf 140203907735783)) (lf 1335320)) (node (node (lf 26940786647049) (lf 113261777895476) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 9003074038853966594068) (lf 61028331806735) (lf 61028331806735)) (lf 1693419988264583224) (lf 918841538447507508))) (node (node (node (lf 10000343173) (lf 100060390408216) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607917) (lf 131949449314376) (lf 132504104607917) (lf 132504104607917)) (node (lf 106994141370981130044981282) (lf 8707628904894762926116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 5435940873) (lf 112155286896668) (lf 5435940873) (lf 5435940873)) (node (lf 35737953542185) (lf 738678309214519308) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315742763) (lf 7010564485504485965872) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 303139) (lf 918826688061177896) (lf 303139) (lf 303139)) (node (lf 11953940561512800755778) (lf 96766553096206) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129722695729) (lf 130857722298476) (lf 62129722695729) (lf 62129722695729)) (lf 131954482479132)) (node (node (lf 128104984289445) (lf 131954281152576) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 103365234393126) (lf 62128917192783) (lf 62128917192783)) (lf 1144052860663513322) (lf 1080976073842098252))) (node (node (node (lf 1122313) (lf 131948912312344) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1540191) (lf 1482805) (lf 1482805)) (node (lf 7852597349) (lf 855774093315080228) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 15944596496403) (lf 92369580261406) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197356559417370) (lf 738667308461096972) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 68726792233005) (lf 127555160834096) (lf 68726792233005) (lf 68726792233005)) (lf 3162479)) (node (node (lf 125905692598437) (lf 11543511084) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101424440460528091144) (lf 6272631656766815633428) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1085498367919587536) (lf 918828892922937388)) (node (node (lf 1417261) (lf 16912449632) (lf 1417261) (lf 1417261)) (node (lf 131955422773452) (lf 801737501433020464) (lf 131955422773452) (lf 131955422773452)) (lf 1139544861982818492) (lf 112155286536216))) (node (node (node (lf 9597722763) (lf 918826688060915740) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 801728703729385480) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443547845) (lf 8560081975002093977638) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 1261021641035644936) (lf 139648580960286) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 792710503989641228) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497500845) (lf 1540152) (lf 130307497500845) (lf 130307497500845)) (lf 3187075)) (node (node (lf 1035927981128999074) (lf 1144008871808401452) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724082885) (lf 7010555462912068419604) (lf 114912724082885) (lf 114912724082885)) (lf 13724936101522781798452) (lf 12886237248)) (node (node (lf 95119232770189) (lf 1144013269854912564) (lf 95119232770189) (lf 95119232770189)) (node (lf 1007691) (lf 134151156957240) (lf 1007691) (lf 1007691)) (lf 3326211) (lf 92365419511832))))))
set_option maxRecDepth 524288 in
private def p24432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc385c10b0e153a1e2d983031c752b3e04b8ace9d0b16cc385c3050e153a0e2c985a29d030c3c2f34e7f812e047273ec3f70b4539ee31586829cf30d2c1b04119883a046273bc26b023517ee00386b10bf539d620c81090c7710b431d4d79829635e2739c061020539c604b89869a9310b41838d488c2b1a2c30a46a58e1a1a92737c0851cdb00f404f4d9182963642201c40307f6046a735c1011cd337c434246e58dce1b92733c42509ea1752732c4250ba937d624d85a28e071aec35e868706391bde2cf86f70e0537b617c80ef063237b46fa4e63883e038c7198e0f020139861828d578856355a6fdc42b1bf5397e2d48e5d8af237ba72dc10b1c65396621185dc8233025c08c4e5786d6104a72ac08f0195394e2c184589c7f109c20b85a91c7d1bde38286f69ca318c435e87068b8b16bc2bc85c49aaf355c0924e4f8b1e0bec6fd4e4d875202ca725c0b9063537ce2c78df29bdf109c20b8dee9c930a7c723c2db0cd719ac33bc7050ced19a638686688d4f1c3435383f89bfb100c6fe46898d161a22722c5b50bcd390e03181029b9716246e54d4f8b260acc6a74e41884e164c2d983031c7f178c70184329c7b0bdc18c4e3b8496355271cc4990b4538de1e7842e9c6b16dc2ec4e3381c6046a718c4e90b721752717c47702cd38b61e884309c5710642194e298d0e1af435d84328c7710cc07786bf024a1a2c31d4e2797ee30341378bae8cdb1bec3364e25883210cc0808e238d6e37c637d86248c6b37c431a4e21875214a270fc5bd0b76116270ec04501da006c0534e1b8b7615c270cc4710a09385e35e86ba9c2b036412a4e138216046a708c11b1c1f18ac3114de9821203bc6f481249ab33564080407381de37d2038c071001201ca378c48f08e21bc2706c0a5012e2c72705c5af0b89382628e851f08b11c2e215870a9be31c34359470b88661acc38686350e1637c2703c3191c0b1aec35e86869c071acc700c70d0e1537fe21284f50bb537f62158597060e178a6fdc5e30e161c3434083189bf304342d7842d01ea092c18082db0cee1c1431b81249bef1c143814df5885a0be408681248d331c1434c4df3885616a46f585e30e061c143874df1824a0fdc2f14def8b8a10cc6aecd5d0e0518e635e86388c571c1431544fd8d761af437e42fd85fa13f418c8ded8c6a1c343404deb8b5217126f4c11b0c6a1c3431441578076055a6f3c0831af1115622a844b00b60602313c6fd0d7a189a6f2c083013d378e23a84b483b7052c041820303b537862648083040e076a6efc91112260b8c48b4dcf853a12346e74db1892236c26eec4930a4d376e0458412815311e42ec40a5814a002c0544dd98992075a141c14d0505375e2608dd09bab12440dc8d9c9ba7123c293428381b20a0c6be4dd180fa074a6e7c13f031605ca6e6c08903b1372e21185d89b2f0ccc6cb4dc98ca618f234ac6b10d29371e324863c9b8b0e0c1c8841285e7173c1794dc381b2370602280ec9b7f07e404181d49b7b12fc2734dbb83f2076a6d9c5311b6536e603c809c86870ccc1a14db7829a112c2288185002a09726cdc63f1b3608e26dac14d0026006c0c2844d04b936ce25d84e28de3152c25946018c021bc2367c6f30d9d36c602e81848c1b1c043064daf8cae17dc6ba45ef8bde001a2f9c5f3000d36b626784129b571bcc36c46eb8dd61c043664da9866611ac1a24da7828e012c142816c8cc71bfc33145df8bfa1bba2ebc5d70812177a6d2c48f0961368e19983450afe368634986ed8dc21bb22fcc4e30472366c36b45f181aa15a40a2868d0d2617c42fc86630c361bb4128857d057a039a6cfc147008e08540b24d87897e050c6c34d9d80ba06026cdc7010cb9361e03c83791b0d35ee0a38d7a8a1b051c2864d8789ca1b542f88d868dbb180436e46498dfe19226ccc147009a120c0b54d9786f20d12326c6d509c917de2fb864c8d9310fc30086c8898b131426384129b2b08e46c9c6490dfe196a12cc147090215b40b6800d04b1195632587010ca90e6e0d881471b2605a422084430735364e004800b0302112c0ec4d91899207626c7c6630dfe19c26c6c957048224426c5c6530c15187619c804d09060d222fec5fd0c39194e37f86528737060400981d8872b0e6c20383948c231ac43084d898de61a426c3c65303a536160a3804d090605a26c1c6d90c831bcc3204d8188d200dc0ad4d7f89a202340ed4d7d8ada096a6bdc4810ada096c006816c8d8b17dc362843e9af313340ec4d778ca61bfc36a450d84aa095c006844502d9142628484430a1935d60a1805502e935ce3868634816b11d425740b38166004c05a4d7180a6122c0ba4d6f88ee12ba6b6c08d082535ae04484c903b912e637c86fb0d0912de25c8441096d35a611b88249acf020c0fc809e9acb13342944d63899e0762254cd4b026a044c01244a7895210dc2534d61883204642188d5f8c56357638286b486f70d941bd4d5b8ade096a296c4cd03b914ae296844b0a55356631a870d0c41355e2f186390d7a1c4a6aac10b05b5354e04581da9aa31224260851a9a97044409a44eb89d613ec22c44fd885a04246a544ed89da13f422c4d4f84960a7a6a6c2bd0b3d352e17e8d489a3b14dc2998d1c9a9303d40924d47884e0f5421a4085810202142094d45827e055a6a1c0450141) (q (ReplayFast.packedGroup 6 0x35ae26f85c68437086c6b582248def15e437b4f3183c207bc6564f2f83d2334a796c1e103da2be2795c04b1d2b12040b64d5981de356474a4f2987f63a62793c14303c2055a792cd2919e209a46354f2388fa08640b64f2181e6040278fc59f09fa10c278ec69f1be2168c1fb81009e37002c0ec4eed81063bb26abc3fd07f6355a78cc23b04491bde37b85c48cd703cc12583030b2e3a1c335829e9e2f042c20f811c9e2b0f542184f1381c61c02788c6dd09c935de2728d7703a53c3e32981d29dff038c77f4f0d8a1e1582785c6310cf51be61e580970df1239e15e88e69e1312440c246e78e0e18c43734f07808e027a1b4c6c506d13c1634c8f039abe38aa780c3a71ae61acc7154eff85620402739c2d11ce535266a486b28c430ac41258101053e19a43104efd80b636aa77dc33b08253be612083289def1afc30a80ce9deb148c1d54ef3821a3a52778c0630932189a777c04702d93bb622181d88d571aac34a83409dd714947744123815a048a0e6c6b71be21acc33480f30202040c06e805f05220734124816f05413ba61858e1f0bcd3b9e0b4800903013b960cf8cce885f01842174ee38d2e191a770c47b06913b7e1fc87108cfb0b6c33e870886db0db41cc4edd9abe3a6276dc07f013d0ffe159859e86fb0ffc1be4d718d3e1a6c6b8436586ca19fa76cc5ef0da93b5e02e81849d3f166c5fe464d887e193225ec4bd0cfd17fe36584a08803134c1cc40078bfe001a1d3c301021a3a7a1d2c3a7074a0fd420081229dab016c0e34ed3861e04ba768c06307e53b3e02483489d9b1a6c1af4ecb861e0aa26d1c57307d60cf41b18da306bd3b2620683989d8f023c1cc4ec580b201b2288c58f0a213b0e16481011d830fdc2cf45118a22178275fc043007a0e526fec045013d15c612985709a9335cc7008dfd1a913af625d845d0946139436086cc9d7716a475cc58f0bc1189e75586271d053ade00d80ec9d6b02246bc4eb39d56189c6a64eb18bde18f26d1c3f50b36040a1f9c49906c60d8419e83f507e603fc2ce80dd1b453abe2d98ead8b1e10aa741c2bd1d053aae07982bd02053aa62c78e3e9d4f11e42824ea581de04240914e859c063a62719c6b5086138b62c785a9085538a62c483ea88ff11fc1a44e2586d60eaa1d1c401074537a624981849bb319046a24dd187d6187414b45fb8bf61aaa6ddc475069136ce20f8e0a82f305e41554d818106029a6b8cd810b390e861d0867e8b4b1a7c6b885a5067a368e2b983ea9b2f0134241816c9b0f13f421a4d8187e60d722d2c4990b4935c634d869f09320d741f985a28bcb16d42f24d618b061792386c62b0dcd1c1620c8430885f0ae421745c38ae6134c2e14701884e3892216c42d1bd11bfe2138e288df711ac6d145f184ca17c237cc4271ac11bce0868e848dcf107c71946e383d6361a370c4271c59055e23781568dbf05246ec46d788ba36ca369c14b1bb11b1e0a58dba8d8705046e846bd88ce365a345c19b1ae1178e09f8d80824f10b40934171828205c221ac427086909460a2825082eb05040ba4173828205ca0e9c14303a50d061998340867f0ccc19f434586660d120aac13f02a9056e09f815a874710a41d1442b8856178a091c42d024504a621681288bc310ac2f043a788520e9a1d2c4290749056609f81588cfb1a2c33e44058d7a1012318c6bd0c6117d637985f48d531c0435445f38e0217ca347c7010d1d186638086188c7f1c0431f46c18e021b5a351c6e70d45184e373861287f31bec1fc469f8df61be2333c6fb0ccd1a76382869c8ccb1c14332467f8e1a1a7a33ac70d0ce917fe33f85fe8d6319fc37146af8cfe1b4a34bc67f0d2d181e35886068ce71b84339461b8dc2186a21fc6ff087d17be37f85ee8d5b1bfc36f443f8d8210fa355c6c7087d1aa6361843e880b1abc202469f8d56101234ec6ad08090fe635483f886d31a741b445ff8d3e0da2003c5ff000d17d62fa80069d47163c730c5b3021a3982750c48b02ef05040bb4e37884e38da74fc0f5024b10b40924431884e10c26a6c5931a9938560a68e149b5300e46d44db1829236c26ebc1431bad37360a58dcc9b3b05246ce4de78296379a6b5c14b1ad535f60a68d7c9af70a046bd4259850209626b1c14b1ac5356e0a68d5a8a5b052c296416d828e05b20b5c14702d5354e0a58d5282cf051c0b34169828e05a20b2c14702c9060e0a48182830b05240c241d5829607520c0c149030105fe0a4817e82fb05240be434986720d220eec14b03b9075e0a581d683b3052c0ec425b829a096a12ec14d04b909560a6825484af053412b4e9d861639126f0c14b1bc137560a48dd49aff052c6bf439b83ea0e6a74dc3c909b234e2217c0f3084e040c711842e9cfb0dac1cb4dab807a01aa35dc0f30545160e2c385831c111a862da8e808d2313946d586908d33107c709437b86960dec1af86990d41189623b84b28867109c21986bb0d6e1af437d86fd0c4a019a715c4271c55019e1688067093a39f2043c08702293a6621384329d2f16bc6f74e119c22041274ac42d01de049273cc3b91cf138be0a38e2e9d2716e42db84589d23102c20885dc8d371bec34d44e989de13a2319c68b0c6539f673e810289d313a422c4e8f81ba384a727c42b0b66393a746c4fd0b453a2e2d9842b0606165c2f14e898832) (ReplayFast.packedGroup 6 0x2ff2831c48104163fea830c2d1180135365ac80fd150d1ffe6a68835058e1ffa0c2c1c7030a073a82fc1f91b01048e0778122a0bb0b4448e505b88f211ec1f54ec38af23b0a82cc3b71ecd415e23e816ca0ab12040b55053860a27826a6c2c905a224c2336c2bd0b261a7c3368d4d053e15cc1248290a0a337c47394e618b1e398276aced5039d413e11f8328a09b0c2c1944d6b8b5e35aa825d00d02ba3b5676a806c9f2b3e542b05049860a3aba823c30b06553b0e74c86b70d3e37c476143ff8b260ffa822c4810b19410e0318da2830b016c0c2504182c20a5a730c0ef1cc140fe116831c86fb171c1fd837ca07b0b3c2d144ab895612b470f503b83b2110c0b64ff998ce333c6848ff9162d40e66838d0d06f22c5a620cc41206f40dc0f781e1196d40de67081e919312abe55c8aaf03de2aca81ac0591b5540ce14b828d0ada0972818c4d909be23b27d9c1f31f650aee2c982ba9e7f106c79f4e7f883a39fa77fc0f31dfd403e264900e9f57078c7d5502f85c60f127ddc19f1f753cbe0f08f2e9dfb06dc77e4c5b8082316a816c08903a9055e09f81568dbf07ec36f4dbf829636fa815c1fb0da51af601a86bc9e570a2c79550298b660bec756502784920b7c0e8822104f2087a17ec2b705f910ae16d867b0cee18e4387842aa04b38dc1e786b90dca15225cac2e3065d2dae5b18b9504c22daa811c527076140860de8168a03f10442ed47c78f8e1f22215c10d024b0c1421583f7024932b60a78caca03b406c65381ef1921406e0f081e91995406619c833b084a13d41cc501795fe2c540f28af09deb0cec77a501589ee0ba42eb5013837e3ff2808c7051abe396a807c1fb0a0d40360ae823b039d1b1e04186c6a0170b3c0805009891e132c22c4e039c56380c7455007886218d40934ee7892206c423b8ee6a00307540eb800b20011a2e0a0868aa00b016c03550038296076422980248f7f011c3df5001888605a27ffc08303a93ff623b8ffb808e05a27fcc1a103da24427fbc47703823fd60208168830706ec0c146e388ce1b8a0c1c49100b6060a7f9c4bf03a53fc6249817e9fdf12ec2724fed873e35427f5c6f311593fa601f806e9fcf016c0c04fe580b63f8e24881809fc3105c379470b883e16bc3854fdf80a63f1a7eec1b71fb7016c7ecc49303013f5e03e81d29fab014c0bb4fd38982074a7e8c5391f9f12242514fcd80aa3f1a7e5c925060a237a7e4c05502e93f1e24681749f8b015424581749f8702242964fc189463efe35786509f7b124c6ce4dc99b92074a7ddc1e11f7300b46a24fb780ba0eb27dac4c903f637327d9c4691f5e3ec66c184e49eaf12242318f571f5d388626184930a9a38827d7c0331a893eb62118412886f10dc21d84e49f5701e40e9466b856219aa7b1c03d1ec53ea6136826318893e9e5ae8bb504da30027d2c42106d60f5c2788fa3868e0e4a7d0c3b9086135c624c8d709f3f1064703ce071d31334e5808c4903e6334a6a7cd4f03ad3e760218dba9f371cfc24c87389f33003c00e809e9f2f335463581ed16393e5629183db0acd3e4e1d685289f173e2c6354f87852e036412e4cad995a3e1c57981e915c13e1e0f58f86995b2c6c63481e719591f1e3e584990f6d1efe23e8168878b08ec19443bb87760f143dc83c90f690f161e783c50f7d0eee3e487b707761f1a7c8c2d7195d3e3e30a86be9f1b025c06842bb85763da27c5cb1d03ce32ba7c4c48102cd3e1e0f98c3a9f0b011c0b24f83849633ba680c30111e1329662f81e11949315662f8b139a023c8c5894b0b83c207940f18c5519d63c8c5854f81810a37f27bfccc5199e0994131826119ce2e147958c529efb32f466382d719213dee6af811c9c6718ac7194c75828e052c6214c41988231d40f28c5095cf2b9c63a81f118a13de66298ae903e231da7bbcc2703d62f727b8cf6f05ae3dc27bac2d717b93dce1308bb49ee334141308c709edf32ac1308c429edb354c2094cb3996633640f081e503c631c46968f2316453dae26681d69ed3126c7468e989daf3c0c72d4ced9162092c45b4c5b837a059261bccc518ba07bc67d4b8d971a30dc66081e118b130de0f281e918892e3664f8c8f03de30da5c3cb87057a0acc40d4b87903a0b244cb4b63970e2e3462d827116c52e36137826d17192e1e6768b8704e6315267bccef19fa166c67b458788fa059a08fc4931dad045e08b83fd023d13be21184ef0b0e17527b3c41508613d960248f6380fe0282711c3d100c610d47118eaa9eb30f6c6b0c567075215826abc04b07d5352622784530a510c1e1eb8f5881eb03d42c983071aae352474c45d99ac217626c3c3cf1b0e38e2150c141028a0a827b0c41708613d7e2b785e69ebb126469e4d618b6a3582791c0471e453d6e03f80b09eb3148c7124f5789461abc3234f55881a0e4a7a9cd4d09fa38aa7a8c1ef187938fe2cb8e3e822304440974f4f9dc60d02723c10d0b5e391a7a6c01b03b13d2e0798f129e930ea41ef4f47807a02827a2c21d1a9f089404181dc8cdf353c33783a69d0f3a1c33b870f1d15391e12583011c8e353a7a1c30d0bcd3d066f88eaa9e1b134c7864f3f89b23cf62d785c69e77018c7554d4f81ea353a79cc4510a0d19be31c866e9e6f15e474b4d4f8602353a37bc4170ded3cd67968b0703ce3262799c6410c1d))) (q (ReplayFast.packedGroup 6 0x6fc7174d8f86462fda16ac2d51b1e09428b2c02d1faa371c6a251638412316a8b0c46903e63eba27ec58f09f9435e20f90d69abb35747b3442b8b660434182842aa2bf038c78246398c723bca8aec2e7209d35562d78d54a2b7341418f8ccea2b30abc18c51578dfe0c6a8aac1d1043d449620b86ff22491bde2c986f68cfb16bc33e51539d0a40a28a8c0f3057a04028a7c58f059e37ea8a6cd2518d607a46574e058582381418c514b859e393a766c34b1d9942e61db8f6721e61aca355c3330d55300e60190b917ed452611c865f0bee3f326d7cdaf0d85451e82d83eb071e3b3a8a2c4911b3936865a98c0d04e22fda235c46b1b413f5e25f8fd6a2870dcc1ab83409b430d0c6d08580a2830d0c6d0857ca27f157425b513d84ce09ac5d9513b8d62146a0adcd8302b544e655685df158d38de71b8934a26f2fac59c80b915ad44d6009800b00d544ce29a8fee973b14cc7f74037806e00ec5ce513181aa039a128c56904a105662368273006e0562897c46302b144b614d910ea257194432c912982ea00140e94c13981e304c18f8beaa24f104409a5125856a38f2790c2b51e4141e60319078a2470c347224f7598263dd45fa5121842a3ff288fc1e91b79177e06a856901ce177c2bf50db81ce436c1a246fb8ad21bea88ed11d04da099c677511d972e09845c740e581aa039288dcb5d04ce2fd288ccaa306b2344a6a4c015003602c2059c11f092602cc6a4852b0a523a042218e1ea22f14e429f8d3e81af035c08a511586f23eca889c41d083e290a849c579212544462c988f711fa23c415986f6a00f04248034f8f9f1e0332887c6490cc63f5421e82509c6f24dc498887d0d4a249a27ec4991c6e13f42ce510d808211dc0b5510b99be166c67351098ada095a729c41b012e38cc78b466d884613bc72985d485170a2c336510788ba122c1ad853d09454416230868b22070d0458dc68f0c952b8604481dc87eb0164036800b01610d8658d8ae081f70fd407d836081eb257c4aa896301ea23922cfc2cf0b3d440613c81fd21da096c00d903aa1ff07f40ea50fd83423eba630cc4718c2065461750fb858a0b1c40b4cd396ca09ac6324b1ba1f6334c0f68b1aa1f707cc0f78b0095c331a45708cd2a1f3133c0eb50f781c610b287ac415079610c2879c429082a0d92878c4230b6a17525d1cba31a1e09b463c50ef81ae03b283ac3d120e9433686686b2a1db003400581fd03b2114412d4f7f805211741bc8a2986b20d02513ca29144e0f4c5174db78992373207ac66f01ea259c4a9863512ca0b942da8dca8c6b0e9c31a90968d4b106472043a581ba03f46d14127815a35cc352812705ea17ac28783a49b6b1ad46fb84d1882e4362046c4d101190a961528db51b6e07721dac25f1efd0dee1da837aa1d715941c38560824b04347008d730b6604921e6c0890799427684e86be95c307c457050e99d2a428c0b6439986760ce41cc50e78b52171a15cc06105710e8e1ea842e85730ae408141298032007c05783ac824f1a946b980ad0252049c1fa83a29c0b381421a50e5882e1712871c347055a387a514c3d107aa28a22a2c4990a8943861cc839506d60f8286fcc4318ee07ac57443af86d60eba2eec5010bb943766ae85c6a1b7186c34950d98b5e435e26d85c6a1ab0dac1eb839685c30b8435b4f1d89323ca41e786b71e3a1692869c68f0d993da61688f68a1a3136c11885488d9315d4364507580c6033a7d0c30b0bd53b361dc8ecd1f41409624c9024893b127416385a29c37386c7044dff8b6a37fa010c00f004203b2494c2e920e920be30e83ea8ff724a43fd82c7105d24a616482d11251433e222825aa19b380481450cb856e0b3c42150c9879e108c2d250c783e62f9a794c3cf08691bf616787d68deb1bd479486fca18b1ac432850c3809605923fcc2c3059a0b3c3fc50c195162ed40c68bc89e53380470b8f28855b05340a482aca17f13dc17544038d0618ac20150bd8212038c6ac50bb83263f7a85cc31717c539662c48e589ba3108c6e84e678b6a399a338c67105a542de20f84df214e42d672885c6a1670c0431d4f039e063c5a858c44b0a0942be269901703d607c4648463b882e18ea856c02d02b13ca67948eaca15706842d150a99c9620a2853c41d01360472852c2f91f3d428e1a383ea9c971a8c3eb8823212e1acc35a86bf1ae618ac34482f91c953c7606e8f1ca14330ac84fcc230b36300284ec6890635392e084841f023a392c093509b812a047284cc22f06391a8e1678c00879b0174057437d89b2107c04b83cd023a18bc31986a30e120df2766cecd0d6d425e20b8e98a12b1ac43235093882e3c7a848c31505da303a847ce51023942365f58a8b033e2ed2845c15d044927664ed852313b142260ff8d80a10f1264741508583c231aa841c471095d35ae20d8d6aa103011c82a4ded859e37b233ec67d1c15115e22384570b1941fe223844f095d408e22784530676408a83ec1bd20c541ee02c80aea0f301c4545466d809605aa170c0dd0cd905160a1814505c141de0259056a0eb057414b4f879f0e0a3a839c07f015d41c606c825a811b02340ee4f39888a3ce2837cd7f082537462c48dd08c4f018424d8626a0db057478c506b85a220222b5c56b0b7d41a622184510b19419e02c806aa0cb0c2c2f34d4d9a9a) (q (ReplayFast.packedGroup 6 0x1b34051868f16b129b63028bb48ca3061c3288c0f08ce0e340f581e50c0a077c6ba8a6d0d9a1a3c1a0836f14f229ec0d880a5157d29ee0528ac094f30e340f28bea94db061c23381df094a29b45d48ac5008e45c45f0859b17d129b65da885183622ef4560859b008e45c45e347fd8ffa29e40d88a768ffb06dc0de8ba48ca3119c3258a870ca11bbe0c3846b071a07ac0f2860503be187c35e81bd157e2cc4375c03d1db51af60ef8ba9158a2cdc0208eda8c3f077c53b8a6314da18060238eda89bb192436886091faa129415e806888d7122c1ac802f08ce441434584dd1f810d0e01c8467068611ac8a0869509b610f4368849e8af7166c233802f035e18041a084df09ba15ec37584a68c031a4c34a86ed0da215ec26d84a6868700e41a1457d81aa44b21c6c605174e134c0ef86bd14f60e343008187037e06c45eb8bb7179e15f45e984830c3e369c5e8461f809a077c241816d0c3e2f6c2cd861d169a03f4428835b17aa0e2451c8279179a035460a461f84be0fa41408b4d179a185e01580fd01aa44c489686168afb0e343028ba70c0206fc5eb81b1176e122c35e845d030e134c5e88a7b06b200bc5e7857d04b22f6c2b4c59b094a1b3434785688afb0a145a6857d068518061c686bd14f618145d384d303be36145e98467005e18045eb84771c5e3ff40b48a391586012c1438379169a2f6c2be8da88c0318145d381df0c02012c0b2828517a1180635e8a7b0c0a2e9c0ef8d8517a60d640178467071a134c5a6860114722b0c7bf857d1f122f6c5a68a7b179e03f413888308afb0a1c2be8bda8c0336145e98467008e418c0b28bdb06862f442bec279179a17c45e7438d8d7a29ec3028ba709a6077c8b78bcb22da011c5e8838d224236140b28bd717a60a141ac81ad169a2f3c07e87fc871b077c3028ba709a645bc8b6804717962f448b88bdb08ca1af453d8187071a369c23b848317ae2f4c1ac853f0ad21a543689181094d15a6017835906850e360c381df0c0a2e9c269916f22da011c5e8917117b6119435e8a7b169a00ac3778bd30c3a0e34874825f04f22f345e780d50ad203f407386170c3e44b43008bb70afa06d48be46ef8056061c0ef8605174e134c8b7916d008e2f448b88bdb08ca1bbc34b8609179e03f42f88acb179a0d6413c8bd708ee3bba377c02b03be18145d384d322de45b40238bd122e22f6c23283431b520d6426f8bd708ee05b45e7825f04f203f42ef8bcc8d7b18145d384d303be01047fb8bd708ba1af48b78bcb22da14fc5e8917117b630940c381b3176e2f3c245859b09421b2c3248fc90ddd30960ef804122e22f6c6c2816517a609e41428bcd169a2f3c01c8c1f8be236a41b791748d7b18145d381df1fee2f5c22e804109a6316c81081bd0902120c5ed8bd3178a28e45618279050a1af260ac29b05a9302e0368bfd8026027a5e2d135013d2d661b78340966b015468f4acd86de0292565c06900a21bbe76d8b348c0b07a45ee4603975a07a45e7425983be3e2479584811d2a3bbc0c38027009a0104302916f0dde38bc0d88acb17b22d6460a9183183e35345e2814300f20ccc245805300d2180c32485ef1faa035414c825917e52b2e0f58b4d17a62f5c5e78bb706b23dfc07e80530d2e18240344605830e077c556916d15a62b345318e2f0362119c5688ac115920d64245805301fa01a43028609150f1a3c357834109ba128a51ccc0b159517f62458d1e81d341a451c917903be17f460586ef00823fdc0de8c5b204245c46c2825f050a09e422d80e903d62f6c5e986bd969a2f345e780350be21af2074cc15184a2d645f98bfd1d3e00d407446ef950e07ac53d45fd947245e40ef847d20422a2a074c56901aa17c42be83450dde026c2fe80e8a04301048104ee180863b8251cca3920d32f740f38bb49eef3efc2524a3994723ddc24081df181e0a1c2e790690a1545fe04a8099118d28e68bf8a38a307307c1ac8c149473026451c806310b545fe8bc81df22fe20bc21180c51eee14242ad8c1ca2ff077c025917f2306302c23e8169037e2fdc604859b1819460e6d3847708fa3a7a8bfc1df03d645fc5ed8da708ee2f5c8c0c59b179d3a7e6128e9f183d302e605917f83d62f428bec59b17ad45ee8bd8ac303c22afa8bdc1ed03c62e9a8bcd17715ae2fac0f18bdca2ef077c052517583be45bc052916ca2e709e46ad5171850e3a528b7d16f03e207ac5e5516f97b2078c5f3516d958a2b4c0f28ac2a253106408580951ef610c2771cee302ad42c65dc8ba9031a29f2856c05d0161355e0268d56a0170adc71e4f8f8b6e15c2761c15d0525368e20f80e31d8504161678ec1201503fe00980a081f7368c06e810501fe166c07d47038a02088208cc0dd02310b3671582cd0e053db67c784309e63043431d4f2f87123d92295c3a90a550a2e240828a945311845144d23891a1304894443b8c92194c6ba843b0d85347e0ba8fbf09410b5613282d4899335fc2648f6c803b098467c4017802e00740584d1d897e01e404e8d199b16074a649cc931751345e0f58c349a2b11048584c939796079c562446d88da42b2634c2ef19fd31266248d1d1a2a14c468b4c499a32347c29e8d22987730ec7988f2f192530ee6248c6903ca30ea8b5ccff18d6062c6435169813e02942128084a2cf34a42cd8d209c5f) (ReplayFast.packedGroup 6 0x184032882085c30c2418682f50b2e0c8c09582e11362278441189dd057a3abc6678b410e2202f47a042e18b2e0c84184830d05ea188417088a91136388c44f42e188320b844dc869313690b8670189eb05c21992349c5b30d251bbe1598cfe8d273a14756459786120c3417a8c0f0d260b9432885970c432074310882a8b2f165c4dc86651159165e2cb89b5170e3002328c9b10ca22782349c309061a1a4c4d889dd0dda208a349c2f50ffa0bd437787010b2e38fc701869290a30bd475447fd905620a475488268e0326dc75489b48ddf26e437689ea8c431f5c35288268b2f1bb42cb88a901c626922cbc0f30b2e1bb431089a48ddb0af460046bd8456311a349c2e5115519ae74589668ccb03cc4d482b11e250b8607982bd1c560b8438046519046268433588a48c470674640461f838a3c240e746199ce2225a30bc18b199116162c28f8e8c13002c0b6460589a63b1a2ffc5ff21e9180e6e38fb8878f0f1c5674601861e17aa2ffcd5f1cfd17c60dd8fe48bdf0a1c7c445df8cca188a2ecca9715220624546459b85623d2a2c0c44d0af7096c1544569895a244226fc02f1451129e64181a118f50ae607982b8894b007c01181151df511ae0308e10887b3e246ab8164871b04240778e62868704246ac42d5884616d42ec425988e2152c28241778986153c75340e78986153c283407d871236ea028c4751d9d00963028025176900ae245819916690096012802b182d0136023828500a100ae0bb838d03ca18145f5804d03be120c0b682791b0a061c8b88da703d640840df81b10056039c19f8a6315922b4456a8aad158e01f456040e798322fe45f78c1b154e2d545e0807d8536166c07e80d505a900ae0ef8d85036206fc2419021009a05b413c825f030e369c0158b5717e22a145fd8617178500ae0ef8d850362120c810804d02da09e412f818722e2369c0f5853d00fa1ff44288b4b17762ef41ad84a701fa00ac06a86cd0c32039a03ec53d08ba061c245825915022a2453f859b00fa17fa12cc259220d05de012838d03ca134c0ef8a39180a2f8c5fb84831b0a40847778187037e06c45418c09177e122c029833f180e0d6c88386cb0da21924303817705362fb413f8b5300d303f40158068867f0e240524039891600e2144c4890946096636580d38c921a2a01cc4a31f7e35d2012c605176a00e40178025181e119c1c681eb03ca077c12c8be515a22fec023917118420a246d38285088a367c0c381b1178641c45f8826505363874076836f01a60d14887868c8513077c023917118422fec0178b5701fa09c41448bf104f2428441c428988ce0a2212cc039005e303c233838d03d6079426981df08ee369c19f916d15922ab471780fd04be0a1c13c8ad5158e44e406a8258867f077c23b8da7005e119c0238ffd1dde45c40df825f04f22f845a78be917be03f4144c0d50bbe096626f90da80730094607838d03d607940ef8a6d007229f45319013150900e60ef8ff700822f945688bfb22e2458c610828504f22d5c01c8bf0804f1ab428d4025981e0e340f581e50c0a077c0128359004e096455f8a77008a302a12cc04b04b22b146058a7c84b30a14025916314c6014675b809e804f00941ac838d03ca18140138b4914e601445a7407d8c92061c3fe848b053605ca013c605176a00941ac8c0f08ce0cf41c681eb03ca134c0ef802704b201f41448ac514fa2f846cf859b04e2061c0d9917517720dbc2458da90d261a5437686d10b02136c2504289a2c6298c1f58421014901f65f491631511009e0128359181e0e340f581e503be0a1c0138be9151201f456a4027804a0d641c681eb03ca077c0138a8117c22b2403ec1bd00822f12013cc0f04f200941ac838d03d6009c03e805114c501f601c8a7f00a306f403840398072119c0ef85f1159a0d12013c03908ce0e340f284d3183e2f7a012cc0f071a07ac0f2860503be00940138ba9158a011c6cf917104be0a145f48b4f00a22f82013c025181e0e3453681eb03be01f4144816522c6059c0048a63088206040138ac08513097c1428287155a2b540288ac880fb418c24b90a1139501462cd8342804f066c2354025981e119c1c681eb0c0a077c0c38025004e00bc02887fd091601f455f80a51db60dbc5988d750c961a3c19f407d80a21ff4245818708ce07ac0ef81bd22e22a0430f8a891aea166c7bb4051830e119c0f581e503be2ea453e917103661af45f48bb917c2166c2458f771ae90096607838d03d6079430281df094a10f4245802517522b145dc8047036645c45f08a7d17d215ec12f827104ca2d3c0288bde804b1294245843d181e0e340f5860503be1ff401281b1177a2b040239171178e15ec12f827104ca2d2c5dd805181b203b2012c605071a07940f58c0f094a009424587fd00a201f421e818708ce050c0ef8abf0c060a24566834085130ccc34686970bde1824069806901fa2d2402280ed04be0a242bd8bb2804b00945da848b03be06c4560860116650096245843d03be2ea45628b370d7a2ee40a3804700fe017430f917117c22fa42bd825f04e209947778b4f17be111c06c8024894b061c6078467071a07ac0f2860503be19442528ba9158a1af4023861f22e22f842b48be8894b19443778187181e119c1c681eb03be29b40d8885115822ccc252804700fe)))) (q (q (ReplayFast.packedGroup 6 0x1e4c2a2879501f20cec1d68df10d361a7c3be878e82531e3c3c685470f063ca435b8df10d361a7c3598d73003e006405781290e461d0c3ca87710f261df63c387208ee31e3479486b31ae61d0c3b887948ea7448c3ca84d90ee11d0e8918e9d0e860e9c3be45478f261e343a9878f07aa03e419d84350d721b943c083ab0a1e151c24c87828f031e043c683b3086a1afc3448753063a0b3c3904787876613643c284211da21e0a3b8c78d07aa105c3b886b51bee1e3420b8f3c8ee310c43c647538f0208dc3c7474d80fe0ea485647498aaa3d2237dc02f2209052613586fa8167052405947478796394a189c03b06251d1620f90e68e8302244e5473f824204ea39ec46722851bde15986f68e7311a488f473383da43f2289c46f0a251cc60f28fd688db068c236472f8e4e28e212cc4c304b11c9e13c90ec8e4b10648894129867604a2391d02301f11c5e10590128e2b08643df470d9dea03e2353cd9d0896373230bc33921c5181611d904a8b4b0f3c2d245e19dd63e822ecc42121d104a609480f88b331fe43fd451380760d12288c1f303ce325a281c03d1bc90c4e2378f4f02ad0c4618882e1062509f62348d4481b709f406d8d7c894f07bc0f88abe894b42c425384a51749129e0c981910bb10f1e43e892b078e24b2252c19d1779115e252845718c206440cc8c4c894b1294253819d034a31fa252cc2f185a06ac61844578312063c30b4167884a0bc20b2c16702ca110c78d4131a05a04c2217cab71576099455a440190821f7c743885c87b311a47dc41318262044c0ea43bf8472364c0b943bb98222fcc16b8bd88773106480342cd86020ac41a1422984520b32066c09501990ede0318a6a8733164c07986a6869709fc14083ea8663115c07683ea82471c3435a40f981f21e4a082c2e1205d03e639b8787020a1e34085841906960efc21886b30d6a380431583a101f21c8472d84190672046c06e8423076e0fac2c487aa81f31e1c3c6810502460d2c20c83bf08621ad46fb8453089e111c1988503073243648728f3f0ec61e7c39382e301f208ec29483df096231221ccc33108320efc21886b50c56042c1cc433188320efc21886b50c56042c19887310236108420c83bf08621adc34d87bd093239e407e8f1c8663108408585af06610e862d985108697048c3c743319c561ad420f8339067618ac6fb811d0c0a171a091c1230f1903e620c86b50c56396c6fb86b30852114c00f87c30f3e16bc74b8f170d32171c04784d30f6a0d2c219874d066207643b181f1215e07ac52d859901f21a9a198c2e32115048e39b81050f0e0cc420c83c108621ad431586b31ae60ce41d091292022048c1dc83bb1d2e394c34c857301ba0fac20484210f8a3d0c3a243b988460ee21ddc7d10e8e1ea44b2830d05c608fc817904d0ea610bc3d743b98772448c3b887ab0b1240521dcc4a50e910e8639983a10e62108c1dbd12309490e8620c84310d6a37dc3158339067616bc7298f170e4e171c047842108010cc639087870b1e1cdc20c83c108621acc70085b30bc21454289852f07421e54894841908621ad46fb862b06720cc474b8e530d3215dc2ba85730b8e037427283eb0daa108438a843e87431cdc20c87870782163c21886b31c0216cc2f0850f0d7e18540858011003201b41d080630f050e863c38aa707420f6c0558e5520310e6673f87c28727107c34c86330e12382a082c78706720e641c98423077204143e587bb077e1cbc79486b50c561d0420c90111c260edc3d341058f020e641c9878d0f0e0ee41df84350f0e0ee41df86b50c56041406e83d907761c5a1ecc423059e3c7439c83bb8832384a082c6b708460ce41f585730b120f6416785a50d6e37c434f8423020a0eec39c43d988460ce41f585890e4a1c8c16190c88777038c3ce43b988460ce43dc87c907721cb421a86b50c561cfc20c90111c261e941dbc0dd1c510e4e1cc87810f1e1e1c19c833b076e1f2c3e783bf1ec216bc20b86b51bee3cfc2e387c109a610841f08392876f41fc19c873d076e10841dd83d90f8e1cac1678d0887b3107c7158e970d6a15cc3158e8f07d50eee3d18730876f042c83f878707b20eec5308d370f8e12643de87b50b5e0eda39ec71720fe1cf23d1c2cf0f9a3c743de479d859e1e8c78e879c8e7b0b3c3c3873d0e723e6c1dc8d371e3a10841ec4a97859e33fa544cc77165a079c65c43998f061e1c3c683990e6e416435a862b15110e663c287870f1a0ee41cc873695233b6427243998216106421a86b50c56047404780950eae13e42108398951b32bc66a81e51a492a260858e7e950f023c78b4a7d861e449c7404a77812a3dea091c10d024529c653e8b6304ca09a46694a5194ee312c61e81e315c50e862148a5114e20e845544a8589a63cf21dbc3b721e61acc7b04a83a01639a479044a58b6a129253fc2e320d929f65b18b6b04c6099c6324a7b8382443253cc4bb08d2138c6c18fb894ef29dc0f681e7192929de58181e115e929ce205901e94db1064808438d85920e32531c2c7059220122f7c2090bdd1ac6358865888db09bc2364a3983fa09e481d4a2986520cbc4e5c12b20f51ff60fa90208e0312fc7d5469381722d0a332c2e3181d18864aa836987aa44a21a6c34b069a0da22cbcaff15be0784578406580ca1fdc031891880cb) (q (ReplayFast.packedGroup 6 0x8615e82a913e1003e0078775001e00843d7871f01c6051c0a6911d16d9046e33a82de801f046c00788228237003c08d80230f0d003e08d87af0f0e457c3c387af0236042c20f800f0dce1712007c7870f5e046c1c6800f121d0e361c689dc801f046c3d787870756003a1e3c2c913b90eae8af83a5883e396c3df89dc80473cdc413400f90461e1c3e1800f0236008c40e86f7104d008e18685bb0822103420487b50c02356c83881350f46008c79b85e10752219c82d8e9b1f46216a08dc9a1074a1ebc3c3810b083e10241ea84310d6a1adc3158df70d3637c408d8e0b103603744d2904313350e9600787af0f0e042c20f8409106e282471586b50d6e18ac6fb869b1be2046c70580dd142227f41a4c3d120850ce61e783a51e390cc6680899686030b5c7b74277a2b631c41308cf482fb16ec1558fa10926060400a857a8203042c20f908f1b6500463c68d10801f00444138011060205f43e1800f0f560c343d7878713ba166c53687ad02fe1d1c1e08a211f4a288a008c3010f5e1e1c3e1800f061a1eac2d38e5d1046038c0be85b5081200440bf84411cba15e4085841f0d3218b4333869f1be2208c8a882c9020209dc1fb846b029e168449c849704820612180c17d0f86003c3d5830d0f5e1e1c180833101ba1a64316862b1be21ad419c9097106a45444f8433994161c143a383c114023e945024331934a169c2048331106a37bc3a38573214620ca198c447088216ec12b85bd082217ac3dd81350a462b841fa89a10216107c74b9097075615cc35a8cf70c560b5c08d8d0501fa2a92180c7c3001e0c342da8409002205fe2dd8e090bd505f62dd87c3001e1eac12b85b50892051c010858d14e21dd200cc7ef074e20b2007c00f00321ebc3c385bb0b4e05f40bf80e30692169c0bf83390b4e05fc12b878282fb05f41808901120a0af467f430182160cc44f883010c750cc631a89a0801f00643d787870b4e003c0bf80e306620d261c682cd13690cc619883399212368c48343318b6a166c888890e82ff05fc3f987f50dee1fc20bfcdf9108a3974421400f881216d400880190f0e003c0bec7ef105a18d441a40118046004419c8330801f00643e185b505e208fc3d78787083e16ec204847302fe1634180842d08ae03748a3821709f20fac1a48009001e010c7048e1f0bd60c8430f817d092a12942ab83c688af042c2dd85a7081210b477980dd0c6e0fac3158677023a0b7404781d1043e051c4178d991c1212ac875417f847e107c0bf845688e7240448282bd0dda0c846808d0488af13cc180810b0b4e10242168ef301ba18dc1f5862b0cee120c08e82dd011e45520bfc4410b7616d48228473030a05fc22b892711c218d449843018602265a00cc7c306160ab400c415f961e2c8416b8af88033103400c815e8f7710242558de308e60faa0afc7c3061616ec2bd87c3061616ec1558fa11c12147c2da8015001a06043dd82411df23b540af82f088d7038c162846a8f97319c1318c5c8f8f0f246ae8f3e82f705ec15547c580163ada3e1c5b505da1f0609e8c0e8f7f18cc38485c4803303e400c852307611ef686e84308f7712ac0c0478385621e0a3d7c7af11491ee629f8cce8f5f1ebc44c47b586160aa2086c10d21651ebe3c388a90af2169c6f747ab9f42148c3d1c30b08220aa409a8d491ab51e1e2da88ab0f0e1e8c2da88288f5309b462b4101859204023d1c7a30f4f106476b47a588321b823d1c5b5134d1e7e15b8f9e856b0ad47cf4317862e33fa3ced16b12211e6e1318b988f2b1a647858d548f270be43f6478f9f7a17aa3c6cf9119e11e1e2da89de8f0b19d43404783849633a20adc46902b613922f1c4691f62178a102c2050da51e060ca8fc48efb124c0c080130a591d5e3ab863c8eef06cc7f34771891a05ca3abc6531fe51d4e86984a28e97118c0c7848b09451d0e1b78f468e6f15447a446fb86b21bea391c54f098614a2390c1b71fc9183602a81708c0b12347e690c50a35165e0ef81e515e6369c5584547a15e405c0f18ca68a8b42bc66544af895e07b40f881e3187d12be2298ae503c22bda229c1e503de2b6200ec26f0039113e36586cd0c921834750800101390b2e1658934815f11042218526803f0f441ea8a368033006400f80ae826f04ac191813687af0f5c5928d3106ee34d21ebc3d71a720dd459643d786e60de459343b7802a006c05743ab96f22a4c07e8caa867713047ef865503a504a61aa8312819b165c0668c4703c630e2066c1ed03ce3242036d17b1925019e03380f9019a0f5c3c287830022007c00c87370142025c390806d076d03363c1878d0e42004400c83d100c601b455340678f1e03e419d8453089e151c09480670f0a0f8c1d587530a4d019e2a38129089e111c3c7878d0f063ca435c86e50d7e185435b8df10d3e0f542a280ab0e461e6c39b80cd0eae1e4c257858f1c721e0c008872100ce0b243a586050eed033611880cc8e471e4c094854722461e5422784470f1e1e341ea87831e521adc35c86e50a8a126425790d10eae1cdc3c1878d22461e5420b801100321c8c81282350e961c840368da3201a1dda391d1230f2a02ac3c687831e521afc30a86b50c5603e439183a90e8614d483a87208e873d743c1472389a60ce454383948a8b1e0c3c780f906760ec4391850f2246) (ReplayFast.packedGroup 6 0x1eb4581406b80d619ec14c8e3680d706740c581a319ae31f454d81f300b601ac01e8b028d7b092419082e5060619ec42d882d05a227ca33dc2a9124d036e17282e70c62172c2e8801d064a30dc06d8511833a244a06dc3251afa003400d80db0a2219ec0f4809f0e3d19ee04f8aec8827335c0f48c9485bf07bc419401d8b660c9435e80dd082600742e782830c7628243188261171a074416f4631864a24aa16fc10b05be19ec318811703da07cc6604a098d7a00742e785cb0ba2104c19282e71f023de200ec325003a314c211801d0d7a104c41b832505ca28242ea85b70b7241c4508826518b22e340f881db15b9284662081db15cd007635e8413106e09bc00e84230b4f28442ea401d864a0b942db801d20e207bc2d34a11864a0b9c2e684c914023cd2504c5cd08261af419282e709922804502cae918a6078c6214a018b9a0b9c7c049f18b9a27c200ec2e50b6e1734838801c93fb17544f8c32505ce13247c080cc906f0c941738c67199e078441b8cab1273174c2e684c888271af419282e705ca244420989391a1e319c6678269033e33bc550894381b2210249cc6ed0faa314c62e81a901b22a3c420c03f01d91f56137819d19cd104e17389110d7a0c9419082e50ba2172c14183b5082634140ce8c7088270a0c488894318ce33bc0cf8301154235fc01f90ef08251af619282e712721af4488894318ce333c7fc8189033e32147f28aa08d7b24e445785cf0b96174419282e70d7a03346bf87c310811af619288af0b9e24e44f882e5012a1f5435e49f1955e3de4136883715fd272e6be8935803624d24a1d0fb122124e617282e7115e17442e58939064a250c48887af033a06a47378a8e92870b9417388af0ba2172c2e78939064a250c130826d13961efc041809f001a35f45c749cb83a207843e6494385ca0b9c45785d10b96173c49c83250f5e2db463b826303ca30dc62180db81b641ba49ccc67223a35f40428935801a027a495c837199d046e085826f04e22d845b4811703ca046c314490184e62df40f08b7291c309b45c181ed03de078455d8b9f1bc22dda457cba3111f223c137827116d9223e5cb827318cd1ea6172863b04aa003400d82e70fa2143470a91090f760c9419087a9111e22344588303126a3294663488f911e0acc44a8303013e2942447c3031a062e441398c5e8f530b9431d8255001a006c12b856f05ce1f442868e1522120c94457888f116e1ea40538167228e39923d4c0cd05921f6a31dc7bb10b618ec181889a8c7724042e785cb0ba2216c192832105ce0b94682892b0c7632fc3d48939115d1ea63d48f2b11c124ae447888d049633d231dc9010b9e172c2e8832506420b9c1728cb31a5a18ec0f881ef08862c8c7778c70921307b40f88c6c92031eec19089010606341417287bb10b624041818909125624e66768935857a1f62495c3210f7624041818cf492130c84495490185ca0b9c19083250f76216c4848900925734bc682826519e9242644788af0fb608c44d988b70592343c67787df04d6108c5cb8e310f8a0762480c3b519b20c0c45748e196fe098c65f4885864a314a3d4c7a9110a312c63681f11f021eb2442c261197e07bc679485b86420aa235ec8b1110a05443f282c50d791f5616382c90fa921061da88379a1a07bc63347fb8ff631b4419c1e119611fee0f28f508ff3120477747f19afe376c0ea47a98fe21ea45c447f184c2098c5b347df876a32ac0f081e503c6319c6868f23162d057e3ef87f1076a07840f281e30ff2099416b8d2b02be3c8c63747f999f62c447918c5c8fe3328c1328cba8fbf3df465581e103ca2c2c0f182d718a91f4612b825508a23d3200ec01d19d609a468547cf829e329c13682610f7e0a0c5c647cd8f9a09b45b781e917011f3680d8c908f87036c20947bf96ea2dbc0f78b5e8f77199c45647b5a2021c9c222816c8f5f2e141da826d04e2314c6bd8ce68f5b2c7c0f78ae28f57089c7bc81ef03da2cb23d1cc27064a338a332c23b123905ae332816a8f1b0f5477b8d4682fb016489a80b082d705f418f823b12261e8c0b58e2705061e320b5c16b0f472fdc5f6826104ca098c6068baf05162d4a3c6cbf7175e09b45a945dd884a1772195c3d50796250a0b5c16b1b4235f4006828082d7012c838844502d505f611f823b044e077c195820905ce1e342c0891302fa3f2c3d1417d82fa179a3d1d15b18e209dc137826d1a5e0a0c5cd478d86560c546ef8921122a0acc2c9878c8cfb042c33e4581822204cc15585811b391e7e00790648f1b247422489212126248a3c3c00f0bcd1e16280842521c11936232864c8f070bdc71d878522b117ee02985ad891617ea25ec5ad097a171a38fc4af189e325c0f38b048e0b2c4462e81e719451bb6130826518f11b9e18f8e448ccf0c84722463b9aa641ba31bd16f22d9187e17b879e8b4f169c30f8cc304c2314230fc26f04ca31122decafd04ca2c1a2d3cccd188e09a465e45a180b20ea42554281850241522bdc5311fdd13ce2988ebc8957022405844a588c6069c6a243dd80f206340f3833a870b10941cb437f87ba0e141bf8412892b00945698bd903ce2ec2239c4211cf9115e23b81bf0961007e1e5801e88930f5448f444788fa085c6d3442d883238cc08b43ab9ec62a8a1bec10b06f90e3620684091f45))) (q (ReplayFast.packedGroup 6 0x25d41e88a6c8b7b0b9c172801d1b2e0c8430c85bd0f511866173804d0b4e0b9400e8d97064a18642868975076a202c2db80e314da1fe40638abc8c330b9c172801d1b2e0c842dec5b71af60aa22dbc42307d510be0f88c8e82bf057c5b98ca904d632720afc15f16ee098c650415f84e209945b8404d8b4e007417382e5009a057c6bd8f2b0ff2151c217415f85ca0b9c00e8d970b6e057a217c63b012a2bc4558826315dd057e02682e505ce0c8400e83250b7a18ec04a842f1e0e020c0af442f8a8e2bbc2a28265085d16f63da86090f5a1514217827116ea2dbc0f88ab0885f326457c81f1196d013600e832505ce0744026842f011e02540f181eb0c7635ec2de854504e233822dec2e7003a10bc04a863b1af6013406e82e51b2e174c1f5442f809a0b9400e842f0b9e3c8c5978271162d10be0e8801d064a0b9c172842f1af61eb42a28271160e0794595442f83a20b941738321003a0c9421787f902bd10be0e8854504c62c340f28afc809b074400e832505ce1eec31d8095085e3cac223804d0a8a16f40f28b0d04ca2caa217c01d064a0b9c172861903ca10bc5c98b8b157209943fc871e885f173c791842e8f770b94173801d064a18243d68abd03c62e123d7c7af03c607ac5c047af9566079455c47ad9dde24d4867471f97062aec0f28f23173d19ee66381e503c62c4a304cda7088a41c22a3c1d703aa110c30445458a8e151230ccb7d16f62acc13287f9170516de2e9907707d5169e17382e512a60b7e17288990216268420c81db94ee3a620a4c4191dba047200ec2e705ca00744a981db05ce052416f84131ffe32e40f78c42882707840f28c7685bf0b7c0a4c1db05ce1eac0a486d305b307840f68afa82a7054c62942d78986152c6e941db85b2076c2e785d3064a314c64d81e705ae2c2216cc1db0b9a174c17384c883b70c94671832503b6036c44242678e3e099c0f98d1684cf2b6c0f48aec83b7076c1928c53193607a43d1422b8826312a0edc2e71ffd033627a80a4803b00740c382e705ca19ec30c80cd0456076c6558c671a1e173c6be8d0d0eae24d458b41db819a099c16c826d05ce076a16cc22b05ce033430c826718f20a0c5b680e3100d08ae17380cd04ce223c06e81db92be046e20c8edd1c25033633d8325023608ac16c85a7019a311c0ed89008b4f0b64115832504de314a16cc22b023617342e785d3064a333462885a711c108ae08d85cf0cf60c9416c81e1045632a447081db1e5908ae16c811b0b9a173c2e9827304de27f411542d98236173c16c81db115d0b6633d83251409046e17286190cf60c94173811b095e0b643d785b70f5a09c44e58c408b6f0a0c2db47af9872079463147ad8f7e07945b445b7a0e215bc288c4230ba90b660f0901d03de09bc3e78cb68237186433d8325023640743e6826f0506310208dc619049219ec133832506420b946258c47189e30d40f582d90a221ebc3d685cb0b6e3104838811a8f5f1864124867b04ce0c9417382e5084a174470e811b18811eb6172861905ce272c2ea46198c3219ec19283210c623dc45c681db0e09186633d801d030e0c8417386311ee231746778ca304de33f42e786190b961d5c588804522d11d5e03c875722c119ee1738d7f03aa43e40458fac8c6344743e58b6c8c3334341308cfa84cf22a43eb82e7059220dc445422b864a0b9c2e985cf0b9a19ec0f084c916e609bc5bb4149864a0b9c50289390f55007633382e705ca00740a4826712de08ac49b45b98b9e451a133c149003a1eec33382e704ce16e440280e312221af4118894d0c322d9455b81ef014a13d45c945b9829208ac00e866705ce259a133c2e70292099c3188015126a3fa43d685b88c630074333861905ce24441338149003a1eec21189350d7a18c2133c2e51082052400e87bb05ce099c35e87ad81862a3c0ce8aa08d7b0254488426785ca21040a482670b72007433382e712220524211894f14c618c656f89f103de2c522dcc5b915be067c53345b9833a06a4532426785ca37020a4c01d0f760c9433382e705ca05242dc81670c62025428889351b82099c12d8d7d0ade451c2ea467b96fa09bc5c142678cf61af45be826719791af6136826116f519ee6238fa916c118c64888c53076a333c3d782830fa91866531894e8b73029428880950c31144656d8aff04c209bc1368afd160e0a0c5594149803a0b9433389a880d7283c89483d113fd0076192806b18a60074172891305ca0b9c00e822b12a501ae00e832505ce0b94035888d122225ac4048e2b12da1adc2c782d10d3e42ac667406b80d6052416fc5cf0ba60b5e8a381db8ba628020a4c06b0b9a174c19282e702921324066819d02a7326c0f38b0882930074172887d126244a41e583d5125a13d4499406b803a0c9417382e5125601ac0a4887d126244a41d983cb078224b449781671cf905260ce8ce301b707cc584406b864a0074035892b05ca144448981a302a6036c19282e705ca1704052836f1cca16dc2dc81db206e052404f801b04b62e3416b8c9a82930034022803d0092096c54a8a7502922a7206dc32506420b9c06d8e6505be029433d42df921207cc66b40db864a0c8417385b901b607b416f87ad0106358a06dccd703e607a433d81db192901ae00e83250cce0c84172863101b6092435e806a8cf7) (q (ReplayFast.packedGroup 6 0x1adc6f8869f059e187c3bd87790d66109c0ef852f01e640f4070810307e203c425e807b0d3903ce2ba8df706a2171a070c0d30c3e01cc11682cf1c561afc344831d0832042c35a862b023a023c3d38997044e16bc35986751bee171c26990271d2e15cc70980dd035a3b0c48a40d381c226c42e0822d00e60b3c2c9840301e6179417b84b90d021a14334869f1be20a7c15182b701a63aaa070c9b1045a01cc16783150b26100c07987830bca0bdc06e80df01c21a0434284b90cd21a7c6f88573053e0a8c15082b71d5609240b7819b00a6125c02f87290e56057414a81c9041e07dc09e8a5714b22ed456b8bdd0732056403c83351d611cae11680730e9e16b44a44729845a01cc50687a10b5918ee2da82e91b950ade2c982b70b4502b605689d888bf117c039431b953202dc59e42fd8d6a18ac20c87ca838b1bac03f8f0703890ad604a8b1c845b01cc116863b104508b615a8823045a14bc6b484190f26455a116c3151056249c15a822d00e6432c421900b0b261a1434f8e3910990ad63f689cb13f20c6c18a87290e56217c15a82fd108527e618d8864939701cc18a8121027642a23f6c9cb10561fb41f7c315124d0d461f78591097a0d4434e49f19e6e20ea4e5c823045b01cc71586bf0d1208b2499c23713cd10162d784048b3f3a4c49944b9863212e42cf496b891a146a4a9c18d22c90afe18a82be8af711742bd475783d21d5a229c1f108a515f6131857c929b14dc7f6492d8336441a30fc61f00e5129601684a48e7b00bc39e42fd85fa01ca399c4630e6501f6024807c869b0cdc1a64929811228a2144c19b05111e0e54180728bcb402c039457d832e15f2279c48909e5170e8a580728b070bec4f64571873e181228eccd505ab02f455142339bda23f2116d00b1039046e29f8d2080e7209c039811b0a3a147c17d8f9f0582269208dc2d500e616244ee811b129a0374119892904590b5618a82d50f05147e3d38a148a3b01cc526892d14150b5618a807313ba106471586b30d6a19d43158df713d60bec8ab8227027a08cc607810b0b8627a215ac5e50a3e14742da84ef05aa160c704866d0ae242fa039c073062a249c15a407b80f60dc4548430f879644a215ac9dd061e209c15a89b48b87170420f85af0d323c5c6aa82ef05ba0374047824902ba07442e1494f801e3a02039c9dd104e38ac3598d7300e623ea4a6c41922ae0bec4f5493385d213b472c440381c6100a33ec41f0cf924c617b89b28f0704f4848440385ee1e0c2019158925f155468d492d8b660bec07182c11bf60c641fb8e6a88531e9c4d3436588520d922facdbf00490fe617b89b886a30dc432640f78bea1b1407b835107f11c0e0478702925711d425944ad9ed609e4035424f8b5e093c0f885c6830b11042568184862f0c5c688423384662482116c22d12c5249e09e8802861f0bdc4da42ab861e0aaa489c03d226a0282026c52d1f860132484c21d21020882480c5e7082204ba2e1c21f0b860a4a3a2c2c121791ba61b78f628aff107c81f8e7b0f95117e75d8f0d0e89093e085811c81a7093c22f857f01a61ba22d6c59301e6107c167810b0b5e38f417b8a831c921a04341868501c2037c12786690cea18ac6fb869f1be20a8c16e8f171b66171c7418eab00a601e42bb84bf0b5903fe00480fe91c30ec41ef488f85c20ca2446c139181d221608590a690fb025456b485b86120ca2420c131004905fe0bf85e6906f33541918d10906716bc404c41f21ae394484d480589a629fa3dec4170b5e1ef2092c1250d66351a401ced308223a023fdd0970dff357c3e546ed88323c521dcc6ed1e290c6e085841905f21bfc18d8edd023a031c05c83b88fab0b9c60747cf80c63b323e6c58f1ed11f2e085909a8f7f08fc5ca47bb83d2338a3dacf971bc2176a3d6ce7307ee3da23d4c2e3209d1e6e1688cfe8e3f0f4489447078462025458246ed846e4272352c10b0b5e42da2e2c2e31e89101620287070b8919ee77185128cf32a8c63581a71a41199e58e8d2503d632ba15fc2bf059518ee8668e2a857f166416082bf10050b2e2cc8839059627e2311ce1b0bc9177e2ef8cef18ba09bc67e41838306244230cc79b19e1177e3768c6704d2343a2cdc0090026029a0d4ccd50317166c65741838352177c0c1818b199e0624642418b8316188a0d4cc6718a606a40c88a8f030630ca304c5df18ce314c0d48a8e8bbf177c550819d153d177e0d18ee48bb732bc8428cd48b7b020c6f08d630bb5169e82988f68b37078c58e450d84e22eca257c9531116201c3d3895e894f326c0f78cb8859b310c2098c52854f038c16641d783aa075c009801b089611440c0825b054d0ac6172889884eb020c80142678f4e21aa115c7fb0455092e012826704962f9a133c02517b1092e0f08bb083db007417382e50a8e053e7ff812d825a129c5d881ed15a504b65d490c7158901ae2578266809b022c0964021865a007602682990f520b9c172801d029e199c010824b00d625ba125c24b0a1a219415880e31dfe177c13a450d8216166c20c881910aa02547bd87a480430b94173801d009a0a643d4832506423a1c14c850d0b4e16cc08583031c0620d44fd8a0b01e6008433d82dd0cf237c472145a79d0e25b4352896a809b0b9c172801d0642169c02685bd0c1218ec15489711016) (ReplayFast.packedGroup 6 0x16c6d78c86814700f482f8caf036e08f464380a31b5e0e622e1c55d07c501460c3803d211232bc02885219a420d460d58cfe80a312fc6d583e307b640d402d852f0aa20e745a18c871a4e1cc4358896a803f0d0c68d801f0ace01440e083d1127d0d0e01e9089195e335469283e307b60e742e18b4306a21cc469085610cae14842fb877706850d4629781c11b56154402d83511a4d0dce1b983128e2311040c0470f8916128c357912a8e073d641f146ab98d60fe4551449f8a623f3a1acc52f0aba15546908d2706b23f3a1e5cc6b15461aac68983f9009211a455183d90c8e1b741e583d520be127c27246ab98d62a8c1ab837307f20c4a351cc6b1546079c6578fb50d3b02dc5a1468588fa0834810468383ea3ad21f8cd9d16850f7e18a83df1a42129431e8653016e2d0c3a48fb51a4e3f4c65743df8ab611c48078caf016e0f7c5a183a91baa0fc233bc0b71baa2d0a328c355068118ee63581570c4b067467f461f963a335406383e31a35179666a83db0d26170e02080591ac2070403745ad83663f6a2c1c48f0382189228bcb1d0186335224fc4bf195d009e2978aa3018a346c2ae85551a4e009c1ce83da804f12ec69084891546229424f8d130c3a31ac33c81f307b2009c31e449f8976122422e802906f20d647bf87b30d1a1a5435586ad0db61b4428b84e10946127c2c78417035e15d478f431580f201dc18a8cae8aff0f8c2bcc0c51a35014668d8d250ace0dcc028447b88f63b3a028c0511a2513a61bb83751a4a3b8468944cf8ab2348225cc39f1199117e1bb88a08807069467f43f9834633fa1f8cd2707ba321a1f7c247064645ac0b543c79a4e16845a143bb9a261cf468d43ab9a4a32bc25f818703be070c0de81b71a42088c6438f63091636bc5a143a59182018c3f1439980fe2d0a1a8cc8709761812150c1bd037e0a821a1c781190d0c567da8b4285f3010483342f78752359215bc89d05ee226a15ac89d05470bec45642a1a232348214fc4cf15c108b668d80c701820324116429582ae31aa127c1e7163909167ee8c868467106c873422d96860eac58e4229811a36b20e8ccff18d645ac0d18fdd154507266c58fd282df00941dd41599eaa3e041ca411783be091203dc1171046041c03d81df012a2c744fd8063154604be01e8c0a822f01ec411810701c62e643e281df1bfa0ad2083c07b022e041c16f80e0822f045c083801d10460f1c6004107820e01ea08bc11700f504860ef82df05e1045e0ef82ea820f077c178407b9342041c03d80e30242169c1e38342822702dc58e407b92be034c083886510c216cc084830520921c3c33b82dd03a20b6c41a807b10c60b9c3158cff02261ffc131841d0476045c381885682274124388869f0e1e18ac0848ea31cee384c1318ec0820f268447b8823020e034c4af865106120b9c67f8329058a0b2411d8946820f268441183a513bd040e02689c281e301344df40e1809a2662069c04d137901ee2bc841f1be501ce40f804d80e608b418a804d02761a8a026c07b01a6038402683ef045a01cc1678f9f1c561afc344909901e2162449880f11c561ad43158e670c3e22144d740f1845a01cc1678f9f1c561afc344831d0d6a37dc315841905ee093c4db404d81c2013430f89550d4201cc026822d062a0bbc71586bf0d120b3c18e82271f3e0bd409e8c0281c338ac35f86890d6a18ac20c804d045a01cc167831501c208a484c8f9f063a0bd4113806701e2040c1568c690b0a05ec08384eb09d222144e84107809a08b403982cf062a04bc0838113023a07540478544825f04f40974103845a170c49240f1845a170c1fc40e1809a08b42e1896681a7034c07080f113621a84070822d00e60b3c2bf89de81e31e243c5822d00e60b3c2c982f70bca16b425c86830d0a277c2b9862b0d3e22144e389cf210e399c4ed40e1809a257a03dc315009a0bac078404d80e6038402682e9045a0c5403d813b059e2fda070c103045a01cc16790a501c201ec47840e181c2040e4d0807b045a23dc17c874480f7013403d82e901e301cc54b822c81c31e9c116407b809a01ec35080f101c208b4079c7a7135103c603d804d0d42034a070c5c30459013618a8073045a0b3c026813b1801013603d8315124e01cc11682cf01c238ac35f8689063a01342e18932809b03c4039822d009a08ca078c07301c208b41678e2b0d7e1a2418e82270d6a37dc31586b30cea106418a80f1009a04ec725810b0b5e1a6478b8db30b8e0374047857309a6409c76188df086623ca026c07b07de0132078c04d00e6038411682cf1f3e0bd43c3404d81c20134039822d059e160c7cf404d81c238ac35f86890d6e1a7c35a8df70c561acc0398419045a0b3c6d1831d1f3e089c17a80f102163c5c6d98df70b5e171c269808f1bda14bc33a842703be0c5447f89a90f321e5c81380f3207a125c2b0813d009a3dd2078c073045a0b3c71586bf0d120c7411386b70d3e1ad46fb86b31c02163c22f849720790386069807b045a01cc18a8ded124e23da069c22d0b86278203dc22d0b86034c3d3861f1372265c03d863b136d01ee11680d31c561ad431584191c261adc6f8869b1bee01cc30f8e9700f626cc79f89af08420ce44d6407b80e6034c1168e970aee38ac35a8df7083216bc2e3862b1c26037c085811d0062))))) (q (q (q (ReplayFast.packedGroup 6 0x2c72001c3531a3634941e38d2108ba335429f8003035a007c1b783af0b5a321c0ca848b087e03041f88b43195e07fc75a43af878e0d4c2b38d1b19aa3494690853f000606b469384bb079e077c54683af190e0654255c57108ff1bac5a143af9a4e346c00f81b30d4e0eba1e7cd251a4e12ec1a983c70ace346c66a8d210a7e06b4001801f06de0f3c2bd86d50d5a11fc643819512d60ef4279447f80b2010423f43539a4a0f1c690845d19aa14fc00181ad003e0dbc02b8b1d03e20d4c69385ad190e065424583f1195e11ee2d0869286a7349400f81ad00060f1c02b8b1d19aa07c4690853f06de12ec244857b0daa192432986ad0972321c0ca87811a4625ac0ba8b43195e0e7402784aa80af3494690836f0712015c1a9843f83be379c546435388ba335429f836f0b5a321c0ca848b07e232bc17fc1ff1bcd015e6898d251a42335452e8a5f1a4e12e4643847b032a050424484bb0666117429f84f30af60d4c36a86d90dba1924356843f0d9e19843b881750a3216542d884a104720bfc02b8edf1d5912e6020805b08ff06cc037447b83be140c54643c7835a000c0e08cd51fca321c0c881ad0006070443d4191832233fa001ccd500060f1c2b38d251a361504453445f995e0fc625f83df9e2244aa001cd2519aa0f1c68d8541003e31ac0f7846906de0f7c643818907e2349c0608b431f8632bc25f84e50daa1b6432986411fe6000c13e43f1831207bc2348b9d0daa1b6432486411f8e000413e43cf9a4e346c00f83af96860ebc25c43c79a4a335463581ef003e0dbc1e78b1d044a00cc1e38c8707be348429f81a10e663ecc32284bb097e18446938caf013a01d46bc43c7806633540f78469035a007c1b7818904fa18f432386530dba1c041e343df8be206b21e3c0b922660f1c65743cf9a4a335463581ef035a007c1b783891a260d1469081a10cf50d166358d2519aa07bc1898c87031219ea189c05b037636aa0d6c1ad1546335414c801f040f0e2c02141ad954633540218d25040e335418981df151a2a8c14c801f07121cac68984671546007c1b783451a4206b41d5d11909be434c24f4345805e119c00f836f1ffa06d464390bb0c961a3c1a2431399aa2a8c14c8d25040e2a8c1898cd5008e02f476d8b428627007c1c48d1308ce081c5518cd506de07fc65784bf0626348429f869109bd0c4e103801f19aa2a8c1898d27040e123c2a88d6e86270e24689846706de44cc36a86d90c92194c6c490bb09be321c6908491036a3ff40ff8caf0e620fc2103caa319aa007c103804319aa31ac0cf836f07160e3c68d8d1306ae1ca41894207954633540218cd51546081c14cc0c91a35081e551801f06de33546928c6b03de00b40cf827d0c8a1a541c480278a26344a00fc2991a36007c013820705a62c744528ee109d2344c45f83cf06aa133c4624299840e007c2ad83e2840f009c1038041003e0a6458e8cd501720e667628b42845b183c320863a840f33541168c6b004e007c1038b1d1f2e33547708d130c76187c31f852f0aae153432e8d211a4e02e40d08b430e8a0c5e6578c0f0e820c5c11c40278732007c01382d3163a02644504399804e0e6400f820d11150e6655183991a360eac1e5c0c516390eae01382d3003d0e665518c6b004e007c1698b1d0d460f7a169c2130149062e6db818a804f2a8c66a8043004e007c14cc2190149009e5518cd5004e010e0618b1c804f335400f822d0d6211ec690401f803e349458e82d30532007c58e8d25004e170c690804318d606f4020861d1a260de443f806f00b60cd6643813f833233fa021c8a50532009c00f8b1d1a4a170c69083b307c614bc2aa8d270806122425d81f3027e117402f91611eae3ecc88a863d0c8e344c36e86af1ece010c23f86d709421adc694869b0aea0d7c19a843e86b306bc67f40278532007c58e8d25004e0f8a0cbc19719fd0b4e22f8d1a854b15442c1429999aa08b414c8aa3003e2c7415282250bca0f8a152c2991546007c58e8d2519aa07c444880b906f22d0c68983e307b63e746b042998a2e007e00f8d25114a02940fc80e50756244a051c39901450396052820b18d607e465781df15460f2c68d86ab07b218f432980e51fae2d0a072c0a503be082c63583d90c8e1abc2348f651a260d641f1401f81ca00f466a8d25114a02940508083043a007c028822c81cb335455180e5008e028403f829881cb2a8c6928cd518d607bc0cf83d90c8e1abc3228695014a087404180a1008a01245cc8d130e7a346c0728d27054a348429f91190e9602f4643874d16850a9639b8299817a2d0a072caa303de067c1ec86470d5e190c339861b0c7a192423490bb017a321c5a180e51a42446424f40e5833e00b46d8829919fe09b407e82d301ca0c5c1528cf08c0b346c5a18d270a6e0e7c26084030c0a321c0db91348eef3f4c0018d448e9f3c9c31e86490ca6348c6eb8c87168606ec81a420798d6335401e82071b021d3a103c2070e9f32bc3a28d270a9a0f8a3a2c6b11a4214e40d083db1dc20e746898d51212a3c9a395cde71a4d11ee6358463154633540cf83e30a9a349c23d8d1322323f44366863f02ae1ca605e81df0bb636dc5a146b18aae0f8a1ccc5c308063482051c03d20be32bc0f484bf0b86348401e905f195e0f8c2aa8d270912028c81a806f1686) (q (ReplayFast.packedGroup 6 0x1bc643818f009e349c00f836f1f9a192c3478317163a02ec68d8387004d0c5e231836f07160e3c68d8d1300761942037cd2700aa34842448c6b08c600d40278003003e0dbc0378caf03ce2c741c5838f1a36344c29b803b06aa0d0434686950d5a1b444a684a316860c5c33c406f80aa3484635806f009e349c0018fb5168637846bf8b1d051206dc1d8839d1a360e7c2018880873b156c1214289816e2a8a02ac03518d601bc0278d270006007c1b7855900aa321c0948caf03ce2c741c5838f1a36344c0fd8aa3045b070c12141fb88de00ec0c6805306ae440c7e341298006013c7da8b4302522c740d6c0b7045904a66f0804e80ab37545a186df195e079c58e838b1a3602fc77e8aa2806b31ac027801f06de00d46908463035a32bc02a8c87031e04a458e83531e663eba094c36f07160e3c0948d1a80ab013c0e48aa31a4e13040378003003e0dbc02a838b062e00f4302809e8393007c1b784a50c8a184434a835309be07220d6cc6b006a01bc0d6804e8393344c1c78b1c835b31ac6908463003e0dbc6f08d91163a01d4019809d0c1e19042018d44806b31ac037804f0006007c2ac8035035a061c1214055963a0c5402a41ad995e349c48881c303722a8c64383dd1fbe2c74325838f0c7e055c6894035800631ac03780350e42070c3ce4035809e000c7da8b43154600d4089406f809e349c001801f06de077c10981fb163a32bc18a84c100ab34641a9404f9a4e000c00f8d25035a077c1448055195e07ac0f48b1d18d6011c38b907d037a40846908d850882116c0278fe70669013e68983331a4a349c6908d2906de3bf4643839d009e01ba02ac1df1a4a0dbc0e481bd1fee40841cd8d851a42110c22d8481190e344c6e68d2906662d0c02a813f073b0504298848909763f1c2fe864b0d821aa42ba84e08393349463581f303922c72152c05509760dbc7e3864b054a344c1ce83890a66346a152c68f0a250a260d681df1a4e3494001801f06de2a8c15283c7195e07ac58e87171a421174298828906b20e62144c7171a4236141c481b11a36321c1ad8288878f2a8c69284bb0006007c1b7839b190e0f1c690845d0a62066c1cc839d079f2c74816869c878f000c00f8717037e36141ca855d04850e761c4839d1a3615c45a143ab8ada41c21cec0491db50a9669281ad18d607a465781f303be0a921cccaa30756344a152cfff163906b66938d250976000c00f836f035a348424485310af61b5432986ad054a0e6455183c7190e0f3c6578dd71fa6146c5a18079073a01647ad8b1c879f06f40fa813f12210f1e02081bd073632bc6eb83afa0ce2d0a1ccc2a51a4e007c1b7857b0db6184436c8d890daa192426f8d1307321a2c64343998006007c1b781b107363614657820b163a01e4014809c854b349c00f836f0af61b6c30886d90c821b543298649000631ac2528aa3054a32bc6eb8b4306a62c7418b8c87031e348a1a9c0331b710c5e0db9034854b007c1b7857b0db2190463584a515461b5432485310976000c1528c87031e45847e68b1d168607e437542a598d612945518003003e0dbc0db84550d8e2c742018fb2835b349400181ad037e0a940388aa2854b000c38b8b1d003e0dbc01482a5037e0e6c0fa8c87032e2442152cd1d195d06b60018d25035a08b655181c300e108660e184bb039232bc1898c87091a40d45a1916b1b5d072601e8d66835b31ac2348d2703922c740d68c870cee000a0e4c4691a4e000c01a8caf0312321c0d6c053031a12343018174831337545a18dd70cae19041fc83d8806b000c0fc888a8007335401a8d1b031234840e48003035a007c1d78cd50a860dbc1c787151a26061c0d9846106aa321c24584a30d961b34324868f02ea00041a041c980061ed46358cd5031234840d080351a36000c00f836f0391062600181890a9608062479082831300d468d8003035a3354693853b0312077c3da804108fa05a40c381b3190e080465781a9098212aa100cde1075d062601a8d1b19aa349c29d8003035a007c0c482191a42080465784c1075e0e3c38a8d13030e06cc1aa84610e1e321a100c0351a4e062410c85650006346c66a853b0402224a10cc0351a36000c0d68cd51fee08641d74189806a346c0018cd5003e0dbc63581891a4206840e4c0c7163a0e3c094c1291a25062663580351a3633540c4818b81822d0a0c4c0351a3633546938003035a007c0c58c870312031c58e838f1bc2344c3a78cae83170d4c0d640358006007c1c58b1d19aa1a4c001803503be007c1c5818b19a900d6001822d035a010400f838b163a0e1c689803519aa0dbc0e48d27054a348418b8caf00f2027430785f70b5a321c3c08398862f06b40e48d270006007c1c58b1d08f633520e4c003045a007c1c58b1d070e344c01a8cd506de07246578201205a1a4a0e4c07903920272116c003003e0e2c1c38d1319aa3e5c11683171a4e000c00f838b1f2e2c741c38d13006a06b466a836f017202745a180790b4232ba18bc003003e0e2c7cb8c6b163a0e1c6898035035a33541b783c71a42068429c87330c8a18fc308865d017202745a18079062d0f1e001801f07163e5c6358b1d070e344c01a81ad19aa0dbc31d863d0c8a192430880b9013a2d0c0028353190e06247e3435383764512001ccd506a6346c00183af818e) (ReplayFast.packedGroup 6 0x5ae0fa8caf00f2077c1138053048e05ac41b8cff053a3fcc32a8170831f321c09f8027163a349463581f31222088c8b0863d0c92191434a818d031e2a8c1f78d1119fe373c14e8d270c1a2d0c2d08d1b06ee419c75f832b1281063e4888c6b08d2321c02983ef1a2233fc6e7829d1a4e254c750860d090e34845a184b105ee11d41dd418d804e04fc58e8003031a000c0268916831b08fc35e413f831a321c25b813e831b009c58e8d2522d6321c0cb8aa3031a04fe09f8d20831b14bc001804d190e15742a984771fee346c69387fd03be08fc24684bb195e01e40e989bd0cb20f0489d409f88123b22013c027013e07e4121409f804e023c11380031a4a321c65784bf0486082c63583ef013e02ac0c6891d083211247b6418d831a40d4551409f990e344410581df16861b0c32b85f722d609f43064027804e321c0278d271a4a020c0fc80a51e0e027c1b78c6b009200f42348d13154606341cc8d210aba07ec68d4027804e321c1058d851a261c5c69080a51e0e0dbc37d91351545009e10c85530aaa34946438caf18d6348468d84bf091607a40c78001004e36bc6898f651685086610c823f1a4a32bc63581e90f3908660018d25190e32bc6358d27009a07a448b818d031e2a8c10c8d20839326f40aac04d114902be05784931f7a3fc418585e7081a132c7c940af815e369206ac599057e0b1442440c7a1f217a204ec48b094101de18d8b00806700cc06480c3163101d6247805988ee12d201ac041200900ce53480c7154d00be0178a69017229ba017c0bd01862aaa016cd952175009e1aa8372803f11a47d883d88007000c01380350a9e00b4342820d08fa2a8c0198d21003e061c0cd8169190e00247ec401f800600d401686851546007c0178b1d01aa007c1b78003004e00d4016820d0d0a2a8c2a780331a4201640d68c868067123c22b402f8d0a2a8c1b7838f0e2e1c546898d2103620a84230802f09be321c67f868d0d2a1a5c029848b09b900b6013800303a231ac01a80270006007c1b7802d154602746578075163a00cc0f383530c1e19046a284631a42070c37840759fba321c635821300ea2d0c03b8d2109160c5c58d8d7480ef153c116407584261baa037c5c91e4900b66358003006a007c1b7805f00ee321c0aa8d1b00ea32bc0168b1d03ce0d4c307860b0bee10ec037402d805a0dbc1c78d1308de0d5c1a0868d0c9202fc037cb4300de33fa03ac03500063ed46f0807482ab31ac01a801f06de0e1c1c58d13163a11bc04e8caf03ce0d4c7998fb8813b00d4815800280ef31ac016805f004e00d4001801f09261c8c1b580771f6e06040dc8d2119fe1b7c65781c903ce2c7418b86950c8a44bc236826d04c234a45cc828319e101de01a8027003e0e2c7108075963a0a245a14035804e000c01a8d2100ea01dc0aa407580ea007c00180271a4a00d46908001163a01dc5518fdd037a0104643848b013a0e542418d850ffa077c65784bf02fb36bc1d7409d9fba321c0de8555013a2d0c0be8caf048b12fc0f58dae82fb07d4121409d875205f203bc0351a420274643801f0006009c6928001163a1a740018027003e349401a8d2100022c74014807506de1a0c65780770c1e17dc345409d803e000c0138d25006a34840008b1d00ea06c47de869c80eb00d46908027000631ac03a8679031e091203ac01f0006009c69280351a42000458e803303e60dbc8b086450c220d4c04e8caf00ea14b213ec29d19fd0006000835902ab2a8c7ee833480030004635820b009e32bc22e815515463f740de8c871b0a344c121852f0aaa346c1aa803908fd05560008c6b04160dbc02c8c8704fa346c0aa8cfe84fb0dbc1c481ad8df6344a0aac053091624b41ad86cb0d9a1b44324868f0c0e3f5426f80690536344c5cc8cf104fe365a02cc1b11f7a2d0c05f892f048500060278caf097e0dbc0f4813715463f74643818f1fba321c245804f195e07a425f845d1b5e2d0c02c8f5b0752346c29e84e50daa1b6432486410d9e09f40aa84a100021bbc750413788ba0dbc25286450c8e1a5436e84df09ca344c29e83891a3500d601380030aa6123c22b80350006074401340358006009c2478553006a115c635407780f207ac04e4035803e000c0138035190e04dc58e848f0aa634941b781f300664584322861106a6027465780771aca2d0c1d48472826f349438b81d10e2e31ac0278caf03d211a42478553026e2d0c21d863d07b2055c5518d13038624aa09bc71718d633fc0948aa3038640d2094cfb90c7a1924037c053181e04dc688829d02e1013e26686c6806b009c24780030aa6007c0dc81810966110c294836b227e3eda013c003003e0dbc693804f004e1a1455180351a4201bc643819b01762c7437d8d1301ab0e1c2bc40bb89122a8c1b7838b071e346c68991190a6e11843a984de80df000c02780270d0a2a8c10681b10e2a2c74062839d1a3500d6001804f004e1a14551847d041a349c00f836f0e2e06fc58e81691b0a0c54014804b1a262e640948caf006a321c029805580aa192c0cb8fde80ab050c199868f0be636a406a8d291af633c201ac02700061c5c58e8dd5035a2d0a013c04f1a4e000c00f8c6b006a0154690806f190e009c5a18fb5195e079c58e838b071e0c5c68d8d130d2a14dc1aa86d10e95009e63580551a42))) (q (ReplayFast.packedGroup 6 0x14425f81430006013452e8d270236348422e8489027e25143a885f90472197c32d865d0d8a1ab436085ab1aa2042c85c9132827f0d4466a411b800a046c03b805180262a3466a811b195e000c0268d25000a04fc11081411f7a2d0c39886530cb608e406080bd1a362a8c2a88050828308842b0849106262a8c6ce81f5168504fe66a8d25097e36146898467027e3ef45a187310dc6196458e86dd159a139209fcd851a2634942b08ffd0dc62c7201ac1df03d62c74000859a802700146928caf00ae046c009891f19fe01dc69081af006a2a8a03bc47700f9004e25f823f1b0a3b9c03b80131a2634845518b1d1efe119c0f583790d21046e6928caf000a31ac0f4811b19aa0874488819f03422a8c2f88d208237015c6578c6b1a4a07a4002811b00b2247a08dc23f1222016667f81a3034a046a02bc003009a001402c8057036206d40d98cd5151a2a8c4ab81f504422d0c09f874d053104fe2b0807480af01646928caf097e000c026800518d607a44ab8223043a06e40db823d1a422a8c517813701c9014602b8050823734847f28aa2814702fc68d40598146000c0268cff000a01646908035154606bc48b405989220162051cd25195e12fc001804d000a31ac0f489570446087405184931fba060455181d1027d028e001804d195e349463581e912ae08741118469097e001408d84e506de33fc0518246827f007c1b780fe8147000c0268d25000a03fc7f18d210abe069405180e51275046e6938d2503d21b5436c86530c82375c5a18dd51a4240d42528aa2815f01740959072814f04ac1e64089836a00d203ec491096501de0d8902108823f9a009c1711ff6004c38840398372154c89f80ae804f06e47f1800980122ff2002c027030e000c6928c87009a1f0401c8cd5000a01dc58e81f100fa348429f818d168624a40ca407d9a4a335458e81f1000601340c380b91686022403e81c11546062c2968d2680fb349466a8b1d03e2000c0268c6b044a458475a863f1a4e197429a823880ef321c03b818f038d01de0418cd51a4a01dc29785350a82349c68d848f05ee2d0c17f8cd500fa344c05e8aa30e860d1203bccd5030e05045a1818f18d605ac4948aa2800b00e466a8003009a34940138187195e2a3425f8005163a3eac3ab865318d6030c32d8aa30472070408d400580722a346578cd5000601346438d25004e061c0028d210916117429f813f031a0fc455186e91685001601c8005043a321c66a8a8d0f82000c0268d25004e061c0e08aa3065207d40c582e11686349c7268298800b00e45468cd5000601346438d25004e061c0028d210a7e04fc0c6847f1545001601c8a8d195e33546438d25004e00142a08d1b00fa344c03b81c5168501de5468caf030e07d421d8aa30c7a070414a4005897e000c02681870472050432f865b0cba2d0c32085f70ca61b04375807f03a62a8c00283d902ea31ac21b804706de029a01cc7c11a4a009c11d80771a4200e4657817d0a623dac693417d830e08ec0948b1d048205f44b0412988ba379c0528d671a4e0dbc024803d073100e6643848b047609040c380390a6214f46938d1b19fe08b458e81eb048a2d0c2958e4d05560c34688829d12a900e622e823b0482061c4b081e903d631ac58e81bd008e086476d8039168501de3e080270476321c6928187037e070c6358aa319fe01dc657827f079d01de23481e900ee04a45a1427f9a4a379c0528d27205a0a945a1413f9a4a335429f8003009a2a3409f427d87520f82116c00101490866551911906b60cfc68d41f5817a33520cac0c3154505ae0f78003009a062c69380c91a3615440b54141830e050463581c105a90506001804d03de11a411c865f0cba19042fb86c11f72055c7e48aa31a2610dc1b78f9c80ef07a40a0402f805e01da0c8c047126a03b42ec418f810607fc783417d812a229a0b8c20b1e0d05ae24782f6828310ec31e83d880eb03c44534027804e321c66a8075031e34840a0816b008205c458e80b9075d05c666a8d21032a01d40a0816b032205f468d416b99aa0654692853f0006013463581ef1222089411c865f206a17dc3c08b42828333540ca8003009a122c551816b03ea010c0ca891100a6349429f875108ba122c0a0804703fe05c465785d71a5212fc895894b0d9217f20faccd51a4a077c54681f1032f2c747768ffa82d72a8c6928cd50a7e05ac14c418f804e321c03a84b6831714d4016417da06a062a03ac52f19aa349403a8d210ace15840ca817d031e064458e81f1122211ec110419180ae0d0a0c7ccd5032a3494001804d18d607bc488821d0b422d0c0c6cd950f0105f629780751a42159c2458cd5032a05ac55180430ace14bc0238cd51a420654692845d091602f45a18edb0e06077c0ff836f08bd05c61458281173233fc678861901fa0a6c2be867082d72a8c692845d19aa31ac0f784a51222191c11280bd0d5e2d0c2518f2f223101d666a8d25000601340b5817d154606342a88d1b01822d0c6928cd502e201d44889035044906366928cd502e224442978003009a349c8a48b4320ce40d4020822482fb05c4297802d1a4e154414c417183be07c40f78b1d1ffa31aa0b5c19119a904fe6ca868a804f04fc013818d031e2c746438d2500061af40ef81f5195e12fc0b58aa3096e0104690848b02f9) (q (ReplayFast.packedGroup 6 0xc5404a8dc90949010e11d80050986388408f8043009e346c74e80c502ee14142f38b1d001e01fc6fe9040805b021c014c05b003f2a8c0028c87003e00a42a7855b048215646938d1b1a4202fc5a18fb5195e01540248b1c8053007c2978c871546000c026800519aa064c0148d2100a6349c01681df0186017602e8b1c80a72a8c00f8cd5000a153414c4029800a155c14c401f990e2a8c002801f00ae00a4690819b00a6349c02c8b431f6a32bc02a8b1d0426017202ac19b0006001418a83dd067631ac0ef809b1b0a06b2029caa3010e09f468d819b00d2247c48e83c9123500a602b801f1546321c029800508e202247da8caf0146349c0538d1b00922c7418a802907ba31ac10681691b0a012c6898b9906ea0152024c0050e2a084c76d80a518d601241b781fb1a25029e0028fb5195e009c58e83dd18d6083412140a38de20012044c057010f2a8c5a1805980b2028a03ec48f0e4501660028113004f0e2c169401f990e2a8c0018005030e007c02b8fb5047632bc02c8d21004e349c03b8b1d062a025419d4077800a017605d80a4804f2a8c00f805700b23484002823b190e017468d802700d30dbc00286fb1a260e3c1e5405d8a5639341d491231a2a1c8a02cc0051f6a32bc11d8187190e014c0df8cff18d601646938fdf07ba193c58e860700fe02946fe838f07162e646898d1b06ae01a202cc47101ce096424782d7084a448c2da87231cae0edc04340579546015c68d80c919a9015e5518cd5000a081c1f1401f95462d0c00f80a2804f346c55180a50795007e02b823b190e2a8c002801f1a42017402c80270a1101765518c8700ae08ec00f8d21000a016411d80e708fa072a00fcb43000a11c4100801f0716044a02cc36f070e06b202bc51d168501460d88d9d089611f4106816900163ef402e80510a0a142c2ad8e25016101460d8820d0b0e11f40b4804b048613d46e8404f8986124c293830b023d010e2618ddc807324d408a403380662a6458080c519a1009e470801f080e1034054401f8a0e131c47040139f3213ac0524005800a004c00f839b19aa009c0d98aa300720bfc0214039803e00140138013073633540d98aa300720cbc02883288073007c0028027036a348469280130736158466a853f01e2000a013c00500261df4002801f00260e6c66a8d251a4e14d4013891f000a004c00f839b19aa00e45a191450a4100e600f8013000a00e40ff8b1d073602e466a4039873633543538b430172065a013c39b19aa15848a28089004d007e009801f007213346a74039809e00e40c38c6b1a4a007c66a80130006001469380571a42016478c808f091212ec29a81ef08d2013411c85f90cbe196c32e841f0c821b3c35686c107b2055c24f851b06f644ca02cc01f000a004c6358d2519aa07bc01c804f1a4e14d402b856112c1015e66a81bb065e0ca45518051817a029c5a1404f98d6349400f8cd503de004c001804d12ae0894041852d003e000c0268d2519aa349c29a89bf1a4a007c66a8d270a6a00e40c38c6b03de000c02680050ac206ec5518d9b07b100e66358d25003e33540f78013000a013c4888225007233543be8d270a6a247a01cccd50efa00e2027cc6b0c4a335201cc561228a0c4c013c2d51685007e635801f0026009c0278b1d000a06dc5518fc30d39009e00281b91a42061c0098d251a4e12ec298802700a208ec01c4027800a06e46908d251a4e14c425d81b71546061c009802700ae2c747d9836f0afd015e0fc8128804f061c001804d047a04a401a8956803f0014009877d002631ac6928d27003e01640138d210a62247c11f8911007304a401a4027800a004c6928dd50e422d0c551802700fa110c3638112804f08fc0138911006b07cc58e401f8006013402c89168027349400280130a5e000400f8cd50a7e34840da8076803f0004009852f195e349400281b1003e349c2498fdd1f7a2a8c03b81811686348401a83591222082c089401f836214bc29880771a410006009852f195e000c0268d25000a31ac0f4800119aa08742a0853f0a6a255c68d8d211a4e007c0dd8329154607d45a18db1061614aa00fc62512210006009852f1a4a001400081b9036e348455185310a7a349c68d801f047608b458e80b716860ea4059401f98d6001400081b7154632bc69281e90372348425f8003009a255c111813701ca26f2000ccaf1a4a31ac0f4800500ae01644888223003e349c24980390302348400080fe803f004c6578d25003e001202ccc6b00b2001202bc0130a5e091a00fc1e90a62348418981891545004e00280570026007c0d881b300b73354551832f065207d45a180af0085007e009818700ae349465784bf000601340028c6b03d211a40288cd5043a046c4c68419027e349c00f81cf00b60ca46f4885b061623b43798992803f000c65781871a4a07a425f81bb065e0ca455181f5003e2d0c04b80af163904fe11c865f0cb619043298776823700146928caf097e015c0098c6b03d2014466a811b027e073c02d832f1bd2216c09c413f8376154414c8aa282373354692846903d2061c001804d0ac206ec11c8aa30cbe19047dd4051830e000c0db823b1546007c1b78e0c802732bc001804d1a4a00140098cd5151a01447de8b430e62046c3298d210cb60d4411c4051802634946578cd5151a) (ReplayFast.packedGroup 6 0xf4407d40a791da40c44758421067223a204bc4db00fb437484b4069804a309a02cc3a71369015604782e309a607c40f98f79050e333c88580fd1fee2a7a00bc2e3002e0dbc052805512ca01643a3881280b31d1c02c841d131e025c08585af1e2e294c314836513122c5c29182bd1f4225d202cc74706fa263202ac017061e1a944ef401785c601640348965083e005c409880f0e361c7471585af1d2e1acc35a85730c5637dc2108f170d32171c406808f01ba134c1e883eb21aa0d1c408812702fe0c343f5401785c601a44b2841f00b2029c00b898f1c5616bc35a862b1bee3c5c34c8db30b8e023c06e857309a610841f590d512fa0cf43e7898a802f0b8c02a801700fa0bd4185830d1cea239c600407d860e03e403e814d02963dd200bc0551c561ad4315832102720c1c07c84211d2e1a642b980dd07d60d1c2f3817f0822005c09a405585c61d943b3897900c6015403e8a8b063e0c1c09783f5226d015617187670eca1084192832102fe13c41a3858b07d60a1402a818503061212053c2e300d2259420f80590a5e097c4c287610eba260484b842702163a5c2d786b30d6a1adc2bb85750c5637dc78b86990b8e024404980df09a6029c52b84bd0c9a13940ad85910daa1b645da866301ee02fe13c825117e9029e4c0875f0ec60c94190817f12ee3e54219856880d301a44118419010e1f2c31586b50f4a214a03ec42105c605fc278858b068e0fac0ac85eb0aa24282034c0690e3e021c4e6406980b2277403489df012a271c78b86290c5a35cc6f88f3b00fa0bd4185830d1de6241a03ec9c7065a090483c406993ba277c09c8321083e271c031852f0f9618b43178df10c263cec03483bd13b217aa034c095019602ac53e89b080b30b8c053806900b2259403e8991102a263484b8e970d6a1adc315869b1be2108434c897b01ba0d2203ec41f05c601f440988170e32109c1ea8e2b021616bc74b87bd0d661ad435b85770aea134c26a862b0d36108478b880d011e024424c90e1067a0d741f6834d0cfd01f620f82e300fa109c1ea8d470d661ad435b862b0d3602fc3b68769021616bc3de8f170d32134c26a808f0122024c06f842112fa4384031833d1d9a0d7c1f6834f000e19fa05fc2e300fa351c35b8421017702bc4ac407d85c6263c4bc84991de225d4185807c815f0f4c031869f0d3637c41f940ad82023c5c057862c80fb018c61190791516070c196405980d2016403e80b110bd01f64f2807d010f0254781407d883e291c3e586290c5a35cc6f88a3b1e7626cc4018fa1121a02b4752405980d2029c03e8059010d01f6118809500fa10641ea84310d7e185421680d101fa300203ec07d012a0b8c05d8d15149628f4841849907a62b441c58c18817708c404a8c2717d617d456b407d812a136c03e83d5184e2b5c1c58c1c80fb136c04a89dd05c6309c56b8d151f320e2c6008c1d057a420c1e98a1f21421edc2c58ee880d3029c1718325064204e403e8965084201a44c8881512f62634059d0971d2e0f4403186b7015f1a6c6f880fa80d31084171896500d2204c40b880d0e361c741ea8d4709321ef435a86b709a618ac34d8f17011e438419e834706c617ac7a180c30b76402466f406985c6259403484d312be0f543de4069883e108417180b31c561ad431580690ede1dac4be8f1700c6023c870833d068e3b342f58f431316149470f406987aa0b8c71586b71be21a6c34f86b50c56108474b87bd0d3215cc19c80af01ba0fac3ad875912e20d1c2f0806881670b8c3b2898f0ece25e477889751f4201a47408a7d0bc20ea41c6407d80fa02cc1b489de816701f452480b1812a042c0a4408786d2218a03ec07d09a6107c2d790b50f9501f620f808700fa1fec42f407d814e021c09c8321064a01f409c80b1148e44a41e88a3e8163023c20f8f0305c63e643e48a3b0f9618b46f88f3b13663e840348e81055629f42f0874d0719028e58b8ccf03e2343203ec0a31366278c17182bd00fa1512043c325010d02a66da8e2a814f0b8c05380a9014a21f44c0898307aa0f8c60e40a7814e2592054c72505c602a452087fb130502a617180a912b502be15e87b91d0502a619282e30a12029426d8706814f290c1b48a4481470b8c7d084ad1d95021e26d80868137383c8a8408983be0bba043c23119c501fe117807480fb3dac06340778b5e042c33f40698c0229f405982aa80bb1ec4026873a80b7242c026887280b3042c41940578b261aea02ac27b0551014e26c823280a30134151404f9c9e275a024c04d1159010e02688a8805b01344554029809a1f5a013c04d10f5001602b8003003e091a001c01f0006013401680291a42015c0028aa3003e000c0268027163a025404b8957041a31ac25286450d2a137c6898387137500a602b801f00060134014802d944e346a014c1bf18d62a8c02c8b431baa321c0028fb5195e009c58e83dd1a4e0ea403e401f9546001400f8029005a153c2ad82410ab208fc6938d1b1a42010c48880491f6a01446578c6b03ce0172024c0bf1685010e0148005005a15646908359154500b6014801f15460014021902b195e00b47de8dd500a2349c6908c6b0982090c0ef8213094a2c7431e83151e1d010e014801f1546000c0028187047606e40d88d2118d600b47da8caf0086349c03b84c1163a)))) (q (q (ReplayFast.packedGroup 6 0x15e21280ba80ab0da44b140518dda1ae437286bf0c2a1adc34f83d50fee014424d80ab0b3a152409a857309a63a42014c029044e00b600b888e805300a405888251c561adc6f8802d13660b844b082b9205e247a016c0170612258481789e30f36247a014c0b1005a25944148055020a00a44db40559c561adc6f88419061240bc02a8a4f0f5a254202ac9e90f9a248a016c05f0162015420c801705c2017402b902f005a255202bce2b0d6e37c420c801700ca0e8c49080571d5501964da87cd1229017e058801710b60c2471586b51bee36cc2b9805f205e258c0028cff0386459a02fc071000901764b389b9205e0e8c492405780be001202ac0b1002e0b844038827205e1fdc24d84b71a41014603280ce8087005c42d402d99aa303c121800319fe20dc0db829d190d00a620c88290746248a00bc029002e0b940e44029802e0b94016804d00aa00a402882b7008616d402b86810d0e19d470b84351d32162427783b307fa0fec20a8e670e1a0b6c02e82490c45015e805805680a3005c014802d009a1a843eb88a91bda21c2014c02d009a014405680290d661afc7008689205201fc18c4029805a013474c83fb0052453c4564029805200b2056c043005901fe16787e880a301440164055802e0b94174802d00860154026807f0d0e385c03a8f29113d01fe02686fd06390156026807f046e224a016c017005a0b9444e402d802e0b9417480b112ad005e00b89df002e00b402a40979d0a3a2a02ac0171386005c1718965016222aa024c6ff1c55005e024801713c2015402480bf00620124171895f114a042c20f85a913ba208c17090b70f9602544e786290c6610847008709138e3aec2e38063015a143c269809707660c942b140bf802e169c4ee8e2d0e26208c31c88f68153287402688b480ab0724024c0550152005c02440a9802e015406389c480ab105c05480c7027a005c02a8417006214bc40f90970d661ad47008df71d16439c0698e9708ca425c35a8df70d66295c20b842704be042c7818f0500ee12f406f837109ca178c36a8bb50cc602fa069c8bb056a3aa2063c05505c6005c0698897103226540858e2b1d2e17fc35b89870d3637c421080c712fd034e018805505c6034c44584171d321acc7008ebb0d6a18ac2d78def0aea01f41718427021603ec08e808f0976134c29787550bfe19344ad8515084243544ae40d380aa0392068c5750c99032e0ea849481933de43d580db0f4502d60a982d91409029e3e588ac812f077c420408795f607cc6214055810e16bc3eb90971bde1ad435b8df70d3637c46b580d1115100c601889df00aa005c01889e080ab00c4452803101a600c44ed82e30062257c01888a50b52042c40440318062015408188aa80ab00c44f2803111560b8c1b489648063029c03a82e3014e025c20b86f3006203e404388748063029c171896100620c2404b80a705c616a420b80b5212e37bc35a86b70c5637dc34d8df121ce35ac420832501de032478180551e0902d604387e2814f025c20b80a7015301348a988a8814f025c05482e3014e16a420b807d09b6201a053c0970062105c84b86b51bee439c26886b71be21a6c74b86f305c602d4078886f014e3c1205ac417212e1ad46fb90e709a21acc70086b70d3e0b8c2d4830901ca163c7b48eb9122214d4298817b0b46222c74b85731e0a037407e878d015604cc09a83250816337c05a83ea8153207c1778097082e425c35a8df721ce1acc70085a9027a27042c78eb91ed214d45f581f7041e08245ee8ad70eae2ed204bc097002e236400b8097009a28cc08582e30196264a04bc0170092005c2d7841701520b8c0808097103104063e38e97212e1ad435b8df70d3637c42688995112e261c7828421067225fa054c8bd146a212c7158e970f8e3c1435b8a2d0d3637c42108339145500c605480310152005c02482fb082e0ee207fc6f310e903e64498e8911d903c64778e89112903be20b89910f962352073c2d11be902a600b80e701de26cc054889a81df425c35986b51c0237dc74584d113cd039e07389ab05c62552073c01701ce425c3598e010cd5039e17190970d66380474589c4806301343f191251365005e00b804d006222a200bc0170062270202dc321063e092a018c05b0062055202dc017137a00c602d80310059016e00b89c30063016c0188017009a03c4438405ba12e1afc3448031002e402c4938057809a1f6c15b82cf063100c600b889d0062005c07390970d6e37c435a862b0d6619d44ab841704be04ec2d78e970d323c5c03e808f09a6207c02b805b01de39cc6ef405b882e238c219805a80af057406e857302160a4c8138c01213e03f40e18a8a8063005c44e8031002e249c84b86b71be21a6c74b8017107a1d1c50d8421018e2862018c427082e425c35980fb0d6a18ac34c810b023a00c435b8df10d3e19d43348e970aee15d42d7807d002e03e417a81451aaa0b7412684bf00f2207c7418eab057a17ec02b40fb866e0f9403b40f9802e04f448040f79016410c4b8409b81361a62078c73f1c95039e00b808881cb0b8c4b140cb883e076a00bc01701960b8c44540cb802e22ac00b87d7002e22a400b80cb212e1adc6f8869b0d6a37dc20b8d6b1c160346450889f0842031e03180c68197005c45240c9918a108446083a5018f) (q (ReplayFast.packedGroup 6 0x166221844b020d006600188f4800f025c02f80070032003c83289a713d219bc4db4019800e025c74489ec800f025c02f80070e16000c00c800f00b24194029cf370c6a0cc403b401980a627c44354007800e3cdc3d38826800f017c21080970e1602bc00790650006106405886e10d6635cc1d38019000e26ca058c63513dd02be0578f3704cd02be4ff883b142a02bc5094097800623f402f84210006025c79b890301661fba057c6ed015e1ada04bc003120a1e9c3fa405f8006017a02cc00300be003c8328e2b0d6635cc02c4093824638aa02fc13900bd01de73a882c80e709bc5a4402f81e620ea011cf7317e9000e01187a7000601ca011c00301c9001e0118e2a8007000c003800f1e85008e07b89f4800f001c3d380230832000c003802f016201dc17380930476223a049c4191c561adc6f88097012627da04bc097057224da03bc969012e25ba017c0070f4e008c184802f004201da04fc5db0b7a3e5a010cef90482008203bc003004600bc184807705ce13dc11f85d714e6242409a829f011a3eb203bce2b05fa12ba017c0070046000c0688e2b0d6e108c4d280af1335008e01180030852001a011c023000e000c01780538f4e38ac35a8df70c5610643a38f050f963c5c6d98a0301ba25bc047857308420fac27c90d513fe0cf43e78a06805f1e9c2d4852f1c561ad46fb862b0d66380420c84270e8e03ec3e58f17011e439c26989a50ee6267475d8421097643540178515013d008e00387a7000e000c06880071c561adc0018023142e28543a38a03084202bc4ff4023934e38ac35a8df7083237ac029899d084238ac35b8df10d363c144d283391335001e00391230045001e06f84190216008c00385ff080201dc423886b1c561ad435b862b0d3e1f2c1ff88190ae60b9c069407781be001c011800308323a1c4228e2b05c21ad431587cb1c26202c8ae8077020a26ca003c0230846037c0858419061217fc003885d10d638ac35a86b70c561f2c709811d10320374047850122ba438442a8869067a0f442d282711ae1001e18480230832045471586b50c564574003411581be042c2ff830908320ab474c86b50d6e18ac34f87cb1c260474047811510ce1cb442c884f102a163c24e82e70f0a20041f3834702f63a4c2ee4115904e2084082c58f09fa09c46c3402381be008c41440f78d6e37c434d86b50c5627cc4f78e970d32108419c40e58006038206fc0031035034e28085d681a31e9c4d1409f8f4e267a049ce03132d01de41888551d0e20fa02fc017181d015e52e837100ed000e00b80030f8100b612982a880070b8401687a9000500b6001802d00ae005c026805f01621e6c6c64091a2ce33fa02fc0b1100d0176186832880af02c44b1402f9bde034403e40299b0a0d2a003c7cb100d000e014830d1c8a000c4f2802f00520c348178007000638ac35b8df100be26cc15c891e805f000c71586b50c56106402b4007904a000e003800300520c34722802f0476024441489e900ba26da048c30d0dda1ad4315815d0476391400b82ad0552094c0bd80670226042c22185c509fe11e44ea8119019d00be0038029061a391420c86ed0d6e37c401789e90f5a248a017c30d1c8a20a2003c003005e001a019c30d05561e3c53e400787aa3d8435a8df70c56000c014830d002e1a646d980dd0ae6033c0698163000e00cc6a58f5f04b900ce833801e805f10641ea8f610d6a18ac6fb8f170b5e171c0478804800f041415540038dda1adc6f8869b0d6a37dc31586b300520f541868e45002e10641b4896506fa16bc78b86991b66171c0478093012203742b984d309ae135408a80df000e1eb448880e5019e00bc001805d12e6108407b4003a042000a017c2ab02f606c40d98033005e0f841d485ed07c6185c04f4007884e106407d8769130a10844be90e100c60cf4766835f07da0d3c0038076822b109c40b8719101e15d4210880d21c2126419e835d07da0d3403b411388b2041e70f85ed099a130c10e41058972007a02ece2b0b263d4c2b986b70d3e0af4741849700b901de20f807680fb105c03e4039810200e206ac18701a901460f880508207005c7c34101802e0bca07ec017206503e600b812081e3005c08340ef802e4132072c0172081036e00b816681a7005c14840cf802e0a5a063c017051d02fe00b828c8177005c17840a7802e0baa03fc01705d9019600b916280bb005c0e6405583be1f7a018c031065d01462cb8452805300a4028805500ca0c2471586b50c56106402e805680cb26cc70189e680bb0ab42c2806713c6017448f817b02ba08ec276859f0886171202ec4190866272202bc7cb12c1015641280518052014471586b71be21ad4315841905c2015402b87ad124a40bc053896680af0b8402b8065205e017202bc0bb00ad01564f5807f00a901460148827083220ac0288e41103901462c782e1002e216c1138369100e40bc02840658832163c7b48e2b0d6e1a7c0329087123102ee17082ad0b0a10642c78f6900ce005c05d8e2b0d6e108c057891880ff01fc70189b480ff1e4403382e1002e161403f8921017708ec0ae817b015b13b47a284430b3d01fe1ea82e11c561afc30a8017046a01843c68f8d0156274c09a85010822396202ece030c41015e02a8e2b0d6e005c085836900ae256c37c80dd1ba1) (ReplayFast.packedGroup 6 0x33c42ed82611b1d00460a5814d0021026e6678cab03ca343204bc0e1113101de00c86d280e700640d4805a80c3006402d8073064a0182039c0190192016a031c3250929017e88d8bb480b7222c02d888b00be013407a895680bf222c0268957000e257a02dc00312bd01660cc809c80a7000c44c4027804e245a024c0f900920164012824b17623044120805280b3012400c8fff025a09040eb404980320c7c0a7805a80530064066402180e62d42003c007083201240144007800e3a7445688a9004201dc4384029804200640038e9d11162394744896680430064001888b000e00a418480210006229c02c83090006017c09a840f115216cc6a386b31c020e8475c88a30a1e0ec202fc0ab000608c43eb878d00c6227a02cc05f000d00a604b80590051025e014800700061f5c43d82d11802007467f40779cc21f5a014c88d000e3a740148017003201dc049cd851f12020e86185b680ef0ac400e801900ee244444b886f112a0c1475182c70dea10ac7608269175901de158801d18022ed40a88261111210ac4364029800e007400b8019084610f40148c01012e244202ecbb5182607845ee405382a23f2a014c01d002e006407c8fa70f8a37f443e4007800e00a2021c15110f500a601488aa806309bc61540298052170400c80828053024c0188309002e01dc77c80430062024c00c8309002e00a4205813505f2007a014c0290551010e04980170062000c00c804300ee22a474b857318d6007c04891350ab239b40ea8cac8087024c00c90970d6a37dc00b84171d2e15cc06780eb150a026a018c0770126017400b8053048203bc2e0813900860c9c17a803080a7024c02e8017082e170409c904701e603ec83080528167064405240938b82001c0494071825a01c412540ad83d6326a04dc3611bca30ea03bc5c10032020c2e0800700ee425a04bd0fb20d625b2041c007111501de35a8df709a2229a038c0831bf900d6692803518d501865da8c2703e62b5a02ec5c1000d015e3718d0680a71f4c37987e880631fa47988878805f442471a8256803300c402e802f00620c24156801900e21614029817b05ce08ec04b405380c2015c82e8053123901c6017805700323a7403b40619046015e017803100060064184915d00ae01c445380190b0a0ab41738d470d6e1a7c030858f01ce21ec11d817b012f057403380ac80e3000c184915d114e000c02f88990b1e0b246c3889e80bf000c02f40618032017e74e88ac805f00bc01889b10006226a019ce35020500be0178139006601764ee8059800622a2019c02f02720164019801905ce0af402e805f00320b9c4ed86270cca0c44194405d80b20af4017813900320b9c02e805f847e13dc8ae8ccf0bae04ac2b98b41017a3aca02ec059005e04e4001801905ce229c001862705c20f1443d4059805e04e4411805780061f5a019c02f0032448c09c4031827200be3ea8019803203dc455402d8452077200cc02d005e00640ae902f05ea00cc06e803080671e541c982490ae6031a018c0bf019e15cc124867c805f00b4068879f005a034401680190476003c003802f1e8604e2017c32d05ea0c344d0841f01be43dc06980e30136241a016c8a5005e00b400c823b0066005c018885b008704e40798851064d00c611d801701ca216c43c402d805a006411d8033002e1efc02e8138805b22940178019047600b40188043012500c64528417006203fc46c403190e20494456402d914a006401780310126019c185802d02ba005c0bd82ad02f208ec02c81130b8a13fc23c8471019e073c01f84a91ec6086a018c019047604e4018803381262292017c8a5005e0064170902f012500be02f88708033006401781390066000c48e403390f600660178019002e0c84019878701a100ce00c8033002e015c029c06100e22a82019c019002e00cc06887d90fce1f8479b87e48067025c00c80170f3e2294454881b0fce1bdc3ed4019803200cc029800313b902c64f083031361014e00c80330f36000c4114033827200ba00cc02f006604e400c8309209e014c3f388d311ae236c16880b080a7229420b87d7114e1f344544019803222b2019c02f114a014c09c82e1209d006600c802f006604e200cc02f0272006411f805c80bf229484b86b31ae60e9c44d402f805e02cc43d402f805e001c04b8105002e042c8308a4b00be282a082c00713ba0b445fb4097800e208a017c02f0fad015e16882c5116100be454806105a201c4540401980ae00bc00c87db13660b4404b405780ae234207dc883110e22247f0886c81ef001c4ef40f391a2236c43b8fe111b9039620b8fea8033006445340979a8e025c35b83f720a1037e43187f31086391c43040d3944a0a9c48740d1800e01ea059c007123902c62c78096815f000c03d409789363a346a3407d80fa226a049c8ab11323cdc454407d860622b203bc07b1149015e46d841700ae1f9202fc41f08d5015e45b83a311a9014e45584171136229c1d187d6805f22d446786270fc1006615d8419082e22aa003c0190216001c2ff89d480330064017800300a63cdc4784019805e001c00b90970d6a18ac78b84270d6616bc03e80570031014e017800311f500be017805f0006014c08480771bf2024c4224077907204344f9402f8e16017c3cf80771e6e00ba03bc51f10d5))) (q (q (ReplayFast.packedGroup 6 0x21404c80488097031c45d82c90fb9002e11387ab0096028c58e801700d6002c59780bb014e111488080a48097089c0f881e31a4a32e4035800b1a82034c02587270129034e0f88d25002e089c0058d4100d6078c65c80a7088a440467d82651a1902ee035804b0e4e046a052cb1704ca2c4204cc08b1ad9025667d826b1741018e0698063064a01dc05280738032007c3428f8a80c7018c00c80950032018c05d8099000e034c00e80e3064200340358073002203a423e80eb22fe397c37b88b88133025404c88c280e7029403b801700e5018e06980dd0176018c06983250d0a007a031c07701a6029400c806301d3029403b80b50031018e192806281c7026404a88c881a701dc00c80a501d22b5a01cc0391b8903361ea83c3119500d601a8103229902ee00c917701de06a2031c06315f5025e04b85da816311e407c4097951a3c8c0d440539342025c058805311e102c600388991e02265a02ac0fb004d01460f283f0808702c4165400b8086014407f800b002e043403580cd0b9e02ec87f80d280a3038c2698055002e043403580cd090202ec02840ed9176000c51840e381fe002c3978055002e0434066806b01da07c407140ed81be01aa071cb1104c62af2051cafb03ca2cb202ac017021a028c00b85cf01fe120407c800b00d6040402a40d585860acc50e80031165031e02682c305821f92058c25f01aa038a011c0231801024e00b80af113900fe2b785be804f006401380c700fd009e07280b1012601ac00b80190b9e22bc2ef9071089a01ac2e785df115e036400b80ed007e420c30481cf004d03e62b6858c80d701ac00b8096800b001407c8cd4823f119c6de411d8a86348208dcb11157a09ac5974075970a33141358ce680b7229c03a89db000e26cc78089db000623e200cc01900b5027e0ef809e8233077c73640b383be02ca004c1df0011004e0ef8012822b077c7fd403983be00e2089c1df1bf904460ef8f80821b077c3fc410b83be3c1a084c1df0dd5041e0ef8934820b077c70c410383be3ffa080c1df1b21036e0ef80da81ff077c8b840fb83be040207cc1df204103de0ef8eee81eb077c87c40f383be415a078c1df20ed03be0ef86d281c3077c80040df83be0ed2068c1df1db503360ef8f2a8197077c6bf40bb83be35ea058c21700b5029e0ef816c8127084402d40838412016a03ec21500b501c6101805a80db083c02d406783fa016a030c1df0485017e0ef81d48093087c02d404383be02ea014c1df014d008600c802109023fd400d801e80430064010847d02d2361402585b68043175c00dc017003a006c01080290036019c00e80170032016c02f804317560124096893900d9012600e801900b60b7c05280390092036c5a4913d0b9e172c837824a80bf006402d87d104aa24d403640438032016c16f801b00ce007488d801d0032016c02185cd0ba60124264806c8093007402185cd0032029401c8dc480870064038805a8053006c00e801900b60b7c00b80210f3e001c00c805b01e2010c5da40218032016c2c38f8502ca18da00dc01b010600a400c805b05be01842ef401b803615b422880830052007400c805b05be005c01087c503b2038200dc0830052007400c805b05be005c12d9071003600842e780ca8053005c00c8f85003a016c16f8935005201140108d7d00bd00a600c82430032005c7c286e700ce007402d8029009200a400b8019126a002413a831f003a016c12a816e80cf00740498019002e01f418f80ef1f0a016c03382de80fb006404980a501b6034400b8f852246016c05882e101de16e403e822a8163007400b83090b01019e033805e8127007400c8093063e04c4049801d002e0c7c033801900b6020c16f80cd0126007400c805b092a020e00c80171b0a17bc04140938032005c049801d0162006402d8205025902c600e80de80fb01f400180b081df24d46e040678222160412a401380ce004a075c06702fd039e033866c810f2a2486f81e9010d01862e7806080bb0bd402e40df8032037a03dc25f00f5008601080e704da1432073cbff04e62eb2010c02116b5039604e807e81c7166415f893c806330040188bb4807711bc01d81a506aa3d3c89740e1864a006405e805a81bf01b402d4063849e31aa012c0190a8d00360318019002e151c06e801900b60094006405181be0384131805116dd03862178aee81bf1ebc0f281eb04c62bf2069c54501be098c06940c981920384675826b1a150386064827104c633e206fccc1161a078c64f400d81ba003461340dd803a0272069c7af16e903265cf8b8b04ca2e4a035c01900b60b7c05d4063801a006402d80c9014a018c03540a580320292068c0191ffd03260648019017617442e580190fe1032600c800d0176108c87c85d4801b0064284805b05be173c79c80170192096c838800d20ae22ba064c01900b6142416f85cf0ba603242ef40cd8b9e177a064c447105d031e27b805a817f0b0470340bd97ba2ed40f38ad681572ed45fa826918550046008804d0e6900463bf80110156006402d82df0296051c0a685df0b9e02f4113831f04ee02fc62e8ca303d233ea05fc14b028e0c0205ec0ab0022006402d82df028e05342ef85cf029601541da8b8d04c2104c63a40ab8022027600c80ba802300443ba801900b6052c0a3814d18d6) (ReplayFast.packedGroup 6 0x4400084f5000e1614009801d0071004e001830910b6004c0bd8060803b001c008801b000210442e480cf008a034409c83090269004600180110036045c2ed40118006006c27a914c800f000c00880070036453427a8116800f014c001800109ea016c00d8f8b07160e0c00a8007003e04241d680cc800f000c00d8f8b00020074212807b015e001c017806f007100060018000803b0074722801100360c8c02e40118022006a00ec01b0022000c6ff81170037000c00c87c0802f000c692400d827a003200ac0031a35004600185da801b000c607400b8cce000e00180dd027a000e001800d00d6005c072800b003201a405e85cf01e23004615827116b9002e072800d15ae002c5458029002202dc59c40118b82002c545800d15ae004404180c317d500460138c2700162a2c0018bdd001a2b5c0168bb5002230a400a836f0e721b643209161030e3ef4860401580162a2c0068ad70e92031460e401187ba2f246ea8c23034e14c453c400d802e004400c81071b82005400b80110032041c6e08325003a02cc0358017001a22bc0588630802b0064001806b002e01a47918fa68023000c00b813d0022022c03e8f2300d1004609e800b00d6005c3e28dc30226350c036807d06de42345da80ab0cf60fa460b400b80d6005c018800b0022005409e8dc30045005603580110c6222bc00d80270016000c00b803d1956319c68684bf1afa039400a85cb006e061c6d5403d8036009c008806b007a31dc1368ba0807b00c4020807f0022002c00d806d18a6000c621806b115e18c4013803d0b8217442e587c3012a02841b7838118e6047c36a86530e623b1459d4041802201ac457800b003601b4001826d170a2de40ce84bf01ca172c01bc46900d6004431888af0036009c005806d007a17042e887c3012a02841b7838109ce00dc053401b806200a2008c00b0006005c03e80651e46026c005807d002e3c8c032810d009229ec001806b04e2010400d801103ca32d200dc01700163c8c032807d021a00c40358b850036037a020c06b001601f400b8f2300ca0434024827104ca00c45d08cfb0037022406c91730a210046035800b00fa005c7918065021a0124138826501ee110c2208031000600440f2853f16f2328c04480d922e6039c02d400b8062006c001806b002e294c52a8afb162e012c032804114f62c240058b29004e2cb405d804d15d606cc021404d88ba12fc0d5848b00ce44ac0288ff30dba1abc1b3810f09c6016420d84048097006c58b806b002e2ba41368261157a250c58840318036000c00b806b003200c458b804b15d209bc1368261165e2af41d58704809700c400c80650082002a018c019000601ac00b8031021a019479180f7088a042c08387c504b601d2024c003197635040f28ce6806300c40018019001a0c940344031806201ac45780a50bbd00c62e7809c801b000c166800d094d00b600180b50091006e0168019003601ac018813d004500c60168019027a00c400d80c6806300b400c801b00d604f4018402d8036000c04780870096015401681e7027a2ed2025c08f0036000c043806b002e02742e788af1286177a024c027009100b60018c4300d632ec1378caa8037006c04780650082002c00c8017008600b200dc08f00ca0104005800300362f7400c813c80370194047802d0366061c020800b004e005c53d804d0036337c6408ce3091612fc025845d009e0f7a005c01701e6002a00dc52f036601940268c81002e29ec66f848b030e009c671801b048a14f459f827d19b90136032801714f6078c013804d0a5e006c02b853f0a8634e401380b904fa2d1a02bc52f03c6009c69d85411a6e02e413e8b44809b015c0f1802700f20194047802d030e005c53d806b00be34ec05c848b168e019c0e98fd3087234fc026836f009e0f5c1d483da80cf195c32985f70cb605cc1578238809b122c0268239077e197c15986cf00b1013602682c3055e113c02c405f80ae078c032808f005a061c035804b0e02195c32c86530bee1b7432d8239055e05cc027843680af078c013807900ca023c01681b3002e29ec6458c8d0a7e117425f804b1aee013e1b7861c8097005c53d81eb00d6061c0d986e319b634cc644845d0e02195c32986cf0cb601641618238805b000c00b8ccf1956078c01380491a1a29ec684853f005a366402b402d9a1a117429f818703663214245805106de187481c400d80060b3420987ba8017000c0058ce3015a2c22001c00d003201ac00b802d0096253c02f80030131012e0068019005a01ac00b808d015e012c15a806703921f5c00680e5004e01c403580bf1c0a10541d98385009d019e0068019012500b6072801700ce1f1406b84230059019e00680190276019c045cfa700d5017e0068067002e442406a401b81a634f469d853519bd003607780e3019600a402f810301ea022c00682410035003600680db06da0e5c72b837e81c700a407781ed01c9035603580170bbe385445740d3a22e338c298853f19c903260058cd4818f01ac1418fa681772cb429f8b2881531c4408a407580ea0322053cdd90db1013e026804f118d01d603a81e502bd029600b8dc2814713d4031401b8036039204cc0990052009c87880e48133005c884889b00d6012c7c14003809a02bc00180ed1d9602a406a8f82812b)) (q (ReplayFast.packedGroup 3 0x321a002c003000e009400c822701c205841208004800f000c00080350031000600c80ef0006000400f825f00c6006404b807302321a141c8800701020214262800f0ad600fc79240018002004403b800300c60dbc00c801f00e60464342838f07160e440408c6b1a2600542628cff007634842ac810480230064077800300c600640d485db008e0e2c0688cd51686030468d40018006000403184250032027c01084fb014603bc0d4838b00b6000c00c801f000a346c0e0811c8003000c113806309f6028c00c80050032018c0778003181e000c00d8f8b0006006c0038001084a004408380fd0066172408840118036) (ReplayFast.packedGroup 1 0x340018001003200145468103019100160008007000a000c00c800b008e034438b8017003e2d0c690907d037a11740048061015214bc67f80910056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24432 : (runProg 6 (evenMask 217) (s24432,get4 s24432 0) p24432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h87 h92 h93 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4948 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R Z5629 u124 124),Z1128,Z1128⟩,⟨(R u45 Z2310 45),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R u65 Z225 65),(R Z5081 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,(R (R Z6769 u16 16) u92 92),Z1342,Z1342⟩,⟨(R u113 Z2557 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5235,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1584 29),(R Z6973 u30 30),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2780,(R Z7744 u92 92),Z2780,Z2780⟩,Z3868⟩,⟨⟨(R Z985 u87 87),(R Z5483 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1976,Z7234,Z1976,Z1976⟩,(R Z2972 u42 42),(R (R Z4384 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4970 u23 23) u76 76) u87 87) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,(R Z5684 u124 124),Z1145,Z1145⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7390 u16 16),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3432⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1384,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1384,Z1384⟩,⟨Z2650,Z7586,Z2650,Z2650⟩,Z3672⟩,⟨⟨Z724,(R (R (R Z5337 u23 23) u87 87) u124 124),Z724,Z724⟩,⟨Z1654,Z7014,Z1654,Z1654⟩,⟨Z2819,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2819,Z2819⟩,(R (R (R Z4068 u23 23) u76 76) u87 87)⟩,⟨⟨Z1002,(R (R (R Z5516 u23 23) u87 87) u112 112),Z1002,Z1002⟩,⟨Z2012,(R (R Z7289 u64 64) u128 128),Z2012,Z2012⟩,(R Z3076 u44 44),(R Z4451 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4994 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1245,(R Z5828 u112 112),Z1245,Z1245⟩,⟨(R u113 Z2506 113),Z7421,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u8 Z363 8),(R (R Z5161 u78 78) u100 100),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1425,(R Z6918 u16 16),Z1425,Z1425⟩,⟨(R u49 Z2694 49),Z7639,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5392 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1754,Z1754⟩,⟨Z2856,(R (R Z7851 u64 64) u128 128),Z2856,Z2856⟩,(R (R Z4180 u78 78) u124 124)⟩,⟨⟨Z1031,(R (R (R Z5548 u23 23) u87 87) u124 124),Z1031,Z1031⟩,⟨(R u8 Z2058 8),(R Z7314 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z3158,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R Z5048 u76 76) u112 112) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1309,(R (R Z6669 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u49 Z2525 49),(R Z7448 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3551⟩,⟨⟨Z470,Z5195,Z470,Z470⟩,⟨(R u29 Z1492 29),(R Z6937 u30 30),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨Z2755,Z7683,Z2755,Z2755⟩,Z3823⟩,⟨⟨Z924,(R (R Z5427 u23 23) u87 87),Z924,Z924⟩,⟨(R Z1862 u44 44),Z7190,(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R Z2888 u128 128),Z4339⟩,⟨⟨Z1096,(R (R (R Z5580 u23 23) u87 87) u112 112),Z1096,Z1096⟩,⟨(R (R (R Z2100 u72 72) u100 100) u112 112),(R (R Z7333 u16 16) u92 92),(R (R (R Z2100 u72 72) u100 100) u112 112),(R (R (R Z2100 u72 72) u100 100) u112 112)⟩,(R Z3232 u64 64),(R (R (R Z4916 u76 76) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4953 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1132,(R Z5643 u112 112),Z1132,Z1132⟩,⟨(R u109 Z2316 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨(R u65 Z232 65),(R Z5087 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,(R Z6777 u16 16),Z1352,Z1352⟩,⟨(R u49 Z2576 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R u45 Z622 45),(R Z5255 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1604,(R (R Z6981 u64 64) u128 128),Z1604,Z1604⟩,⟨Z2784,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2784,Z2784⟩,Z3879⟩,⟨⟨Z990,(R Z5489 u112 112),Z990,Z990⟩,⟨Z1982,Z7240,Z1982,Z1982⟩,(R u106 Z2991 106),(R (R (R Z4401 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4977 u23 23) u76 76) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1212,(R Z5757 u100 100),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3451⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R Z6882 u64 64) u128 128),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨Z2654,(R Z7595 u92 92),Z2654,Z2654⟩,Z3719⟩,⟨⟨(R Z749 u16 16),Z5342,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2836 u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z4102 u76 76) u112 112)⟩,⟨⟨Z1006,(R (R Z5520 u23 23) u87 87),Z1006,Z1006⟩,⟨Z2032,(R Z7295 u16 16),Z2032,Z2032⟩,(R u45 Z3108 45),Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5018 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z5864 u112 112),Z1254,Z1254⟩,⟨(R u113 Z2510 113),(R Z7425 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨(R u8 Z372 8),(R Z5170 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1429,(R (R Z6922 u16 16) u92 92),Z1429,Z1429⟩,⟨(R u113 Z2714 113),(R Z7647 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5410 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1780 u100 100),(R Z7173 u16 16),(R Z1780 u100 100),(R Z1780 u100 100)⟩,(R Z2866 u64 64),Z4252⟩,⟨⟨Z1038,(R (R (R Z5555 u23 23) u87 87) u100 100),Z1038,Z1038⟩,⟨Z2063,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2063,Z2063⟩,Z3189,(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z165,(R Z5053 u76 76),Z165,Z165⟩,⟨Z1316,(R Z6722 u30 30),Z1316,Z1316⟩,⟨(R u49 Z2529 49),(R Z7457 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨(R Z484 u42 42),(R Z5213 u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1563,(R (R Z6945 u64 64) u128 128),Z1563,Z1563⟩,⟨Z2762,(R (R Z7688 u30 30) u92 92),Z2762,Z2762⟩,Z3842⟩,⟨⟨Z932,Z5431,Z932,Z932⟩,⟨Z1913,Z7198,Z1913,Z1913⟩,(R u49 Z2902 49),(R Z4357 u124 124)⟩,⟨⟨Z1102,(R (R (R Z5584 u23 23) u87 87) u124 124),Z1102,Z1102⟩,⟨(R u106 Z2201 106),(R Z7341 u16 16),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R (R Z3261 u111 111) u128 128),(R (R Z4920 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4959 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1136,(R Z5647 u124 124),Z1136,Z1136⟩,⟨(R u109 Z2327 109),(R Z7373 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3378⟩,⟨⟨(R u8 Z249 8),(R Z5094 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1356 u92 92),(R Z6796 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2605 113),(R Z7568 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨(R u109 Z657 109),(R (R Z5313 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6991 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2795,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2795,Z2795⟩,Z3883⟩,⟨⟨Z994,(R Z5503 u124 124),Z994,Z994⟩,⟨Z1989,(R Z7249 u92 92),Z1989,Z1989⟩,(R u43 Z3007 43),(R (R (R Z4410 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4982 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1217 8),(R (R Z5780 u112 112) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7406,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3456⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5124 u78 78) u124 124),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1416,Z6904,Z1416,Z1416⟩,⟨(R Z2676 u124 124),Z7608,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3756⟩,⟨⟨(R Z774 u111 111),(R Z5347 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1678,(R Z7053 u16 16),Z1678,Z1678⟩,⟨Z2841,(R (R Z7822 u64 64) u128 128),Z2841,Z2841⟩,(R Z4116 u76 76)⟩,⟨⟨Z1016,(R (R (R Z5527 u23 23) u87 87) u112 112),Z1016,Z1016⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7303 u16 16),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R u45 Z3117 45),Z4558⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5026 u76 76) u100 100) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,(R (R Z6025 u64 64) u128 128),Z1278,Z1278⟩,⟨(R u113 Z2515 113),Z7432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z5184 u78 78) u112 112) u124 124),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1433,(R Z6927 u16 16),Z1433,Z1433⟩,⟨(R u113 Z2726 113),(R Z7654 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3799⟩,⟨⟨Z894,Z5417,Z894,Z894⟩,⟨(R u43 Z1804 43),(R (R Z7178 u16 16) u92 92),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2872,Z4299⟩,⟨⟨Z1042,(R (R Z5562 u23 23) u87 87),Z1042,Z1042⟩,⟨(R u8 Z2067 8),(R (R Z7323 u16 16) u30 30),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z3203,Z4732⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1323,(R (R Z6747 u64 64) u128 128),Z1323,Z1323⟩,⟨(R u113 Z2549 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3581⟩,⟨⟨(R u43 Z521 43),(R (R Z5222 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6961 u92 92),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2772,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2772,Z2772⟩,Z3849⟩,⟨⟨(R Z957 u23 23),(R Z5445 u100 100),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1953,Z7216,Z1953,Z1953⟩,(R (R Z2942 u105 105) u123 123),Z4368⟩,⟨⟨Z1111,(R Z5593 u112 112),Z1111,Z1111⟩,⟨(R u43 Z2218 43),(R Z7348 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3318,(R Z4925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4965 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z5663 u100 100),Z1140,Z1140⟩,⟨(R u45 Z2333 45),(R Z7383 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3413⟩,⟨⟨(R u8 Z263 8),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,(R Z6820 u30 30),Z1360,Z1360⟩,⟨Z2645,Z7576,Z2645,Z2645⟩,Z3653⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5331 u23 23) u87 87) u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7003 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2809 u23 23),(R Z7784 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R Z4061 u76 76)⟩,⟨⟨Z998,(R (R Z5511 u23 23) u87 87),Z998,Z998⟩,⟨Z1994,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1994,Z1994⟩,Z3056,(R (R Z4419 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4988 u76 76) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1223 u23 23),(R (R Z5793 u100 100) u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u49 Z2491 49),(R Z7413 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3465⟩,⟨⟨(R u8 Z356 8),(R Z5137 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1421,Z6913,Z1421,Z1421⟩,⟨(R (R Z2680 u100 100) u124 124),(R (R Z7629 u64 64) u128 128),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,Z3761⟩,⟨⟨(R (R (R (R Z825 u72 72) u76 76) u78 78) u112 112),(R Z5358 u112 112),(R (R (R (R Z825 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z825 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2847,(R (R Z7839 u64 64) u128 128),Z2847,Z2847⟩,(R (R Z4156 u78 78) u100 100)⟩,⟨⟨Z1022,(R (R Z5531 u23 23) u87 87),Z1022,Z1022⟩,⟨Z2054,(R Z7308 u16 16),Z2054,Z2054⟩,(R u109 Z3139 109),(R Z4608 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5032 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R (R (R Z6291 u16 16) u64 64) u128 128),Z1304,Z1304⟩,⟨(R u113 Z2521 113),Z7440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525⟩,⟨⟨(R u65 Z440 65),(R Z5189 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1481 29),Z6933,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2748,(R (R Z7666 u64 64) u128 128),Z2748,Z2748⟩,Z3813⟩,⟨⟨Z907,(R (R (R Z5422 u23 23) u87 87) u100 100),Z907,Z907⟩,⟨Z1853,(R Z7184 u16 16),Z1853,Z1853⟩,Z2879,(R Z4334 u100 100)⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z5567 u23 23) u87 87) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z2096 u100 100) u112 112),(R Z7328 u16 16),(R (R Z2096 u100 100) u112 112),(R (R Z2096 u100 100) u112 112)⟩,(R Z3207 u128 128),(R (R Z4908 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5072 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1338,(R Z6765 u16 16),Z1338,Z1338⟩,⟨(R u113 Z2553 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩,⟨⟨Z568,(R (R Z5231 u23 23) u87 87),Z568,Z568⟩,⟨(R u29 Z1575 29),Z6969,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2776,Z7728,Z2776,Z2776⟩,Z3860⟩,⟨⟨Z970,(R (R Z5476 u100 100) u112 112),Z970,Z970⟩,⟨Z1962,(R (R Z7226 u64 64) u128 128),Z1962,Z1962⟩,Z2959,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨Z1124,(R Z5614 u124 124),Z1124,Z1124⟩,⟨(R (R u43 Z2225 43) u44 44),(R (R Z7356 u16 16) u92 92),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3324,(R Z4939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4949 u76 76) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,Z5631,Z1129,Z1129⟩,⟨(R u45 Z2311 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3351⟩,⟨⟨(R u65 Z226 65),(R (R Z5083 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z6770 u16 16) u30 30),Z1343,Z1343⟩,⟨(R u113 Z2558 113),(R Z7526 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5238 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1585 29),Z6974,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2781,(R Z7746 u92 92),Z2781,Z2781⟩,Z3874⟩,⟨⟨Z986,Z5484,Z986,Z986⟩,⟨Z1979,Z7236,Z1979,Z1979⟩,(R u106 Z2978 106),(R (R (R Z4388 u23 23) u87 87) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4974 u23 23) u76 76) u87 87) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z5690 u124 124),Z1146,Z1146⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3433⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1385,Z1385⟩,⟨Z2651,(R (R Z7587 u64 64) u128 128),Z2651,Z2651⟩,Z3675⟩,⟨⟨(R Z746 u16 16),(R (R Z5338 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1659,(R (R Z7015 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2821,(R Z7791 u30 30),Z2821,Z2821⟩,(R Z4072 u76 76)⟩,⟨⟨Z1003,(R (R Z5517 u23 23) u87 87),Z1003,Z1003⟩,⟨Z2018,(R (R Z7292 u64 64) u128 128),Z2018,Z2018⟩,(R (R Z3077 u44 44) u64 64),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4997 u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5830 u112 112),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u113 Z2507 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨(R u8 Z365 8),(R (R Z5167 u78 78) u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1426,(R Z6919 u16 16),Z1426,Z1426⟩,⟨(R u113 Z2708 113),Z7641,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5393,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1755 u42 42),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1755 u42 42),(R Z1755 u42 42)⟩,Z2859,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z1034,(R (R Z5549 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u8 Z2059 8),(R Z7315 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z3179 u64 64),Z4644⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5049 u76 76) u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1310,(R Z6715 u16 16),Z1310,Z1310⟩,⟨(R u49 Z2526 49),(R Z7449 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553⟩,⟨⟨Z471,Z5198,Z471,Z471⟩,⟨Z1556,Z6938,Z1556,Z1556⟩,⟨Z2756,(R (R Z7684 u64 64) u128 128),Z2756,Z2756⟩,Z3825⟩,⟨⟨Z926,(R (R (R Z5428 u23 23) u87 87) u124 124),Z926,Z926⟩,⟨(R Z1863 u44 44),Z7191,(R Z1863 u44 44),(R Z1863 u44 44)⟩,(R Z2890 u128 128),Z4340⟩,⟨⟨Z1098,(R (R (R Z5581 u23 23) u87 87) u124 124),Z1098,Z1098⟩,⟨(R (R (R Z2101 u72 72) u100 100) u112 112),(R (R Z7334 u16 16) u30 30),(R (R (R Z2101 u72 72) u100 100) u112 112),(R (R (R Z2101 u72 72) u100 100) u112 112)⟩,(R Z3234 u64 64),(R (R Z4917 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4954 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R (R Z5644 u112 112) u124 124),Z1133,Z1133⟩,⟨(R u109 Z2317 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3372⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1353,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1353,Z1353⟩,⟨(R u49 Z2579 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5268 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1605,(R Z6982 u92 92),Z1605,Z1605⟩,⟨Z2785,(R Z7764 u92 92),Z2785,Z2785⟩,Z3880⟩,⟨⟨Z991,(R Z5491 u124 124),Z991,Z991⟩,⟨Z1985,Z7244,Z1985,Z1985⟩,(R u106 Z2992 106),(R (R (R Z4403 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4978 u23 23) u76 76) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1213 8),(R Z5760 u100 100),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3452⟩,⟨⟨Z300,(R (R (R Z5113 u23 23) u78 78) u87 87),Z300,Z300⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z6892 u30 30),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨Z2661,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2661,Z2661⟩,Z3733⟩,⟨⟨Z758,(R Z5343 u100 100),Z758,Z758⟩,⟨(R (R Z1674 u92 92) u128 128),Z7032,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2837 u87 87),Z7813,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1007,(R (R Z5522 u23 23) u87 87),Z1007,Z1007⟩,⟨(R (R Z2043 u99 99) u111 111),(R Z7296 u16 16),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,(R u45 Z3111 45),Z4468⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5020 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R (R Z5866 u112 112) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2511 113),Z7426,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5173 u78 78) u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1430,(R (R Z6923 u16 16) u30 30),Z1430,Z1430⟩,⟨(R u113 Z2718 113),(R Z7648 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5413,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z7174 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2867,(R (R Z4260 u23 23) u87 87)⟩,⟨⟨(R Z1039 u92 92),(R (R (R (R Z5556 u23 23) u87 87) u100 100) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2064 8),(R Z7320 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z3191,(R (R Z4700 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5055 u76 76) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1317,(R (R Z6730 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3574⟩,⟨⟨(R u106 Z505 106),Z5214,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6958 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2768,(R Z7693 u92 92),Z2768,Z2768⟩,Z3843⟩,⟨⟨Z933,(R Z5438 u112 112),Z933,Z933⟩,⟨(R u109 Z1918 109),Z7200,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2924 113),(R Z4358 u124 124)⟩,⟨⟨Z1105,(R (R (R Z5585 u23 23) u87 87) u124 124),Z1105,Z1105⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4961 u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5649,Z1137,Z1137⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3395⟩,⟨⟨(R u8 Z258 8),(R Z5098 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1357 u92 92),(R (R Z6817 u64 64) u128 128),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2614 113),(R Z7569 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩,⟨⟨(R u109 Z659 109),(R (R Z5327 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z6993 u92 92),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2801,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2801,Z2801⟩,Z3885⟩,⟨⟨Z995,Z5505,Z995,Z995⟩,⟨Z1990,(R Z7253 u92 92),Z1990,Z1990⟩,(R u43 Z3009 43),(R (R (R Z4412 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4983 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1218 8),Z5785,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7410 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3458⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5128 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1417,Z6905,Z1417,Z1417⟩,⟨(R Z2677 u100 100),(R (R Z7611 u64 64) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3758⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5348,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7054 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2843,(R (R Z7826 u64 64) u128 128),Z2843,Z2843⟩,(R Z4120 u76 76)⟩,⟨⟨Z1018,(R (R Z5528 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2049,(R Z7305 u16 16),Z2049,Z2049⟩,(R u45 (R u29 Z3121 29) 45),(R Z4589 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5027 u76 76) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1284,(R (R Z6097 u64 64) u128 128),Z1284,Z1284⟩,⟨(R u113 Z2516 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨Z406,(R (R Z5185 u78 78) u112 112),Z406,Z406⟩,⟨Z1434,(R Z6928 u16 16),Z1434,Z1434⟩,⟨Z2734,(R Z7656 u30 30),Z2734,Z2734⟩,Z3800⟩,⟨⟨Z895,(R (R Z5418 u23 23) u87 87),Z895,Z895⟩,⟨Z1840,(R (R Z7179 u16 16) u30 30),Z1840,Z1840⟩,Z2873,Z4308⟩,⟨⟨(R Z1065 u23 23),(R (R (R Z5563 u23 23) u87 87) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u8 Z2068 8),(R Z7325 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z3204,(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z5064 u78 78) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1327,(R Z6748 u16 16),Z1327,Z1327⟩,⟨(R u113 Z2550 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5226 u23 23) u87 87) u100 100),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1571 u78 78),(R Z6962 u30 30),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2773,Z7708,Z2773,Z2773⟩,Z3854⟩,⟨⟨(R Z958 u23 23),Z5446,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1955,(R Z7217 u92 92),Z1955,Z1955⟩,Z2946,(R (R Z4369 u23 23) u87 87)⟩,⟨⟨Z1114,(R Z5595 u124 124),Z1114,Z1114⟩,⟨(R u43 Z2222 43),(R Z7349 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3319,(R (R Z4932 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4966 u23 23) u76 76) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z5664,Z1142,Z1142⟩,⟨(R u45 Z2337 45),(R Z7386 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3417⟩,⟨⟨Z267,(R (R (R Z5103 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨Z1362,Z6821,Z1362,Z1362⟩,⟨Z2646,(R (R Z7577 u64 64) u128 128),Z2646,Z2646⟩,Z3654⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5332 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7005 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2810 u23 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z4062 u76 76)⟩,⟨⟨Z999,(R (R (R Z5512 u23 23) u87 87) u100 100),Z999,Z999⟩,⟨Z1995,(R (R Z7271 u64 64) u128 128),Z1995,Z1995⟩,Z3067,(R (R Z4420 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4990 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,(R (R Z5807 u100 100) u112 112),Z1238,Z1238⟩,⟨(R u49 Z2495 49),(R Z7414 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3467⟩,⟨⟨(R u8 Z357 8),(R (R Z5154 u78 78) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1422,Z6915,Z1422,Z1422⟩,⟨(R u49 Z2682 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z5377 u112 112),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7081 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2850,(R (R Z7845 u64 64) u128 128),Z2850,Z2850⟩,(R Z4158 u78 78)⟩,⟨⟨Z1025,(R (R Z5543 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2055,(R Z7309 u16 16),Z2055,Z2055⟩,(R u109 Z3143 109),(R (R Z4612 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5033 u76 76) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u93 93),Z6401,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2522,Z7442,Z2522,Z2522⟩,Z3545⟩,⟨⟨(R u65 Z449 65),(R (R Z5190 u78 78) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 Z1489 29) u30 30),Z6934,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨Z2749,(R (R Z7672 u64 64) u128 128),Z2749,Z2749⟩,Z3816⟩,⟨⟨Z908,(R (R Z5423 u23 23) u87 87),Z908,Z908⟩,⟨Z1856,(R Z7186 u16 16),Z1856,Z1856⟩,Z2882,(R Z4336 u100 100)⟩,⟨⟨(R Z1093 u93 93),(R (R (R Z5577 u23 23) u87 87) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R (R (R Z2097 u72 72) u100 100) u112 112),(R Z7330 u16 16),(R (R (R Z2097 u72 72) u100 100) u112 112),(R (R (R Z2097 u72 72) u100 100) u112 112)⟩,(R Z3208 u128 128),(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1339,(R Z6766 u16 16),Z1339,Z1339⟩,⟨(R u113 Z2554 113),(R Z7502 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3595⟩,⟨⟨Z573,(R (R (R Z5232 u23 23) u87 87) u124 124),Z573,Z573⟩,⟨(R u29 Z1576 29),(R (R Z6970 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2777,(R (R Z7729 u64 64) u128 128),Z2777,Z2777⟩,Z3861⟩,⟨⟨Z971,(R Z5477 u100 100),Z971,Z971⟩,⟨Z1965,Z7227,Z1965,Z1965⟩,Z2968,(R (R Z4375 u23 23) u87 87)⟩,⟨⟨Z1125,(R (R Z5620 u100 100) u112 112),Z1125,Z1125⟩,⟨(R u45 Z2300 45),(R (R Z7357 u16 16) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325,(R Z4942 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4951 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,(R Z5635 u124 124),Z1130,Z1130⟩,⟨(R u45 Z2312 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3352⟩,⟨⟨(R u65 Z227 65),(R (R Z5085 u78 78) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R Z6774 u16 16),Z1350,Z1350⟩,⟨Z2574,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2574,Z2574⟩,Z3616⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5244 u124 124),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1588 29),Z6978,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2782,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2782,Z2782⟩,Z3875⟩,⟨⟨(R Z988 u87 87),(R Z5485 u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1980,(R (R Z7237 u64 64) u128 128),Z1980,Z1980⟩,Z2979,(R (R Z4392 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4975 u23 23) u76 76) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R (R Z5699 u112 112) u124 124),Z1147,Z1147⟩,⟨(R u109 Z2363 109),(R Z7393 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1397,(R (R Z6862 u64 64) u128 128),Z1397,Z1397⟩,⟨Z2652,(R Z7589 u92 92),Z2652,Z2652⟩,Z3680⟩,⟨⟨(R Z747 u16 16),(R (R Z5339 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1665,(R (R Z7021 u64 64) u128 128),Z1665,Z1665⟩,⟨Z2830,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2830,Z2830⟩,(R (R Z4088 u76 76) u100 100)⟩,⟨⟨Z1004,(R (R (R Z5518 u23 23) u87 87) u124 124),Z1004,Z1004⟩,⟨Z2020,(R Z7293 u16 16),Z2020,Z2020⟩,(R (R Z3078 u44 44) u64 64),Z4456⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4999 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5833,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u113 Z2508 113),Z7423,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R u8 Z366 8),(R Z5168 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1427,(R Z6920 u16 16),Z1427,Z1427⟩,⟨(R u113 Z2712 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5408 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1756 u42 42),(R (R Z7166 u64 64) u128 128),(R Z1756 u42 42),(R Z1756 u42 42)⟩,(R Z2861 u64 64),Z4224⟩,⟨⟨(R Z1036 u92 92),(R (R Z5550 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2060,(R Z7316 u16 16),Z2060,Z2060⟩,(R (R Z3181 u30 30) u64 64),Z4648⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5050 u76 76) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1311,Z6716,Z1311,Z1311⟩,⟨(R u49 Z2527 49),(R Z7451 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3564⟩,⟨⟨Z480,(R (R Z5208 u23 23) u87 87),Z480,Z480⟩,⟨Z1558,Z6942,Z1558,Z1558⟩,⟨Z2757,(R (R Z7686 u64 64) u128 128),Z2757,Z2757⟩,Z3829⟩,⟨⟨Z930,(R (R Z5429 u23 23) u87 87),Z930,Z930⟩,⟨(R u45 Z1892 45),(R Z7192 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2891 u128 128),(R Z4350 u112 112)⟩,⟨⟨Z1099,(R (R Z5582 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7338 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z4918 u76 76) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4957 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5645 u112 112),Z1134,Z1134⟩,⟨(R u109 Z2325 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨(R u65 Z239 65),(R Z5089 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1354 u92 92),(R Z6783 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2588 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5303 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1608,Z6988,Z1608,Z1608⟩,⟨Z2786,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2786,Z2786⟩,Z3881⟩,⟨⟨Z992,(R Z5499 u112 112),Z992,Z992⟩,⟨Z1987,Z7246,Z1987,Z1987⟩,(R Z2994 u124 124),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4979 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1215 8),Z5767,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7399,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3454⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1412 u75 75) u123 123),(R Z6901 u16 16),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨Z2667,(R Z7601 u30 30),Z2667,Z2667⟩,Z3735⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5344,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2838 u87 87),(R (R Z7814 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1008,(R (R (R Z5523 u23 23) u87 87) u100 100),Z1008,Z1008⟩,⟨(R (R Z2044 u99 99) u111 111),(R (R Z7297 u16 16) u92 92),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R u45 Z3113 45),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5024 u76 76) u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1266 29),(R (R Z5867 u112 112) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u113 Z2512 113),Z7429,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5174 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1431,(R Z6925 u16 16),Z1431,Z1431⟩,⟨(R u113 Z2720 113),(R Z7650 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),(R Z7175 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2869,Z4284⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z5557 u23 23) u87 87) u100 100),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u8 Z2065 8),(R Z7321 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z3193,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5057 u78 78),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1321,(R Z6732 u16 16),Z1321,Z1321⟩,⟨(R u49 Z2531 49),Z7464,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5218,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6959,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2769,(R Z7695 u92 92),Z2769,Z2769⟩,Z3847⟩,⟨⟨Z934,(R Z5440 u124 124),Z934,Z934⟩,⟨(R u109 Z1925 109),(R (R Z7201 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2928 113),(R Z4359 u124 124)⟩,⟨⟨Z1107,(R (R Z5586 u23 23) u87 87),Z1107,Z1107⟩,⟨(R u43 Z2216 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3263 u111 111) u123 123),(R (R (R Z4923 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4962 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R Z5651 u124 124),Z1138,Z1138⟩,⟨(R u45 Z2331 45),(R Z7379 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3399⟩,⟨⟨(R u8 Z261 8),(R (R Z5099 u78 78) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1358,Z6818,Z1358,Z1358⟩,⟨(R (R Z2626 u99 99) u123 123),Z7570,(R (R Z2626 u99 99) u123 123),(R (R Z2626 u99 99) u123 123)⟩,Z3639⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5328 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1625,(R Z6997 u92 92),Z1625,Z1625⟩,⟨Z2804,(R Z7782 u30 30),Z2804,Z2804⟩,Z3942⟩,⟨⟨Z996,(R Z5507 u124 124),Z996,Z996⟩,⟨Z1992,(R Z7255 u92 92),Z1992,Z1992⟩,(R u43 Z3015 43),(R (R Z4416 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4986 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1220 8),(R Z5787 u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7411,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3460⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5133 u78 78) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1419,Z6906,Z1419,Z1419⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7626 u64 64) u128 128),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3759⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R Z5349 u124 124),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7055 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2844,(R (R Z7829 u64 64) u128 128),Z2844,Z2844⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z1019,(R (R (R Z5529 u23 23) u87 87) u124 124),Z1019,Z1019⟩,⟨Z2050,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2050,Z2050⟩,(R u109 Z3134 109),(R Z4592 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5028 u76 76) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1301 u93 93),(R (R Z6099 u64 64) u128 128),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u113 Z2517 113),(R Z7434 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨(R u1 Z414 1),(R (R Z5187 u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1437,(R Z6930 u16 16),Z1437,Z1437⟩,⟨Z2736,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2736,Z2736⟩,Z3810⟩,⟨⟨Z905,(R (R Z5419 u23 23) u87 87),Z905,Z905⟩,⟨Z1849,(R Z7182 u16 16),Z1849,Z1849⟩,Z2876,(R (R Z4313 u23 23) u87 87)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z5564 u23 23) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u8 Z2069 8),(R Z7326 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z3205 u128 128),(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5069 u78 78),Z194,Z194⟩,⟨(R Z1328 u30 30),Z6752,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u113 Z2551 113),Z7484,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨(R u43 Z531 43),(R (R Z5227 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,Z6963,Z1572,Z1572⟩,⟨Z2774,(R (R Z7711 u64 64) u128 128),Z2774,Z2774⟩,Z3858⟩,⟨⟨(R Z959 u23 23),(R Z5449 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1956,Z7223,Z1956,Z1956⟩,Z2947,(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z1122,Z5596,Z1122,Z1122⟩,⟨(R u43 Z2223 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321,(R (R Z4934 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4967 u23 23) u76 76) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R Z5667 u112 112),Z1143,Z1143⟩,⟨(R u45 Z2338 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3418⟩,⟨⟨Z272,(R (R (R Z5105 u23 23) u78 78) u87 87),Z272,Z272⟩,⟨Z1365,Z6822,Z1365,Z1365⟩,⟨Z2648,(R Z7578 u92 92),Z2648,Z2648⟩,Z3665⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5335 u23 23) u87 87) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2815,(R Z7787 u30 30),Z2815,Z2815⟩,(R Z4064 u76 76)⟩,⟨⟨Z1000,(R (R Z5513 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1996,(R (R Z7277 u64 64) u128 128),Z1996,Z1996⟩,(R (R Z3073 u44 44) u64 64),(R Z4436 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4992 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1240,(R (R Z5809 u100 100) u112 112),Z1240,Z1240⟩,⟨(R u49 Z2496 49),Z7415,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3488⟩,⟨⟨(R u8 Z359 8),(R Z5156 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1423,(R (R Z6916 u64 64) u128 128),Z1423,Z1423⟩,⟨(R u49 Z2687 49),(R Z7633 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3763⟩,⟨⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u112 112),(R Z5379 u124 124),(R (R (R (R Z829 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z829 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1731,(R Z7109 u30 30),Z1731,Z1731⟩,⟨Z2852,(R (R Z7847 u64 64) u128 128),Z2852,Z2852⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1027,(R (R (R Z5546 u23 23) u87 87) u112 112),Z1027,Z1027⟩,⟨(R u8 Z2056 8),(R (R Z7310 u16 16) u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u109 Z3145 109),(R Z4616 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5035 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u49 Z2523 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨Z459,(R (R Z5191 u78 78) u124 124),Z459,Z459⟩,⟨(R (R u29 Z1490 29) u30 30),Z6935,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2750,(R (R Z7677 u64 64) u128 128),Z2750,Z2750⟩,Z3817⟩,⟨⟨Z920,(R (R Z5424 u23 23) u87 87),Z920,Z920⟩,⟨(R Z1858 u44 44),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z2885,Z4337⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R (R Z5578 u23 23) u87 87) u112 112) u124 124),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z2098 u72 72) u100 100),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2098 u72 72) u100 100),(R (R Z2098 u72 72) u100 100)⟩,Z3209,(R (R Z4911 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5075 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1340,(R Z6767 u16 16),Z1340,Z1340⟩,⟨(R u113 Z2555 113),Z7504,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3596⟩,⟨⟨Z579,(R (R Z5233 u23 23) u87 87),Z579,Z579⟩,⟨Z1578,Z6971,Z1578,Z1578⟩,⟨Z2778,(R (R Z7732 u64 64) u128 128),Z2778,Z2778⟩,Z3863⟩,⟨⟨(R Z983 u87 87),(R (R Z5478 u100 100) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,(R Z7228 u92 92),Z1967,Z1967⟩,(R Z2970 u42 42),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z1126,(R Z5621 u100 100),Z1126,Z1126⟩,⟨(R u45 Z2301 45),(R (R Z7358 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326,(R (R Z4943 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4952 u23 23) u76 76) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,Z5637,Z1131,Z1131⟩,⟨(R u109 Z2315 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨(R u65 Z231 65),(R Z5086 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1351,(R Z6775 u16 16),Z1351,Z1351⟩,⟨Z2575,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2575,Z2575⟩,Z3618⟩,⟨⟨Z618,(R Z5253 u112 112),Z618,Z618⟩,⟨Z1591,Z6980,Z1591,Z1591⟩,⟨Z2783,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2783,Z2783⟩,Z3878⟩,⟨⟨Z989,Z5487,Z989,Z989⟩,⟨Z1981,(R Z7238 u92 92),Z1981,Z1981⟩,(R u106 Z2989 106),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4976 u23 23) u76 76) u87 87) u124 124),Z35,Z35⟩,⟨Z1201,(R (R Z5756 u100 100) u112 112),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3437⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z6873 u64 64) u128 128),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2653,(R Z7593 u92 92),Z2653,Z2653⟩,Z3716⟩,⟨⟨(R Z748 u16 16),Z5340,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1672 u92 92),(R (R Z7026 u64 64) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R Z2835 u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4092 u76 76)⟩,⟨⟨Z1005,(R (R Z5519 u23 23) u87 87),Z1005,Z1005⟩,⟨Z2021,(R Z7294 u16 16),Z2021,Z2021⟩,Z3105,(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5001 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5863 u112 112) u124 124),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u113 Z2509 113),(R Z7424 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨(R u8 Z369 8),(R (R Z5169 u78 78) u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1428,(R Z6921 u16 16),Z1428,Z1428⟩,⟨(R u113 Z2713 113),(R Z7644 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5409 u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 Z1774 106),(R (R Z7169 u64 64) u128 128),(R u106 Z1774 106),(R u106 Z1774 106)⟩,(R Z2865 u64 64),Z4248⟩,⟨⟨(R Z1037 u92 92),(R (R (R (R Z5554 u23 23) u87 87) u100 100) u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u8 Z2062 8),(R Z7318 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z3182 u30 30) u64 64),(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5051 u76 76) u124 124),Z161,Z161⟩,⟨Z1315,(R Z6721 u92 92),Z1315,Z1315⟩,⟨(R u49 Z2528 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨(R Z483 u42 42),Z5210,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1560,Z6944,Z1560,Z1560⟩,⟨Z2759,(R (R Z7687 u64 64) u128 128),Z2759,Z2759⟩,Z3830⟩,⟨⟨Z931,(R (R Z5430 u23 23) u87 87),Z931,Z931⟩,⟨(R u45 Z1899 45),Z7194,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2892 u128 128),(R Z4352 u112 112)⟩,⟨⟨Z1101,(R (R Z5583 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u108 (R u106 Z2195 106) 108),(R Z7339 u16 16),(R u108 (R u106 Z2195 106) 108),(R u108 (R u106 Z2195 106) 108)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z4919 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4958 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R Z5646 u112 112),Z1135,Z1135⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩,⟨⟨Z247,(R Z5090 u78 78),Z247,Z247⟩,⟨(R Z1355 u92 92),(R (R Z6792 u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2602 113),Z7567,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5304 u112 112) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1617,Z6990,Z1617,Z1617⟩,⟨Z2787,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2787,Z2787⟩,Z3882⟩,⟨⟨Z993,(R (R Z5500 u112 112) u124 124),Z993,Z993⟩,⟨Z1988,(R (R Z7247 u64 64) u128 128),Z1988,Z1988⟩,(R u43 Z3005 43),(R (R Z4408 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4981 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1216,(R Z5779 u112 112),Z1216,Z1216⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7401 u92 92),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3455⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5115 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1414,Z6902,Z1414,Z1414⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3739⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5345,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2840,(R (R Z7817 u64 64) u128 128),Z2840,Z2840⟩,(R (R Z4112 u76 76) u124 124)⟩,⟨⟨Z1009,(R (R Z5524 u23 23) u87 87),Z1009,Z1009⟩,⟨(R Z2046 u111 111),(R (R Z7298 u16 16) u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u45 (R u29 Z3115 29) 45),Z4508⟩⟩,⟨⟨⟨Z88,(R (R Z5025 u76 76) u100 100),Z88,Z88⟩,⟨(R u29 Z1267 29),(R Z5872 u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u113 Z2513 113),Z7430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5183 u78 78) u112 112),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1432,(R Z6926 u16 16),Z1432,Z1432⟩,⟨(R u113 Z2725 113),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3795⟩,⟨⟨Z883,(R Z5416 u124 124),Z883,Z883⟩,⟨(R u43 Z1793 43),(R Z7176 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2870,(R Z4295 u112 112)⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z5561 u23 23) u87 87) u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2066,(R (R Z7322 u16 16) u92 92),Z2066,Z2066⟩,Z3202,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5058 u78 78),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1322,(R Z6739 u30 30),Z1322,Z1322⟩,⟨(R u49 Z2532 49),Z7466,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩,⟨⟨(R u43 Z519 43),(R Z5219 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6960,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2771,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2771,Z2771⟩,Z3848⟩,⟨⟨Z936,Z5442,Z936,Z936⟩,⟨Z1943,Z7215,Z1943,Z1943⟩,(R u113 Z2937 113),(R Z4360 u124 124)⟩,⟨⟨Z1108,(R Z5589 u100 100),Z1108,Z1108⟩,⟨(R u43 Z2217 43),(R Z7347 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3317,(R Z4924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4963 u76 76) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z5652,Z1139,Z1139⟩,⟨(R u45 Z2332 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3412⟩,⟨⟨(R u8 Z262 8),(R Z5101 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1359 u92 92),(R Z6819 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2628,Z7574,Z2628,Z2628⟩,Z3641⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5330 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1630,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1630,Z1630⟩,⟨Z2808,(R Z7783 u30 30),Z2808,Z2808⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z997,(R (R Z5509 u23 23) u87 87),Z997,Z997⟩,⟨Z1993,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1993,Z1993⟩,(R u43 Z3018 43),(R (R Z4417 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4987 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),(R Z5792 u100 100),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u49 Z2490 49),Z7412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u8 Z354 8),(R (R Z5135 u78 78) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1420,(R Z6907 u92 92),Z1420,Z1420⟩,⟨(R (R Z2679 u100 100) u124 124),Z7628,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z3760⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z5351,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7056 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2846,(R (R Z7836 u64 64) u128 128),Z2846,Z2846⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z1021,(R (R Z5530 u23 23) u87 87),Z1021,Z1021⟩,⟨Z2051,(R Z7307 u16 16),Z2051,Z2051⟩,(R u109 Z3137 109),(R (R Z4604 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5031 u76 76) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1302 u93 93),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u113 Z2518 113),Z7436,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R u65 Z437 65),(R Z5188 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2745,Z7663,Z2745,Z2745⟩,Z3811⟩,⟨⟨Z906,(R (R Z5421 u23 23) u87 87),Z906,Z906⟩,⟨Z1850,(R Z7183 u16 16),Z1850,Z1850⟩,Z2878,(R (R Z4316 u23 23) u87 87)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5565 u23 23) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2078,(R Z7327 u16 16),Z2078,Z2078⟩,(R Z3206 u128 128),(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5070 u78 78) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u30 30),(R Z6764 u16 16),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u113 Z2552 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨(R u43 Z532 43),(R (R (R Z5230 u23 23) u87 87) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u29 Z1573 29),Z6967,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2775,(R (R Z7726 u64 64) u128 128),Z2775,Z2775⟩,Z3859⟩,⟨⟨Z960,(R Z5473 u100 100),Z960,Z960⟩,⟨Z1959,Z7225,Z1959,Z1959⟩,Z2957,(R (R Z4372 u23 23) u87 87)⟩,⟨⟨Z1123,Z5597,Z1123,Z1123⟩,⟨(R u43 Z2224 43),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3322,(R (R (R Z4938 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4969 u23 23) u76 76) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R (R Z5675 u100 100) u112 112),Z1144,Z1144⟩,⟨(R u45 Z2339 45),(R Z7388 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3420⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R (R Z5106 u23 23) u78 78) u87 87) u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1383,(R (R Z6828 u64 64) u128 128),Z1383,Z1383⟩,⟨Z2649,Z7584,Z2649,Z2649⟩,Z3670⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5336 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1653,Z7012,Z1653,Z1653⟩,⟨Z2818,(R Z7788 u30 30),Z2818,Z2818⟩,(R (R (R Z4066 u23 23) u76 76) u87 87)⟩,⟨⟨Z1001,(R (R Z5514 u23 23) u87 87),Z1001,Z1001⟩,⟨Z2006,Z7288,Z2006,Z2006⟩,(R (R Z3075 u44 44) u64 64),Z4440⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4993 u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1242,(R (R Z5811 u100 100) u124 124),Z1242,Z1242⟩,⟨(R u49 Z2505 49),Z7419,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u8 Z360 8),(R (R Z5157 u78 78) u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1424,(R Z6917 u16 16),Z1424,Z1424⟩,⟨(R u49 Z2688 49),Z7635,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5382 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1752 u42 42),(R (R Z7117 u64 64) u128 128),(R Z1752 u42 42),(R Z1752 u42 42)⟩,⟨Z2853,(R (R Z7850 u64 64) u128 128),Z2853,Z2853⟩,(R Z4176 u78 78)⟩,⟨⟨Z1028,(R (R Z5547 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2057,(R (R Z7311 u16 16) u30 30),Z2057,Z2057⟩,(R Z3153 u93 93),Z4636⟩⟩,⟨⟨⟨Z141,(R (R Z5047 u76 76) u112 112),Z141,Z141⟩,⟨Z1307,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1307,Z1307⟩,⟨(R u49 Z2524 49),(R Z7445 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨Z460,(R (R Z5194 u23 23) u87 87),Z460,Z460⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z6936 u92 92),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨Z2754,(R (R Z7681 u64 64) u128 128),Z2754,Z2754⟩,Z3818⟩,⟨⟨Z922,(R (R (R Z5426 u23 23) u87 87) u112 112),Z922,Z922⟩,⟨(R Z1859 u44 44),Z7189,(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R Z2887 u128 128),Z4338⟩,⟨⟨Z1095,(R (R (R Z5579 u23 23) u87 87) u112 112),Z1095,Z1095⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7332 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R Z3210 u128 128),(R (R Z4913 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5080 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z6768 u16 16),Z1341,Z1341⟩,⟨(R u113 Z2556 113),Z7507,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5234 u23 23) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1579,(R Z6972 u92 92),Z1579,Z1579⟩,⟨Z2779,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2779,Z2779⟩,Z3866⟩,⟨⟨(R Z984 u87 87),(R Z5480 u100 100),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1970,Z7230,Z1970,Z1970⟩,(R Z2971 u42 42),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z1127,(R Z5624 u100 100),Z1127,Z1127⟩,⟨(R u45 Z2309 45),(R (R Z7360 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3327,(R (R Z4947 u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24432 ok24432)
