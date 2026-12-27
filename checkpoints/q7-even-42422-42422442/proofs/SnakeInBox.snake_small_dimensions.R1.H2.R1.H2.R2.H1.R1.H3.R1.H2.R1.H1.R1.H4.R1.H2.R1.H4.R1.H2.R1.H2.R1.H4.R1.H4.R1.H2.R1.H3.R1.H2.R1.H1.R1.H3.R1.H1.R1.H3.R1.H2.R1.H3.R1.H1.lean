import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32053 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 8781442902787499622436) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 109955994976284) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 127554087387240) (lf 1941613) (lf 1941613))) (node (node (lf 900812294652502148) (lf 100066497314860) (lf 1062942977796014122) (lf 900812294652502148)) (node (lf 4362477609) (lf 954849988058644510) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 882809989965054014) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 107215269396544) (lf 9003056040948131495986) (lf 10671562903)) (node (lf 1107986125593821334) (lf 819747497601056808) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 1004406082002976804) (lf 6510288921) (lf 6510288921)) (node (lf 991297) (lf 738671706507608084) (lf 991297) (lf 991297))) (node (node (lf 105563922088088) (lf 83569326522392) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356211743) (lf 116554675683372) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852630117) (lf 87970057486344) (lf 7852630117) (lf 7852630117)) (node (lf 3408193) (lf 1044926383753330726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 107213658325020) (lf 7010609514903689986084) (lf 1089541)) (node (lf 33538124898341) (lf 136347495284764) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 954865382027067450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080995317913796814) (lf 1098968478428069924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155210) (lf 136350381572140) (lf 8707664940288851722288) (lf 1155210)) (node (lf 63225610002451) (lf 8855256897381701435422) (lf 63225610002451) (lf 63225610002451)) (node (lf 942163) (lf 116010289037360) (lf 942163) (lf 942163)) (node (lf 974963) (lf 1099009160358297710) (lf 974963) (lf 974963))) (node (node (lf 88520954929301) (lf 113262784675918) (lf 1062977062656868408) (lf 88520954929301)) (node (lf 35737953443865) (lf 954855485617045544) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696388744587329562) (lf 116009885696042) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3440913) (lf 792714902036152340) (lf 3440913) (lf 3440913))) (node (node (lf 125355399856260) (lf 7084387477402337886232) (lf 125355399856260) (lf 125355399856260)) (node (lf 106115691405471) (lf 954865381221548078) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927719) (lf 6567806576947399835656) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 1071953479075741744) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 10939531292) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 61026184060967) (lf 954868679756480540) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504266) (lf 1116998268757835840) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194665) (lf 1071950179198681130) (lf 7584194665) (lf 7584194665))) (node (node (lf 3288457225) (lf 136352529055790) (lf 8560145030894435418160) (lf 3288457225)) (node (lf 7852154917) (lf 900806793335734302) (lf 7852154917) (lf 7852154917)) (node (lf 729171) (lf 122605076414478) (lf 729171) (lf 729171)) (node (lf 136905641238745) (lf 6936768483318561112078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946378251) (lf 756688302966538264) (lf 8707908152260916215888) (lf 1946378251)) (node (lf 105016045559979) (lf 136347495284780) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321741) (lf 1062972119417978928) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 1044916484390191124) (lf 3359007) (lf 3359007))) (node (node (lf 22542605918217) (lf 954846690329395224) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 113256140750894) (lf 106115557105825) (lf 106115557105825)) (node (lf 108807751488355205353373736) (lf 8781496930589865377800) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539287) (lf 936852087324147772) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899020805) (lf 954852741804097566) (lf 8560226090190170095654) (lf 4899020805)) (node (lf 91277957943850287122137102) (lf 1117009263874179100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 8855365006862502707272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 1098976175009464370) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 1044932977064607794) (lf 46731190542357)) (node (lf 31339772796967) (lf 837761893560320040) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 90170691575844) (lf 2023635) (lf 2023635)) (node (lf 16443613405) (lf 7674728318260832927758) (lf 16443613405) (lf 16443613405))) (node (node (lf 1288046537603203086) (lf 9150296712871999160344) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362575931) (lf 900825483422728236) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 666609719791747080) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 765702107344224292) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128457) (lf 1116979577059786780) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855486620552901755048) (lf 846758103201841172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260777) (lf 8560036937906308562980) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335429) (lf 878294296514854936) (lf 7010564478907416199204) (lf 1335429)) (node (lf 32438747488267) (lf 6442811420) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527527676485877828) (lf 864793388137316410) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177957) (lf 747687707492532260) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 105564055535660) (lf 8560136020396645777450) (lf 10403029131)) (node (lf 132504104607913) (lf 819741997224280094) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965261) (lf 1004399483054063624) (lf 7583965261) (lf 7583965261)) (node (lf 13724918087124272316500) (lf 1071961174314958910) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 882808885621522488) (lf 12282159251)) (node (lf 3825655833) (lf 837761896110571560) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 1062972118612672548) (lf 14564368585) (lf 14564368585)) (node (lf 8121098337) (lf 8781388850795878055956) (lf 8121098337) (lf 8121098337))) (node (node (lf 352291) (lf 837753097467314200) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 136347495694380) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 1098966279136378888) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 792727003643379754) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 13086605340) (lf 8707709969688055742500) (lf 10000343173)) (node (lf 59926672416805) (lf 100060658843676) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1116994970223116346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877774) (lf 936839991354064934) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3154370575) (lf 107214597963822) (lf 855780690384846896) (lf 3154370575)) (node (lf 1089973376620322978) (lf 7822257243650597011486) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728659) (lf 116011094343740) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 747685508603494414) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307817394325) (lf 116561319559252) (lf 1099009158747635768) (lf 119307817394325)) (node (lf 1531963) (lf 954855486422417448) (lf 1531963) (lf 1531963)) (node (lf 2056413) (lf 1098994318964588586) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 8707655917696434176020) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120682653817520134) (lf 9150422813661565763608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565935583390) (lf 105558217064494) (lf 105565935583390) (lf 105565935583390)) (node (lf 15638257863) (lf 6936768480020026228744) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 855781796473192498) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 136352529055772) (lf 7674638259462424887334) (lf 9597689991)) (node (lf 34637770743847) (lf 954873077803057180) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 9150512907644345892928) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194609) (lf 846773496364630064) (lf 7584194609) (lf 7584194609))) (node (node (lf 149536802717704) (lf 878307492667850806) (lf 8707800048277673082928) (lf 149536802717704)) (node (lf 7852236857) (lf 1080950779504328734) (lf 7852236857) (lf 7852236857)) (node (lf 680007) (lf 1071979316391034894) (lf 680007) (lf 680007)) (node (lf 1121531563521933528) (lf 9002812826777043746830) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 837753097467166744) (lf 9003074085033454960744) (lf 10671579275)) (node (lf 103916399583387) (lf 100060658843692) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 1099000916437008432) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 7010609506107596963860) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128487) (lf 1116976278525444120) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624206496) (lf 1080980466318344238) (lf 106115624206496) (lf 106115624206496)) (node (lf 136904835915977) (lf 78074721271822) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490139) (lf 1062953976402378814) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926082057) (lf 1080971123556745246) (lf 6936768498711723900970) (lf 40134926082057)) (node (lf 62125695688749) (lf 756691601769955358) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 954876376337989708) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 114358605185080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108257235077) (lf 954870335869190202) (lf 7010609522600271380530) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 954855485616783400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826967) (lf 122608298491966) (lf 1826967) (lf 1826967)) (node (lf 137455329968348) (lf 765699907515662356) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88521357615247) (lf 756688305382555672) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 1080969471201902636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 76974941208584) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 846766900637040676) (lf 3408183) (lf 3408183))) (node (node (lf 128104447402149) (lf 837761893560287260) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 7822320307239519846454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 1071938084570775572) (lf 7449960491) (lf 7449960491)) (node (lf 3285391) (lf 6936741473815424745508) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 878304192119652376) (lf 846766893926121508) (lf 1335431)) (node (lf 102266058326154) (lf 102258474074140) (lf 102266058326154) (lf 102266058326154)) (node (lf 128106595147973) (lf 7822320309438543102010) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 90169349177380) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 10939367468) (lf 9002866885365735079978) (lf 11476787339)) (node (lf 131954281685160) (lf 86867861422110) (lf 131954281685160) (lf 131954281685160)) (node (lf 7584096337) (lf 122605479755796) (lf 7584096337) (lf 7584096337)) (node (lf 16712114405) (lf 1044949472155336784) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1071960072789655608) (lf 1253401)) (node (lf 31339772715033) (lf 864783492532666408) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 1099000915631702052) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 7010510426915794632724) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 1116976278525034520) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 100060658843694) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906676933) (lf 6936714436824497684488) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 1044928582776586282) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 107214866432028) (lf 8781505953182282924068) (lf 11074117765)) (node (lf 11068532865974057410602) (lf 1116992771199516700) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15772278987) (lf 7822320312737077985344) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946257) (lf 801734201555959850) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 107215269134382) (lf 1071953475719856176) (lf 113810124955787)) (node (lf 4094107699) (lf 7379562407478526738462) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632900) (lf 129756533194860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 936836692953399310) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969714099905612644488) (lf 131952334995552) (lf 8781532987974186729532) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 1116985074618466344) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 116010288349232) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 6936777493816350752788) (lf 3490073) (lf 3490073))) (node (node (lf 819747502366670982) (lf 8855301930079440338968) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356260921) (lf 1080969471201902638) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577781927) (lf 801715504221143048) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 1062947379332612146) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 878301993499017246) (lf 6936777503711955402790) (lf 10134610055)) (node (lf 61027123585067) (lf 116553870311452) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758551566) (lf 1080969471202164800) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 1044931879969292336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 149538950479880) (lf 100066497658934) (lf 8781695110963702595632) (lf 149538950479880)) (node (lf 4093943829) (lf 9150512888952648220702) (lf 4093943829) (lf 4093943829)) (node (lf 974871) (lf 1004392886789505044) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 7010609502809062080526) (lf 2056435) (lf 2056435))) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 1116992771199516716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323098192) (lf 127558314950712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 8781587009179482718228) (lf 3326247) (lf 3326247))) (node (node (lf 31339370061861) (lf 86864505847836) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 1117024657037197358) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1062927586781134862) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440993) (lf 1071971071261786192) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001325701) (lf 878301994170105896) (lf 9002803834970951778346) (lf 92919001325701)) (node (lf 62126769446959) (lf 7084306415907579953182) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465229) (lf 1080980466318344268) (lf 5436465229) (lf 5436465229)) (node (lf 1085497268139327664) (lf 134149814779960) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954846693886673028) (lf 1116999922454822970) (lf 7231979458684443410482) (lf 954846693886673028)) (node (lf 105015642841255) (lf 819747494782418984) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 1004396186398179364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1126034063100707004) (lf 846764700808478740) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 105014031999119) (lf 83565971079192) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 109957605818412) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 1098955284020101128) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 1044925284241702948) (lf 3277113) (lf 3277113))) (node (node (lf 97318121808009) (lf 954855485616750620) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 100062001201206) (lf 5302198343) (lf 5302198343)) (node (lf 15906726091) (lf 93469226926122) (lf 15906726091) (lf 15906726091)) (node (lf 3449251) (lf 9002776810074652622884) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 954870333587488792) (lf 1044925280483213348) (lf 1597579)) (node (lf 1053944578863022218) (lf 113254932529180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 954865381221695546) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449731119) (lf 936838891842437156) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 116561319460908) (lf 6936777509209513541680) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 7084369466302363254814) (lf 3691405331) (lf 3691405331)) (node (lf 16107839694) (lf 116009483730980) (lf 16107839694) (lf 16107839694)) (node (lf 1117027414004498644) (lf 1062977064804384872) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330573028832560988180) (lf 116561319460940) (lf 1062953972912341048) (lf 10330573028832560988180)) (node (lf 8120705081) (lf 9150449844055423057960) (lf 8120705081) (lf 8120705081)) (node (lf 761883) (lf 1004407181648838694) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 7010528441314304147476) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 7822239225953552613400) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228309039) (lf 1116992771199516718) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 6936723444023752441864) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 96767761121328) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 13086851100) (lf 9003056033251550101540) (lf 13221798021)) (node (lf 26941189349391) (lf 1080966172666970140) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 927847081589702720) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856913457) (lf 882798994848776234) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113259295359110) (lf 116561319460910) (lf 7674692308155511570480) (lf 113259295359110)) (node (lf 4094058533) (lf 8855301933377975222302) (lf 4094058533) (lf 4094058533)) (node (lf 9003002018649834406084) (lf 122606285078542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131065) (lf 6936723447322287325198) (lf 8121131065) (lf 8121131065))) (node (node (lf 972865490711117960) (lf 136347495694403) (lf 8707908141265799938108) (lf 972865490711117960)) (node (lf 94905178124558541550600218) (lf 105557411610668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 950363986791481392) (lf 2056347) (lf 2056347)) (node (lf 3440925) (lf 9002812830075578630164) (lf 3440925) (lf 3440925))) (node (node (lf 1035927981061849222) (lf 954846689524023320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 116553870311470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108807751488355205487820840) (lf 1098953083654176776) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490133) (lf 114359947362360) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 7674692302657953431590) (lf 13356032135)) (node (lf 61026049777679) (lf 954876376337989660) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 954873077803089992) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107185) (lf 97865930571826) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 1080963973643788342) (lf 846774590507515954) (lf 12013723795)) (node (lf 11363716799950966112276) (lf 1080950779504492574) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777863) (lf 122605479067668) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 8781496933888400261134) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279072875734867994) (lf 711652306961285144) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 9224227824150619963546) (lf 954865381221548076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1099000917376532542) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 8781713109969049321492) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999397) (lf 927828389891653660) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 837769592691966006) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789159081) (lf 765693309909024788) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162467) (lf 6494001601647080685604) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900803497552822404) (lf 900827139132686376) (lf 8707664936990316838954) (lf 900803497552822404)) (node (lf 62125695672361) (lf 837756396002181150) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 1080977167783559246) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 1044938477039059004) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080579607) (lf 927848738507571264) (lf 8781505960878864318514) (lf 2080579607)) (node (lf 135801968418983) (lf 92365419561000) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 1004400584444756004) (lf 8120901717) (lf 8120901717)) (node (lf 909375) (lf 1098966279941685268) (lf 909375) (lf 909375))) (node (node (lf 8191210140627843072142) (lf 900803493190008856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244535) (lf 6443073580) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315726437) (lf 738678308946083848) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 792724804620124198) (lf 3473723) (lf 3473723))) (node (node (lf 792726454291169416) (lf 3087368220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843527) (lf 927841585239539766) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 103364831576124) (lf 16040943787) (lf 16040943787)) (node (lf 3359103) (lf 7010555471708161441828) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 9002803831672416895012) (lf 1106053)) (node (lf 1400875) (lf 5100634140) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1080963973644025910) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 129753110642796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 107214597963820) (lf 1098971775351849002) (lf 2885804043)) (node (lf 7583703081) (lf 86867861405726) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 1117024657037197408) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 936853185493598270) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893319) (lf 1080969474624847936) (lf 8781713126461723738162) (lf 10268893319)) (node (lf 1107989974220062870) (lf 8855256902879259574312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 950363985986175012) (lf 8120901705) (lf 8120901705)) (node (lf 925793) (lf 6936714443421567451156) (lf 925793) (lf 925793))) (node (node (lf 12886220958) (lf 1080947480969183256) (lf 12886220958) (lf 12886220958)) (node (lf 4362592311) (lf 1080980466318344236) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 846764700003172360) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 1062940782262845478) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 10939105308) (lf 7231970443788607258660) (lf 1409359877)) (node (lf 59926403964965) (lf 837769590141796380) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 8855392020763685584954) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957436268774) (lf 792724803277946918) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9463480452) (lf 136347495456812) (lf 8781451916583824146480) (lf 9463480452)) (node (lf 102816619585683) (lf 9150404802561591132190) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 122607358804016) (lf 1745107) (lf 1745107)) (node (lf 7986896951) (lf 6936642382528994508814) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 1080977173353726030) (lf 1071984262045827128) (lf 84122774184073)) (node (lf 66524816023577) (lf 92365419806760) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827037) (lf 122606955462698) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 6936768486617095995412) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 837753098675372056) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 102261024309294) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 6936741458422261956616) (lf 6912794663) (lf 6912794663)) (node (lf 3440973) (lf 1098975076840013872) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764803079) (lf 13087014940) (lf 792724797640802342) (lf 4764803079)) (node (lf 34637904994319) (lf 105559559241756) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285601153092) (lf 7822347334334842257472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695761) (lf 1098971776962953258) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435940873) (lf 837769597188259894) (lf 8707718983484380266544) (lf 5435940873)) (node (lf 7852154901) (lf 8855337962174994251806) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 1004407180038225934) (lf 729159) (lf 729159)) (node (lf 1121531563521933528) (lf 7010555459613533536270) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959660571) (lf 83565836730392) (lf 8781695128555888640080) (lf 3959660571)) (node (lf 103916399648939) (lf 837769590141796396) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 1071972721602969648) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 1062930883168108564) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 8855392002071987912728) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305052832) (lf 1080977167783411758) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136905372803303) (lf 8781505937789120135176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359067) (lf 1044938478381236284) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751668233) (lf 954870333990141982) (lf 9003074048749571244070) (lf 2751668233)) (node (lf 1450033) (lf 131948912312348) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 954873078608461896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856689) (lf 103363488743480) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704458261) (lf 107214866579514) (lf 1062947375842525234) (lf 5704458261)) (node (lf 34638441930791) (lf 864783491727196200) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728663) (lf 122606553661476) (lf 1728663) (lf 1728663)) (node (lf 16443613373) (lf 8781587005880947834894) (lf 16443613373) (lf 16443613373))) (node (node (lf 1288063580369010710) (lf 756688303235072024) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738222026781) (lf 105558217064492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 87970326577160) (lf 1990887) (lf 1990887)) (node (lf 3506485) (lf 792723705108496420) (lf 3506485) (lf 3506485))) (node (node (lf 57728185999369) (lf 92361929850908) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 864791190456238134) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 855765302456598548) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 6494019616045590200356) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 89620398571544) (lf 8707664933691781955620) (lf 1597573)) (node (lf 58827831894059) (lf 131948911886364) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527523827993837576) (lf 864793389479493690) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131957302051044) (lf 765702106002047012) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476770955) (lf 107215269134380) (lf 8707709972986590625834) (lf 11476770955)) (node (lf 12886352040) (lf 837756396002197534) (lf 12886352040) (lf 12886352040)) (node (lf 62128917192777) (lf 122604673761288) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 1098982772079231038) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546503) (lf 109964249628744) (lf 936852081955274808) (lf 10671546503)) (node (lf 8120639543) (lf 8855274917277769089064) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1071972720797663268) (lf 16711885013) (lf 16711885013)) (node (lf 7584096321) (lf 9002749779680795328532) (lf 7584096321) (lf 7584096321))) (node (node (lf 417827) (lf 954846689523777560) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 1117024657037197356) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 93469226237994) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 100066497314844) (lf 8781496945983028166692) (lf 11074084997)) (node (lf 59927477755949) (lf 954863182198259740) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1062940780920668198) (lf 1974385) (lf 1974385))) (node (node (lf 5301854223) (lf 102265520603182) (lf 936845484885475376) (lf 5301854223)) (node (lf 1089971177395601554) (lf 837756398552432670) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 122608164110396) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 765699907113009166) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280490633) (lf 1080980469741125716) (lf 8707718990081450033212) (lf 119307280490633)) (node (lf 67624193466427) (lf 8855392010868080934952) (lf 67624193466427) (lf 67624193466427)) (node (lf 1810587) (lf 1099000916034355242) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 8781442893991406600212) (lf 3408153) (lf 3408153))) (node (node (lf 100616656707719) (lf 864774696439644184) (lf 100616656707719) (lf 100616656707719)) (node (lf 105565935550622) (lf 927847081589604398) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257831) (lf 7010555456314998652936) (lf 15638257831) (lf 15638257831)) (node (lf 3408207) (lf 882803394237464626) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 107212987269150) (lf 8560081975002093977638) (lf 10134560903)) (node (lf 25841409253391) (lf 109957605818396) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 954868680561950784) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722499121) (lf 855780695619387440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 149538950201352) (lf 900827140072210486) (lf 8781587024572645507120) (lf 149538950201352)) (node (lf 3825508373) (lf 1116979577060163614) (lf 3825508373) (lf 3825508373)) (node (lf 974931) (lf 116009215361044) (lf 974931) (lf 974931)) (node (lf 136905708339416) (lf 846754799298215950) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12550660251) (lf 864774695634042904) (lf 12550660251) (lf 12550660251)) (node (lf 138001394393259) (lf 954863182198259756) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810645) (lf 1004407182454145074) (lf 1810645) (lf 1810645)) (node (lf 3522847) (lf 9002857866071852417044) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 9150666008041444212760) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115489988768) (lf 1117009263874179118) (lf 106115489988768) (lf 106115489988768)) (node (lf 136904835915945) (lf 846754804666957838) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 1098982773421408318) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 1116999920575774750) (lf 7010555475006696325162) (lf 79791760605869319544422404)) (node (lf 35737416622121) (lf 756691601904173086) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 113256140750924) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587504) (lf 127552744915000) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83572884127876) (lf 102265520914490) (lf 8707709977384637136946) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 92365419544616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023623) (lf 116012436684880) (lf 2023623) (lf 2023623)) (node (lf 137455329968316) (lf 792721505279934484) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 105014166282395) (lf 7822176175558769311768) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362575917) (lf 1116998268757737516) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 846753704886894600) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 855774099891798052) (lf 3424567) (lf 3424567))) (node (node (lf 97318121824393) (lf 864783491727163420) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 900819987475267638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181262891) (lf 1098959682335047700) (lf 7181262891) (lf 7181262891)) (node (lf 3342703) (lf 7010528450110397169700) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 864780748853870616) (lf 855774093315080228) (lf 1597575)) (node (lf 128655344099490) (lf 105557411610652) (lf 128655344099490) (lf 128655344099490)) (node (lf 128107132035271) (lf 900822186498523194) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 846766899294863396) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 13086851116) (lf 9003056036550084984874) (lf 13624270987)) (node (lf 131954281685160) (lf 1080950779504082974) (lf 131954281685160) (lf 131954281685160)) (node (lf 132505178595529) (lf 10738565203) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114389) (lf 1062963870664851536) (lf 16712114389) (lf 16712114389))) (node (node (lf 31337759285257) (lf 1117002671837872200) (lf 1098981670956531768) (lf 31337759285257)) (node (lf 66524279136281) (lf 7822284270745919422504) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 950356289538883622) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 6494019607249497178132) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 6863008534118911098904) (lf 1466531) (lf 1466531)) (node (lf 4228341807) (lf 954863182198259758) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1062942981286101034) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 105564055535644) (lf 9002866882067200196644) (lf 13221601413)) (node (lf 11068532865974057410596) (lf 927843783054671900) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13893197963) (lf 900825485033406528) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946225) (lf 93467884060714) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 109964249595950) (lf 1098975073886732336) (lf 113810124955783)) (node (lf 3825623077) (lf 864777994974527518) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 129757338501228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516142774) (lf 1062937482520002574) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 972865490711134356) (lf 131954482479200) (lf 8560226102284798001212) (lf 972865490711134356)) (node (lf 94902964506261946789871642) (lf 9150666016837537234984) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728715) (lf 122607358115888) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 7010564470111323176980) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981128999074) (lf 9150449835259330035736) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592313) (lf 1116998268757737518) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 7010564463514253410312) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 1098976176351641650) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 837759151492251678) (lf 846767993437749286) (lf 11208351879)) (node (lf 61026049810447) (lf 6443073564) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758518798) (lf 1116998268757999680) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7583965233) (lf 1062946278478807088) (lf 7583965233) (lf 7583965233))) (node (node (lf 82814444134824463330082835) (lf 107214598307894) (lf 9003056039848619868208) (lf 82814444134824463330082835)) (node (lf 7852236837) (lf 954849988864278558) (lf 7852236837) (lf 7852236837)) (node (lf 12618104419557378146326) (lf 950352989795991572) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056427) (lf 7231970431693979353102) (lf 2056427) (lf 2056427))) (node (node (lf 1279055281468424212) (lf 83569326391320) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 7010609527555859234970) (lf 864793387331960876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 129757338239032) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 8707908119275567382548) (lf 3195179) (lf 3195179))) (node (node (lf 26940786647049) (lf 819741997224149020) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 7084387493895012302902) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 1071934786035892238) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473761) (lf 1062977066146562152) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187370117) (lf 837761900606865448) (lf 801734195918815274) (lf 110511187370117)) (node (lf 7583703087) (lf 756691605259616286) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 1117009263874179148) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 855787292689154108) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 900827140743299136) (lf 7674701316454277955634) (lf 116558232961156)) (node (lf 105015642841239) (lf 837761893560336424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 950356289404665892) (lf 1777753) (lf 1777753)) (node (lf 134156258083004) (lf 855771900063236116) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8191075032088930599054) (lf 819738698689380376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559227) (lf 1080973869248479276) (lf 12953559227) (lf 12953559227)) (node (lf 1597603) (lf 720654014831771656) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 1062939682751217700) (lf 3359035) (lf 3359035))) (node (node (lf 128104984289445) (lf 92365419511836) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217785703672605851654) (lf 1080963973643862070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 96767761809456) (lf 15906726059) (lf 15906726059)) (node (lf 3187075) (lf 6567833613938326896676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 107212585041944) (lf 1062939679261130788) (lf 1335443)) (node (lf 26941055131685) (lf 116553870065692) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 102261024456762) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 1044925282899525668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9463480452) (lf 10939531308) (lf 7010564485504485965872) (lf 9463480452)) (node (lf 7717969971) (lf 819741998700740638) (lf 7717969971) (lf 7717969971)) (node (lf 131955422773448) (lf 122606553497636) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023543) (lf 1099005861823414376) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 13087014988) (lf 1071961172301299768) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 900812289551695912) (lf 3825541145) (lf 3825541145)) (node (lf 1007691) (lf 950356289807319082) (lf 1007691) (lf 1007691)) (node (lf 3326217) (lf 8707628896098669903892) (lf 3326217) (lf 3326217))) (node (node (lf 92370051022980) (lf 819738701508034584) (lf 92370051022980) (lf 92370051022980)) (node (lf 4228309023) (lf 864793387331960878) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 7010510420318724866056) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 846773497706807344) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7231862348606289805445) (lf 113262784528412) (lf 9003074047650059616292) (lf 7231862348606289805445)) (node (lf 61026184060971) (lf 1116994970222805020) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 954868679756578880) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211025) (lf 936842190377320490) (lf 7584211025) (lf 7584211025))) (node (node (lf 113260302033034) (lf 10939531310) (lf 8560136023695180660784) (lf 113260302033034)) (node (lf 4094058517) (lf 9150449838557864919070) (lf 4094058517) (lf 4094058517)) (node (lf 8117540287063797563540) (lf 1004392886386851854) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 7010510423617259749390) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 136352529055840) (lf 8781695117560772362300) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 116553870065708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956932425629850) (lf 1004407182319927344) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 846758097833099284) (lf 3473693) (lf 3473693))) (node (node (lf 1384489) (lf 83569326784536) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 6443073582) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807456308923179341512744) (lf 7231970428395444469768) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539285) (lf 127554087092280) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 8560136018197622521894) (lf 1122313)) (node (lf 61027123585039) (lf 1080977167783411740) (lf 61027123585039) (lf 61027123585039)) (node (lf 113813078204559) (lf 109957605851208) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 846774595876257842) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 855781789896474674) (lf 12013756563)) (node (lf 11363716799950563344404) (lf 1116979577060327454) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 2023641) (lf 1004406080929234964) (lf 2023641) (lf 2023641)) (node (lf 16846332141) (lf 7231979438893234110478) (lf 16846332141) (lf 16846332141))) (node (node (lf 10478164998020038606868) (lf 6715326495137909162008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224218816401005428890) (lf 102261024309292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990885) (lf 1062972121565462608) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 9003074038853966594068) (lf 3457327) (lf 3457327))) (node (node (lf 57727112224777) (lf 954849988058529820) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 8855274924974350483510) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835670185) (lf 792714907673296916) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309923) (lf 747687701855387684) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900812293645844612) (lf 92369916264488) (lf 9002812842170206535722) (lf 900812293645844612)) (node (lf 4362477613) (lf 864777994169057310) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 1117005965339394126) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1062952875548573756) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 954868685058244672) (lf 9002866889763781591090) (lf 3691192343)) (node (lf 855784546461073558) (lf 1116985074618056744) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 116009483042852) (lf 5973385241) (lf 5973385241)) (node (lf 1720442135784570942) (lf 6272631656766815633428) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 8191210140077751713934) (lf 83567984345112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 131948912148524) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852597349) (lf 747685508200841224) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 801732003874881574) (lf 3506491) (lf 3506491))) (node (node (lf 1044931881915957412) (lf 100059182366748) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893165191) (lf 8855364996966898057270) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 104464343203902) (lf 16846250155) (lf 16846250155)) (node (lf 3383707) (lf 7674638258362913259556) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138821) (lf 3277185) (lf 801730897383931940) (lf 1138821)) (node (lf 32438747504683) (lf 113254932512796) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259970569) (lf 1116992771199860790) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144652) (lf 130852622270574) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033517067) (lf 102265520603180) (lf 7010609518202224869418) (lf 5033517067)) (node (lf 7583834161) (lf 1080950779504066590) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1004380791356112904) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 1044939576550686782) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 9003074055346641010738) (lf 12282175639)) (node (lf 4362543159) (lf 7379535391378320605224) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1004407181514620964) (lf 5973286937) (lf 5973286937)) (node (lf 925761) (lf 7010501419716539875348) (lf 925761) (lf 925761))) (node (node (lf 12886220952) (lf 1116976278525018136) (lf 12886220952) (lf 12886220952)) (node (lf 35738356146207) (lf 1117009263874179116) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564549) (lf 1044923083607834632) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 1071947981517602854) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 13086588956) (lf 7674692301558441803812) (lf 4630585349)) (node (lf 59927477723179) (lf 864791188308672540) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 9150539925943575281722) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436268750) (lf 91268860805158) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1155204) (lf 136352529055788) (lf 9002812845468741419056) (lf 1155204)) (node (lf 133603213631667) (lf 7084387480700872769566) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 14161117240) (lf 1728707) (lf 1728707)) (node (lf 974951) (lf 7010429358823966933006) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 1117005970372755534) (lf 1071986461069115448) (lf 88520954929289)) (node (lf 66524279021593) (lf 1080956277062467624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810643) (lf 1004406082405629994) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 7010555462912068419604) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 7822257240352062128152) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309471) (lf 1080966172666970158) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040927463) (lf 7010528434717234380808) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 97867272749106) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 131952334995484) (lf 6936768496512700645414) (lf 2617368583)) (node (lf 61027123601455) (lf 1080969471201902620) (lf 61027123601455) (lf 61027123601455)) (node (lf 12249124504285802504260) (lf 927847082797678656) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722695729) (lf 801737500090843184) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219407) (lf 878304194132918326) (lf 9002866888664269963312) (lf 5436219407)) (node (lf 4094107685) (lf 954849988058906654) (lf 4094107685) (lf 4094107685)) (node (lf 974937) (lf 1004417075643023374) (lf 974937) (lf 974937)) (node (lf 136905708437736) (lf 6936777490517815869454) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3959676955) (lf 83565970948120) (lf 8781713142954398154832) (lf 3959676955)) (node (lf 103916399648923) (lf 864791188308672556) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 1071979318672736304) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1071938082557067284) (lf 3440927) (lf 3440927))) (node (node (lf 31339370061863) (lf 9150539907251877609496) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115624304816) (lf 1117005965339246638) (lf 106115624304816) (lf 106115624304816)) (node (lf 132506789404873) (lf 87970460827662) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391835) (lf 1071960076145508412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899151881) (lf 89620801650718) (lf 6567833617236861780010) (lf 4899151881)) (node (lf 35737416622125) (lf 136347495694364) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 1080973869248675912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 104463000387640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704491029) (lf 927848738104918074) (lf 1071954575231483954) (lf 5704491029)) (node (lf 34638307680295) (lf 900812289283031080) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 122607493185586) (lf 1827015) (lf 1827015)) (node (lf 16443482301) (lf 738678309751390228) (lf 16443482301) (lf 16443482301))) (node (node (lf 1288063580369010702) (lf 6862945483724127797272) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4094124077) (lf 954868679756480556) (lf 4094124077) (lf 4094124077)) (node (lf 1892547) (lf 738667313829806088) (lf 1892547) (lf 1892547)) (node (lf 3522869) (lf 801730904363253796) (lf 3522869) (lf 3522869))) (node (node (lf 97318121824421) (lf 92362064068636) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 8855301946572114755638) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 936830095749414932) (lf 7449976939) (lf 7449976939)) (node (lf 3342697) (lf 6567806592340562624548) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 107212584615960) (lf 8781451909986754379812) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 136347495268380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 8855301948771138011194) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 792723703766319140) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 109962102112300) (lf 8781496949281563050026) (lf 13624254603)) (node (lf 16107577512) (lf 864777994169073694) (lf 16107577512) (lf 16107577512)) (node (lf 6510223433) (lf 1044957718224109576) (lf 6510223433) (lf 6510223433)) (node (lf 136905641320661) (lf 936856484028481604) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224791) (lf 927851487487967304) (lf 1044938474622779448) (lf 12282224791)) (node (lf 35737953558569) (lf 9150422822457658785832) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 1071979317867429924) (lf 14564368537) (lf 14564368537)) (node (lf 1729448235124916288) (lf 747678905762365460) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 1351843) (lf 83569326538776) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 837769590141796398) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241445) (lf 6493992579054663139336) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 846770199171924010) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 107214597963804) (lf 9002857874867945439268) (lf 13221568645)) (node (lf 59927477723173) (lf 100062001020956) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 900825483691229248) (lf 5302231115) (lf 5302231115)) (node (lf 62129856946281) (lf 1071947980175425574) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 107214866432046) (lf 1044931877552980016) (lf 5301985295)) (node (lf 1089973376418857106) (lf 8855274911780210950174) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48933972254741) (lf 116011228561470) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 792721504877281294) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 1080980471888609364) (lf 8781505966376422457404) (lf 119307817394313)) (node (lf 33539064487963) (lf 9150539916047970631720) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827019) (lf 950357389721616432) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 9002803822876323872788) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 7822284261949826400280) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015844192414) (lf 954868679756480558) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 936846589766008882) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 107212987285534) (lf 8781442903887011250214) (lf 11208302727)) (node (lf 61026049810471) (lf 1080973869248479260) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 8855392024062220468288) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584161873) (lf 882802293383659568) (lf 7584161873) (lf 7584161873))) (node (node (lf 149538950479886) (lf 107214598144054) (lf 9002947953457562779696) (lf 149538950479886)) (node (lf 7852204069) (lf 927828391100006430) (lf 7852204069) (lf 7852204069)) (node (lf 679959) (lf 122606285127700) (lf 679959) (lf 679959)) (node (lf 136905574121688) (lf 855761998687174670) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12550627475) (lf 900803493189877784) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 100062001020972) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1062965522482430002) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 8707718968091217477652) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999399) (lf 756691601501437980) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 131948912312366) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 855762003921715214) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375457) (lf 936856485370658884) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92919001325703) (lf 92369915838504) (lf 8560081977201117233194) (lf 92919001325703)) (node (lf 3288719401) (lf 6715371534432717832222) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 1080977167783411788) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 129751768203320) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954846693886673028) (lf 107214866743354) (lf 8781496953679609561138) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 1080956277062205480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630359) (lf 1004393987374891044) (lf 1630359) (lf 1630359)) (node (lf 137455329837244) (lf 801728704534691860) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 105014166282383) (lf 756688306724732952) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575901) (lf 109956263641132) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 936825697434468360) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 882795697656070180) (lf 3506487) (lf 3506487))) (node (node (lf 128104984289447) (lf 900812289282998300) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276495052932) (lf 8855337975369133785142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 90170692042788) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 878307490654584856) (lf 882795691481956388) (lf 1204363)) (node (lf 128654337392778) (lf 109955994992668) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 855774098549620772) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 113262784528428) (lf 9003074050948594499626) (lf 11476885643)) (node (lf 1466419) (lf 1116979577059917854) (lf 1466419) (lf 1466419)) (node (lf 131955422773448) (lf 14966587532) (lf 131955422773448) (lf 131955422773448)) (node (lf 136905641205973) (lf 1071971069919608912) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428896601853558792) (lf 113262784528460) (lf 936853181466918968) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 864783493874843688) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1004399485067329574) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 6567806583544469602324) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 100062001020974) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 6272640657369000624136) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 1098971778305130538) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 26941189349415) (lf 954865381221548060) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053955576127045770) (lf 8855337980866691924032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211049) (lf 846770197829746730) (lf 7584211049) (lf 7584211049))) (node (node (lf 86871016292486) (lf 13086851118) (lf 7010609521500759752752) (lf 86871016292486)) (node (lf 3825623061) (lf 7600923336363444011038) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 130856850129006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 1071944681774759950) (lf 2039929) (lf 2039929))) (node (node (lf 972861642219094152) (lf 136347495694371) (lf 8707800054874742849596) (lf 972861642219094152)) (node (lf 94905178124558541550665770) (lf 100059182383148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056395) (lf 950362887279837232) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 8707664924895688933396) (lf 3375389) (lf 3375389))) (node (node (lf 1035920284480454790) (lf 7822320290746845429784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 954873077803057198) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 846751500763332616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 103364830920760) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 878304192522305566) (lf 1044926379994841126) (lf 13355835527)) (node (lf 34637770711055) (lf 131948912148508) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967755) (lf 9150666030031676768320) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 1071953477733564464) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 1080963973643681827) (lf 8781713125362212110384) (lf 10403094675)) (node (lf 7852236821) (lf 8855392005370522796062) (lf 7852236821) (lf 7852236821)) (node (lf 1777875) (lf 1004399483859370004) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 7674692289463813898254) (lf 2056379) (lf 2056379))) (node (node (lf 1279072873654468628) (lf 1080947480969052184) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224227824150620029098) (lf 900822184887795756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1062972120223285308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 8781695095570539806740) (lf 3457325) (lf 3457325))) (node (node (lf 57727649128485) (lf 837756396002066460) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 837769591349788726) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 87970863480852) (lf 136905372803273) (lf 136905372803273)) (node (lf 3514795) (lf 1099005863165591656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 864783498371137576) (lf 6936777505910978658346) (lf 110512261243017)) (node (lf 35737416605737) (lf 9150341752166807830558) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 131948912312396) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 882808890453426236) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558434312324) (lf 105564055633984) (lf 8560145031993947045938) (lf 116558434312324)) (node (lf 135802505322675) (lf 864783491727212584) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 1004399484933111844) (lf 6510288981) (lf 6510288981)) (node (lf 1007727) (lf 1044923084413141012) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627843104918) (lf 837753097467297816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12886450362) (lf 1117002666804314156) (lf 12886450362) (lf 12886450362)) (node (lf 8929278100447367282850) (lf 6936615357632695353352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 1098968479770247204) (lf 3391803) (lf 3391803))) (node (node (lf 128104447385737) (lf 1080956277062172700) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 1116992771199696950) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 97867273437234) (lf 16846282987) (lf 16846282987)) (node (lf 3219847) (lf 792723698129174564) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 1116999920173121560) (lf 1071946878650089508) (lf 1597587)) (node (lf 33538393350187) (lf 6442827804) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 1080966172667117626) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192090831) (lf 1062939681409040420) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9463480452) (lf 13087014956) (lf 7674647272159237783600) (lf 9463480452)) (node (lf 3959840787) (lf 7822239229252087496734) (lf 3959840787) (lf 3959840787)) (node (lf 16107839688) (lf 116009886384170) (lf 16107839688) (lf 16107839688)) (node (lf 8121147507) (lf 1071986463082397804) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832560988168) (lf 136352529055820) (lf 1098982770468175928) (lf 10330573028832560988168)) (node (lf 8120639529) (lf 7822320299542938452008) (lf 8120639529) (lf 8120639529)) (node (lf 614427) (lf 1004399485335765034) (lf 614427) (lf 614427)) (node (lf 3375377) (lf 9002776801278559600660) (lf 3375377) (lf 3375377))) (node (node (lf 125355601207458) (lf 8855256894083166552088) (lf 125355601207458) (lf 125355601207458)) (node (lf 4228243487) (lf 900822184887795758) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 8560036922513145774088) (lf 7449944167) (lf 7449944167)) (node (lf 3457353) (lf 1044931881311469616) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 116559171977244) (lf 9003083054849314373668) (lf 1006706695)) (node (lf 34637904994343) (lf 900825483422728220) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249052440094493458500) (lf 105559559340096) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584210993) (lf 1044928581434409002) (lf 7584210993) (lf 7584210993))) (node (node (lf 113260302033030) (lf 13087014958) (lf 8707709976285125509168) (lf 113260302033030)) (node (lf 7852236851) (lf 7600959365160463040542) (lf 7852236851) (lf 7852236851)) (node (lf 9003002018649834406036) (lf 950356287928270862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032761) (lf 8781397854696597929998) (lf 8121032761) (lf 8121032761))) (node (node (lf 2080612379) (lf 1117024662070427760) (lf 8781713131959281877052) (lf 2080612379)) (node (lf 94905178124557991190806554) (lf 6442827820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1004417077924724784) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 855765297222058004) (lf 3490077) (lf 3490077))) (node (node (lf 26940786663461) (lf 1080947480969445400) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421857) (lf 131948912148526) (lf 106115691421857) (lf 106115691421857)) (node (lf 108807751456828358694338600) (lf 7674692286165279014920) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359063) (lf 129753110380600) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1677795335) (lf 107212987531294) (lf 8707709970787567370278) (lf 1677795335)) (node (lf 91277957880799342247591950) (lf 116554675683356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405532717199) (lf 1080973869248512072) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 855781795131015218) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 882803388063350834) (lf 1220629)) (node (lf 11363716799950965997588) (lf 9150666011339979096094) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815)) (node (lf 16846332093) (lf 8781505941087655018510) (lf 16846332093) (lf 16846332093))) (node (node (lf 1279072875734867988) (lf 7822131139562495524888) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 9224227823600260169882) (lf 1080966172666970156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1071979320820219984) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 9003083046053221351444) (lf 3211569) (lf 3211569))) (node (node (lf 31339370061833) (lf 86867861291036) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 9150422830154240180278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 801722106928054292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178857) (lf 6936723459416915230756) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7379454317793297612932) (lf 107213658783784) (lf 855777391849963562) (lf 7379454317793297612932)) (node (lf 62126769446957) (lf 900806791724892190) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965263) (lf 1080980466318442580) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 1071960074803331132) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 8707908135768241799218) (lf 3691241495)) (node (lf 1107989974220161190) (lf 6863008542915004121128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 122606552809508) (lf 6510288969) (lf 6510288969)) (node (lf 991345) (lf 6493992585651732906004) (lf 991345) (lf 991345))) (node (node (lf 106113677910169) (lf 927825091356885016) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 136347495530540) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 765699906710355976) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 91270202982438) (lf 3350935) (lf 3350935))) (node (node (lf 1044928033423917192) (lf 102258474057756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 954863183003811894) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 107762878087236) (lf 15772246187) (lf 15772246187)) (node (lf 3408255) (lf 8560081973902582349860) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 1204357) (lf 107212584484888) (lf 6936777502612443775012) (lf 1204357)) (node (lf 25841543503883) (lf 116553870049308) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729796874249) (lf 9150666024534118629430) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177963) (lf 134151157153908) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 107214866432044) (lf 7231970447087142141994) (lf 9597722763)) (node (lf 91882494649641645491191848) (lf 1116979577059901470) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510223437) (lf 1004392885984198664) (lf 6510223437) (lf 6510223437)) (node (lf 7852564565) (lf 1062953975060201534) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 1116998271643877440) (lf 855787287454646328) (lf 10671546515)) (node (lf 3825655849) (lf 7822257249148155150376) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 1044957720103157796) (lf 8120901657) (lf 8120901657)) (node (lf 794689) (lf 8707601874500905631764) (lf 794689) (lf 794689))) (node (node (lf 319523) (lf 819738698689396760) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 131948912312364) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 1062937482117349384) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 1098969579281874982) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 10939121692) (lf 8560136017098110894116) (lf 9463472261)) (node (lf 33538393350181) (lf 900819985864507420) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 1080966172667281466) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957436235982) (lf 846767998806491174) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1171471) (lf 100066497314862) (lf 846773490995888176) (lf 1171471)) (node (lf 837769598262853778) (lf 837756397210255390) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990867) (lf 14966423608) (lf 1990867) (lf 1990867)) (node (lf 974903) (lf 738678309348737038) (lf 974903) (lf 974903))) (node (node (lf 88520954912905) (lf 116559172075604) (lf 1099008059235991608) (lf 88520954912905)) (node (lf 94300641436780481776779288) (lf 1116985074618302504) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810635) (lf 1004417077522071594) (lf 1810635) (lf 1810635)) (node (lf 3358995) (lf 8560081965106489327636) (lf 3358995) (lf 3358995))) (node (node (lf 88859811084653856798556166) (lf 837753100017549336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565935583414) (lf 1116994970222805038) (lf 105565935583414) (lf 105565935583414)) (node (lf 16577798375) (lf 8781415865796572561416) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 846774597218435122) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 131954482479132) (lf 7010555472807673069606) (lf 4765048839)) (node (lf 61026184060943) (lf 1116998268757737500) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 7584194641) (lf 96766418944048) (lf 7584194641) (lf 7584194641))) (node (node (lf 5436219401) (lf 864791194952532022) (lf 8560226095687728234544) (lf 5436219401)) (node (lf 4094107669) (lf 86867861667870) (lf 4094107669) (lf 4094107669)) (node (lf 729111) (lf 1044957718626762766) (lf 729111) (lf 729111)) (node (lf 136905708437720) (lf 8781451897892126474254) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579283) (lf 819738698689249304) (lf 8781713156148537688168) (lf 10671579283)) (node (lf 138001394393267) (lf 900819985864507436) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 1098994319367241776) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 1098959680723943444) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663433) (lf 1080947480969609240) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304800) (lf 116554675683374) (lf 106115624304800) (lf 106115624304800)) (node (lf 132506789404841) (lf 738668413609869326) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440987) (lf 1098981673909780540) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899282953) (lf 107212987695134) (lf 792726996664057898) (lf 4899282953)) (node (lf 3288719405) (lf 1117024657037197340) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 1117002666804510792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789224625) (lf 107761535320120) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108257235091) (lf 954865386523361338) (lf 1098976173398360114) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 92364077367336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023647) (lf 14966587448) (lf 2023647) (lf 2023647)) (node (lf 15906611389) (lf 747685509006147604) (lf 15906611389) (lf 15906611389))) (node (node (lf 1288063580368977934) (lf 7084306412609045069848) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094124061) (lf 105559559241772) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 792710509358350344) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 90170691354660) (lf 3359031) (lf 3359031))) (node (node (lf 92919941079177) (lf 819747494782369820) (lf 92919941079177) (lf 92919941079177)) (node (lf 954873085387358340) (lf 9150449851752004452406) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742763) (lf 1062930885316018196) (lf 7315742763) (lf 7315742763)) (node (lf 3195245) (lf 765702100364902436) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204359) (lf 89620398587928) (lf 9002812838871671652388) (lf 1204359)) (node (lf 129205167022219) (lf 100059182383132) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485861384) (lf 9150449853951027707962) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584211023) (lf 801730903021076516) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 109964249595948) (lf 8707718980185845383210) (lf 10403045515)) (node (lf 16107700401) (lf 954849988058660894) (lf 16107700401) (lf 16107700401)) (node (lf 7583965257) (lf 116008409989140) (lf 7583965257) (lf 7583965257)) (node (lf 16443662549) (lf 1062957273595084868) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 109964249792584) (lf 1062952873400696888) (lf 12282159239)) (node (lf 35737953558553) (lf 7379562412976084877352) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 1098994318561935396) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 6936723450620822208532) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1080947480969199640) (lf 1368227) (lf 1368227)) (node (lf 4228341815) (lf 900819985864507438) (lf 4228341815) (lf 4228341815)) (node (lf 16443613413) (lf 738665109437841416) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 882798996190953514) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 102265520603164) (lf 8707718976887310499876) (lf 10000375941)) (node (lf 11068316686594672508964) (lf 1080963973643681820) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99740291179273090748661770) (lf 7600959383852160712768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211053) (lf 792727002301202474) (lf 7584211053) (lf 7584211053))) (node (node (lf 43433863667727) (lf 105564055535662) (lf 1062946276330897456) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 9150422816960100646942) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 122608298328126) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 846764700405825550) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 1117009268907638868) (lf 9002866895261339729980) (lf 720660063086346376)) (node (lf 67624059232307) (lf 1080956277062631464) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056415) (lf 1004400585250062384) (lf 2056415) (lf 2056415)) (node (lf 3473689) (lf 801722101290909716) (lf 3473689) (lf 3473689))) (node (node (lf 127005875298439) (lf 864774697781821464) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 105559559241774) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 8781442887394336833544) (lf 16040911015) (lf 16040911015)) (node (lf 3539279) (lf 1044932980823097394) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 819744752982736926) (lf 801731996895559718) (lf 13355786375)) (node (lf 34637770743823) (lf 1117002666804314140) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322785372643846045710) (lf 9150539929242110165056) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584161841) (lf 936845488912203824) (lf 7584161841) (lf 7584161841))) (node (node (lf 1225023082331226120) (lf 927848737836482614) (lf 8707908134668730171440) (lf 1225023082331226120)) (node (lf 7852204053) (lf 8855364983772758523934) (lf 7852204053) (lf 7852204053)) (node (lf 581655) (lf 950349691261059092) (lf 581655) (lf 581655)) (node (lf 1007675) (lf 1071934784022183950) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 83567984214040) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 1080963973643681836) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826975) (lf 1062972119552196658) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 9002866873271107174420) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 86864371630108) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 136347495694382) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 936826797214531598) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408225) (lf 1062963872007028816) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110511187370119) (lf 107213658357800) (lf 8707655929791062081578) (lf 110511187370119)) (node (lf 4362477615) (lf 6862945487022662680606) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434573) (lf 116554675683404) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 130851279847480) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 116558434312338) (lf 1080966176089964602) (lf 9002857882564526833714) (lf 116558434312338)) (node (lf 93696104730989123407757334) (lf 1116985074618040360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 950352990869733412) (lf 2023575) (lf 2023575)) (node (lf 137454792966332) (lf 87970862792724) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 105014032031887) (lf 9150341748868272947224) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 954873077803057196) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 1062926487001071624) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 936838893184614436) (lf 3211577) (lf 3211577))) (node (node (lf 128104447402121) (lf 92364077334556) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 954863182198439990) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 91270203670566) (lf 16846266603) (lf 16846266603)) (node (lf 3195253) (lf 8707628904894762926116) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335435) (lf 927848735823216664) (lf 936838887815708708) (lf 1335435)) (node (lf 1053944578863022218) (lf 5100650524) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 9150485882748046737466) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 882795696313892900) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624500363) (lf 116559171977260) (lf 801737494453698608) (lf 13624500363)) (node (lf 3959873587) (lf 6863008537417445982238) (lf 3959873587) (lf 3959873587)) (node (lf 14027440328) (lf 90169349398564) (lf 14027440328) (lf 14027440328)) (node (lf 16443547861) (lf 1098992667683881040) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 116559171977292) (lf 1044939574134423608) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 8855301938875533361192) (lf 4362543129) (lf 4362543129)) (node (lf 1007709) (lf 122606687027238) (lf 1007709) (lf 1007709)) (node (lf 3211529) (lf 765693304271880212) (lf 3211529) (lf 3211529))) (node (node (lf 3020234789) (lf 819738700165857304) (lf 3020234789) (lf 3020234789)) (node (lf 34638307647519) (lf 1080963973643681838) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547813) (lf 6494001586253917896712) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 801737501433020464) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 34637904994347) (lf 102261024309276) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388921925) (lf 9150485886046581620800) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 855777397084504106) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927828394254614662) (lf 113262784528430) (lf 7231970450385677025328) (lf 927828394254614662)) (node (lf 7852204083) (lf 864777996316704798) (lf 7852204083) (lf 7852204083)) (node (lf 134704470204565) (lf 134154579705972) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 6494001589552452780046) (lf 8121131113) (lf 8121131113))) (node (node (lf 972865490711134344) (lf 136350381572192) (lf 8781587031169715273788) (lf 972865490711134344)) (node (lf 94905178124558541550665754) (lf 102258474074156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 1004406082808283184) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 8781451901190661357588) (lf 3391773) (lf 3391773))) (node (node (lf 8486322021408760414342) (lf 900803494800850968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 109957605818414) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 855758700152291336) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 104464342564920) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208417415) (lf 864780749256523806) (lf 7010609516003201613862) (lf 11208417415)) (node (lf 61027123585063) (lf 136347495530524) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 927851479636213832) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 1098975075497836592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 9003074054247129382960) (lf 12013707411)) (node (lf 7852040213) (lf 9150539910550412492830) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 116008409301012) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 8560136005003482988558) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020038606868) (lf 1116976278524887064) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150620029082) (lf 102259682132012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1071979319612260414) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 9003056024455457079316) (lf 3506477) (lf 3506477))) (node (node (lf 31338833158153) (lf 900806791724777500) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 738671712144752660) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539297) (lf 1071986464424575084) (lf 3539297) (lf 3539297)))) (node (node (node (lf 756688309476966532) (lf 878307491728326696) (lf 7010564482205951082538) (lf 756688309476966532)) (node (lf 3288703017) (lf 819741997224263710) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 136347495694412) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 936852085981970492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 107215269232704) (lf 8707718984583891894322) (lf 1237015)) (node (lf 100617327796375) (lf 92364077383720) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 950357388916310052) (lf 5973385289) (lf 5973385289)) (node (lf 1007679) (lf 1062937482922655764) (lf 1007679) (lf 1007679))) (node (node (lf 8191210140627843104910) (lf 864774695634173976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 116553870311468) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 720657313366704136) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 765703206855852070) (lf 3440955) (lf 3440955))) (node (node (lf 128104984289417) (lf 1116985074618007580) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503794375) (lf 7822347328837284118582) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 10738565176) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 6936768495413189017636) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 7158066364012550996100) (lf 107212987154460) (lf 1098968476816965668) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 131948911902748) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 1116994970222952506) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058063) (lf 1071946880663797796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9463480452) (lf 136347495268387) (lf 8560090987698906873904) (lf 9463480452)) (node (lf 7718002739) (lf 819742000042917918) (lf 7718002739) (lf 7718002739)) (node (lf 696403) (lf 122606956150826) (lf 696403) (lf 696403)) (node (lf 8121147447) (lf 1099008060846669932) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560971784) (lf 954876383787122766) (lf 1098992666072973368) (lf 10330573028832560971784)) (node (lf 8120639513) (lf 900812290893873192) (lf 8120639513) (lf 8120639513)) (node (lf 1007643) (lf 1004400584847409194) (lf 1007643) (lf 1007643)) (node (lf 3408145) (lf 6567833605142233874452) (lf 3408145) (lf 3408145))) (node (node (lf 1026913085091496068) (lf 9150404799263056248856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691405495) (lf 102259682132014) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047274535) (lf 6494019600652427411464) (lf 7047274535) (lf 7047274535)) (node (lf 3342667) (lf 1062946279820984368) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1543577607) (lf 116561319460892) (lf 6494019617145101828134) (lf 1543577607)) (node (lf 26941189316623) (lf 105558217064476) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 1080969471202000960) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 1062942979943923754) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927828394254614662) (lf 131954482479150) (lf 8781496952580097933360) (lf 927828394254614662)) (node (lf 3422855189) (lf 7822320294045380313118) (lf 3422855189) (lf 3422855189)) (node (lf 9003002017000365523092) (lf 1004399483456716814) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 6936741461720796839950) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378259) (lf 711652306021744664) (lf 9003074061943710777406) (lf 1946378259)) (node (lf 105016045559987) (lf 131948911902764) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321749) (lf 1044957720908464176) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 882786895388934164) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 1116976278525280280) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691323553) (lf 136347495530542) (lf 106115691323553) (lf 106115691323553)) (node (lf 108807751488355205487591464) (lf 8560136001704948105224) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473751) (lf 134151156957240) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1677795333) (lf 927848736225869854) (lf 8781496947082539794470) (lf 1677795333)) (node (lf 91277957943850287122169870) (lf 1080980466318344220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 927851480844189768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1062947377990434866) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946361877) (lf 864793393975787578) (lf 936846584397103154) (lf 1946361877)) (node (lf 1499191) (lf 819747494782402600) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 1062972117538930708) (lf 1728711) (lf 1728711)) (node (lf 16846266557) (lf 9002866869972572291086) (lf 16846266557) (lf 16846266557))) (node (node (lf 1302559) (lf 711652310450946072) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1116994970222805036) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1099009165928333422) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 747687708834709540) (lf 3375413) (lf 3375413))) (node (node (lf 57728186064937) (lf 1080950779503951900) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 864791189114060854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052579048063144) (lf 81373256155156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211625) (lf 7674593222366639472676) (lf 3211625) (lf 3211625)))) (node (node (node (lf 900812294652502150) (lf 1080971124227833896) (lf 1044928579018096682) (lf 900812294652502150)) (node (lf 7583703085) (lf 86866519228446) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 1117009263874277460) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 1098981672567603260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 105564055797824) (lf 8781695112063214223410) (lf 10268893331)) (node (lf 1107989974220161174) (lf 7822239234749645635624) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 950362886474530852) (lf 8120967257) (lf 8120967257)) (node (lf 991329) (lf 6567779561946705330196) (lf 991329) (lf 991329))) (node (node (lf 10805821592) (lf 954846689523761176) (lf 10805821592) (lf 10805821592)) (node (lf 35738356211759) (lf 113256140750892) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 792721504474628104) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 846768000148668454) (lf 3375425) (lf 3375425))) (node (node (lf 1044931881915957384) (lf 105557411594268) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486430125394151096454) (lf 8855392018564662329398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 114359947853904) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441023) (lf 8707655926492527198244) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p32053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c2935c027013d49663fd8766a4770a5c86d47bd8ff61ef426951618a1a12f28afc2b91ecd1e263c58788900320043d6c7ed0f593eae275842495df038408c469f8d3e0c2c8af408181021bfc5774aed852e4592572c2cf022d278e2d585e092c7023400f486f8d5a1b1a040c08115d521b62e68ae10ae91ece1b99258814b133c08b40818f661b144f1896310da21bc3818aed0baa17342e18ae500fe0194246808115c215d436886e90cc20292574c7410ff61cd40aa4ae780ca045a570c6070da61ba2040c5010a9602045744adf8a9e4582534c54f074629a4024817894d3153c1d1923523fa051c00f49e393c62b84534813d0f66144c36386ad15be0e6c36291550e821fec3e68aeb0a862b8c57285d524752b8e27e848d0aa12b863d985130d8e1ab435486c50b4e13bc571817d026649ac5708aeb24762b7c3d986c510da21bc2ea85cd15ca15d430386d30dd2152c8a68ae907ca2b9c14b83d91f5549ae27384ef22c30e848b0474b8f161d2a934cfb51f8e0b347b452678a721bb2932c2eb24c71fc43b552618fa2497e3f8872ca4bb1aac92dc6a90ae9496636a86eca46f48dc3a05257a48e058a92ac02f01d60054051525384a642fa928c4a30979493e25184b8a49b050c1b18156a497055c924d2090e55481609e80f9240a058a923d1690231020629f849f13c62b9c070847f07b212cc2e091fe80ff01fc0018080a48b121c8ff524381ca4852920c0e1242b127c90a523f852e1d248b287d50ef548f62898132a4771c0c576523986120baa91bc7fb0f9948d62a783a3246704340ba52118a2648423d9c7b313c5486e27d849f243548c63ea8786a45f1ab4916c50f0baa1b2a3fcc7fb0ff11ece3498ae90a8e127c3408aeb09ea03943d9522b8fe21ce40aa47b3896a1ecc3fb87cf0aa2121c5735229874a04348b05227881e1e663d987f70f31489607284b4a4470a5c19b52138a26484a910c0e502ad487e3f887b495c72b8c3838aeaa43b1fdc3fe521b896a046490cc7b30fee1caa90bc7b30fee1d0a90ac4b50f6a1fc439c8156a42705f40808132a4230414099520f8d161a442ba520d8faa1d22905d17302ad48263fb8736a40f016c0675159827a4564902c15724071d043fd8734a403142c36351ff8a0215428fec14902e9463e045918ea3f716cc2d884f0a3f317e431142ad8ad215b406d82aca3ef15b42b0804d03691cc63ea8730a3eb161c2ef51f38b12177a8f8c5870c1547b60c891eca3df17cc8f6c08b042d471e2d591c6a3d7025429d51cb8326472a8f4c58f0dd902966b680a18142001405251e78a1e13c28f2c513026946862d785f9234206e28f1c5f3042546f60c991bca3c316ac0f691c0a3bf035c153c193054d47762d28622a3b715a48ecc1930559475e35691d58a1e176c36451d3812208528e8c08d01451e463e58790a39f0f3425783dea39b064c2b085690372003c15751cb801a00540dc8563055d460628484f08d9b00dc8c046c58d8a136c36651c985e246320a6c14f029a007a8e3c053037147162c691aea29f17b4305470f8e1e0002399c053042a15840dc417182e202d238ac18d229d1bce38a87328dd71bac29486f287db0f441f651c3831a00c40cd51c180a606d28dfc597033b06340ce5191831a46428c5c18d231546f606b919aa37715a4311474d8fe61d3222ec45d0a7517be2f785f10a7546e62ba801f035e15d400f86b1021f043c18141a1831a165c33c81a1000e0aaa3a9c7f50ea5468e0f2818d236e067c2ab8559234546de0018005036a158410a51b58be608528d9c18d000a06828d8c597235b06348d651af831a06828d6c031034146360c6918ca3570f4401c859907d146a61e880390b320fb28d3c18d0b1a06728d2c5f30c15468e0da91a1801a08528cfc4dd060546762a584bca33719e41565199831a00e42cc819ea32f00c404f51958bfa025c10b519381ae19e41a182aca323165c33c82ad000e06828c7c5f90429463619f918b854e0aa4003855b034146260c480450496069a6e1c71d1b5f1fec3a04dab8b221ba205ec263019d02ee05d800d0179369e33c86989b4b1adc35c91229b3701042cf81a69b2b36546cd8dab04a236ba6cdc23b046e370a6cacd9f1b4e09146d2423d9b3636546cf823d1b49366e8c48d9b046e365a8c4c249046a36aa8c3c4d709aa023c049853a843302442f98218a30b25c40718b3a8f3b1fb43ce4d93839206f46c9516b8a9a45aa20cc08b0135104620c841109e132b66568caf09e1460e2fd82148853458c0bd8149003d108e21484d9084546061e884b70b2a0fb28bfc5f70bea14ea8bec511026945ee28881368b831f3c2dfc7f70f65154e2e085530b7d45e62a384b302aa45de3da87f10e7145d62a181550aa245ce39b87f70f9d45c6216843ca2df10cc233516d831a063c0fe516b87ea1192313c6d50de1189631385610c4945a63a087fb0e51459e2898136a2cb050c1b38336827317f429d412f8272137409743558692025410b435386aa14e41a95163820e051c0bd5159827a45628b0c14b02e9457e14b82ea823703ec071811aa2bb13ac26d915b80ea10928acc38122a9455e8ab831706122f9a8abc9b3060a267a8aac0fd02c5454e2a0848708790236044808d0a7545462b68559229f00d40d0514d81ae0aaa8a5c02f0139) (ReplayFast.packedGroup 6 0x5ca0bac54f02e905de2a78176a5070e9494151ef832247ba8f0c18f23c146560c89194a2c7153c8b152eb8b6e1b12436c6c70d8a4134354886c82f7153c0bd52e987ee13c2973c51d089d4b9600780f0a5c703ec970c501023a49848ff52df8a1e175436152a189461a5c95052dd8a9a0fd427852db9ad6389c0e78e78a5b30b3c16b9010a5af49bc3a152d5882a13c2969c3a5021a0bfa968c31101f6486a3d3c7d50f4d4b3e34086c4a59b041409a52cb8f321022964d24b02294b1e07c8162a583151c070924ca567037409952af8da61b442ba479b8fe21e6a259c49f01c249348bb84b2a33b01a4190919ca463498408a47498aea483c35486c286ff18241bf426b8f6a020418a826a897b1d2491883b884d71ed425e870716b60d8c0408b3d04d60a2c1ba90a6a52b49343b583b88e7f1e2c39f519d8a8e038408a924924991cde3fb873725012ce61af86ec86ff181c2ba430d861a0dfa3dacb67010212f4959919d243a2d4c4bb8143252a2d143da850b0a1e2d945b092af01c214048ba47b58d5a14042a192810636037c39b87390fee1fc439587b5022a2ce403486c30baa2d8294ac97706224a528cecb67233a48763818b688eeb48743ba519d96ce4acc25e919ca47f050c91f92b8a33b150c2898b5302864b045b085d506ce46740ab87350ff61dcc9618b45258b1ab436552c38d9e0e3c576519d81ba03948ce8b64a583150c5a98143251b2b8c3e787f70e6e0d9c0ac51698fee1cdc0aa4d43819a077406544b9893e12ca1f0c4b907c2182a65ec68524352bbe06f854724091dae90487808ecf350c22887a90e391d062a48154897b1d9c09e86d5010232f43b5928d22d2260419080f925821d043fd87290e6a2bbc27984fb1702128c3498b790a9212f2960c13d25852bbe577811917020374953c50b23394a363b3876b197a45a4289813d06da4a9c9608693251a2e04263854702ae1cdc3fb874325870e240b152c18a264a9c1b692c110de2d32960d159256315245bc528d8d021a4c5c092158a8e4852912c5130d8d45a6383876a96731a4c912849f16c91dae3b38cbd01022d9c3818b6922d21dac1ce8b38a2d30c6c183897725622d123b5cb670e062da409e876b168a4ac44bb80f90a02058c8b4928ca5631ab428986c70d96411c2ea92b08ed704f48aa86a701fa1d143f8876b250e2ce265ed2b3258232f2388c0010f961c42960c70725654afe2c38574a57b03e408c51618946152c8b052bb80c6047225ec54b0dda12f41af80dd02ad4ae61cd9154a56f2d8c05084871bfd4ad62438b62a5674ab45b352b196c24abe23f8b62a55b1bfc5b552aba4121c7a8dac54902b91ee63ea87b88e4b1e2c39247a98ff61ea208fc1912369045608f84c702294a1e1cc92888ecf1d9c5418a7b8e0e29ea3b3c767250d4aa628f851702ad4a9e06e80e5233a2e02952c6f921611d9e95280810ece0c5459e826b25314a963838766a33b128c8ce529788f6150c2168d430e3a1c8c3fd87ed0f521f4c22784c30aa14a3e24f84f901ca1a142a384b49a8711c4066437f84d60dfc1dc4d1b8e0e32f63808b888ecf2d9c3b39229030a04341d292830a9e1bfc5b585130d5a0bfc18183431112020459c828b238209b48fd85af1a72346c1288d428ecf2d9c0408b45060e1d9c65e9296a517137427786c6997b153c0a58101197a05ea826c6ab0b861b0a823c5430d262d9424f84f5244a3ade2e08550997b2d14444928f208d1d9e0408b45060e1a9c0a5837706822ce40d28cbd0ece25da65ed2a50dfe2dac289810101022d1459c81a51112153c945816d05164a9c75b81b323f632f46a182531a353ade81f8eb704a64132953c081168a2ce40d283071112410c2d781b2a51704040408b4516720694444928aa54b02041368b38a44b1a04349922516c94a861f084b8a53b0614914529181be486a945c28b25214a1e943928b253a1c1c54152938dd64a4c363519d8d26467294ed2a1253a4a943838b88a54b1b54951c14b06b20d5c0c9928305464a8c08686ad06054a8e0488053236e47042b2801ea5430e9494ec70725394a7e27d8aeea53b02045a68b3d04d60c3494c529b8e0a2e1a94cc28b0142391a945d287010229ec5b5928b25324a6c18d8976a5371b540a5835906ae153c444888b020205ec048929b0d5a0a8c1818053236e007a94dc6d502960d642a7810102f602444448b450e66411e0408b3905160e64823529981020e941838b44a5271824303925ca5172d9c0a586d525160d649499283012204343568889042a15848e08302a52f25dc94acb390d4e0e640d28766a5274a4c5a25047834a09b48235293814239941cc8b38a51702041bb83a5168a2ce435381a50ece4a2c4bb52918a9e05cc7bc928f80a606c23b3c0fb0a020bbc3b387fb0e524a3606f8118a51702041d28b45167206942a788890a26040414580a104da388c65091fb03654a1e3809286a5130694177475b8fda1d6a943c6ff16cd4a160708156a457492408c472da4561cb2941c54f021a052c0bd528182860d9c93fc0df02ad49f627684eb05fd2bae347857485fb03942a3868524290bee17d84ef05f902060408aeaa4f7041493cc50d026549de294852b06ad48a62a79228a46714ac2919232a4eb05141759273866e49c63b4926f8fee1dd2936c49f07b2)) (q (ReplayFast.packedGroup 6 0x16dc287938b271a0d7c0ab814326b62d548eb840ca71b16ac37583c50b0e07b42f0538b87460dcc94191e107894e2636a837302960e841ac91a50dd5475e03180650102475c5aa53878bb612729c1c5f904294d46184921a8fef4d445058a0926de4e0c5048a070a7e250c9a286ad245a2804246806515c61f3c3e885bf0f36497c07187f6a70b4d94375538392864d145038a0913f603ec50180e30612121c08c926126b94e0615a8336a3c71f3c8f187d0a6ff038c9bec30902314dee37f8984a6f31bfc5c252bb864a4aea9bbd35d26eb121c9b9c6ff16f92d0637f8b40a6e3022c10a536f8dfe28329b6c6ff17154dae184829702324da61759367a4b21ca29b2c6630d894d8e243848d16d94d861ea853aa6bf0a241e25355873a4d529aec53f0aa14d6e5aa848d16b54d666d787cd15c502f61d18373250602f41e25357872e4d560548166a6a70e440b253518e0628229a7c31b01011efe3df879107b92d4e0558b5308a14d362ed86caa697147422053498156032a9a3c0ab02c14c7e0a2931ea68b4d144bf850117014d1627d84f513014ad603181aaa55b494492786e901d248762c883e896cf04f495c49ff827a058a258c54522e24b64258488ba56a0582444ce69059a38623dad21d13fe2d9c3da888911164cdc9565343820601ea758c0ab1d614d0630483e8a66f152c3499336a67f037409a533d820a04da99dc3f508bd4ce609e815696d701b408191e496cb10b43be43e780660f9a5b1c51326662d86277813293ff2dac5b08b6716ca14fc27a8b6308fe0f642a887cf0b7e12e407289fea66f144c436533581560592999c5132663175c365532fa46e1542996c2a50cfd4cae1ec8e8c885f10bc00050478ba615d25b5d21d13fe09ac5b38b650a7e13d48238b6b16c6121c2a887cf265316fc94753278202060a823c5d90f6a01d428886c5245a13ac8238469084d4c962438550a6471444916932189de04da98cc101026d3ade75b84b4a60b3adc25c52b78f9e154295ac4cf089d487690e8b66a50f0e340a2915496d31aa41544b538a3a05824bbc04d03f51ed65b392b5250e25dc4ff8b671b361f3c3cb92090f6a2d942a585430a022d8c8ba815d0a3a050c1af844116a618045a2c6d50ddd1ed65b38b45255a27fc4bb80e10a8606143da85d726321f446cd8469256d2d165b38b69260a25dc5b3850113fe03842a18b690922366c3e785bf09720f5c25a86810fa2497c3cd932112ee1ed43fa91d700b62d1407d8116a6432d84032840d0b6e4c62913c3d90a8a489c25c531f872a4b1a98ec03307d14c0e2499302881f175c36241ab835612d2206c40f081a12bc052531b8f421cea98cc97709f6487c96784b4a62f003c07553158f5a1d1a989d2af0a754c465348424a61f029c065530d8a9248243cb8155087b147421e530b8aea10c430e845e817b029c05e5309829605ea983c01501d51e66207879909614c163848b6aa6070fd42305301a09a4bfe95786eca5fb021c05152eb8dbe14ea971c7cd1b5e0582400d20302c11136400844ca5b31e843db52cb8a8a0f6496584b8a50f25dc06f89fea4870e540b152418b2a0fa28f1c5bf0f36497c3fbc4b5022e1a0426787f6a36f1804375432f865e1df23fdc54901c24a7c1ec87fa8e231c443df41aba432045a087c1ab021d468601c8599235d45e60f483009b37150c8ff4d938bb61b12534c4eb0d9520162a5924e8ff7486425c47f7a5d610323fac50f0bb6109427586c88fe70fd421047b58f6a27fa3f8c31125c51fbe014802d0975013e02784f087c3128c1f047ed8a8e490a3f5c10d14d11fa62a392408853153c21447e7893e45e23f2c6a7250d046e27d811a8fb70b5496c473383221cca3ecc19123c51f560c891a08f97071c6c947c9839e366a3c5c191236d084e0c78212834f061c0d3420d831208321eec3cd07b90f7e1e683de896b127c25a44b1893e12c23b2c78b0ec91e7e3ea879e8e7b1f5439e47c78fea1fba3c7c7f50f1d1e963fa87e68f431fb43d247558fda1d52391c7ed0e451d863f887608f2b1fdc3ca47978fee1e823bec7fb0f2d034e3fd80d28ee71fec3b947598ff61d62217c77d085d1c4e3be87128f8b1df43f547c38efa1f923c9c77d0f250fce3e583f28e331f2c38c47c18fd220123b8c7e90ee115563f985548e1f1fcc38745558fb215523dfc7db0aa914863e385208f3f1f2429047978f8614823cac7c50a41134e3df84d28e4f1f04269442f8f3e10ba1f9c79507e51c4e3cb83f281a71c9c06940018e26000297dc59f0353061c0d452f9869a4bde977856904224bd600a91d8a5e704040ba52a18a964a82978c513258947f62a791fca38f063c8e351d38322474a8e0c18f2381463e0c8918e8433064410c4da78b2e369a8cdc1932335460e0c89182a2df15348b743e587a20f921f5c3d107d519fe253867e86ab06441aa419f831a067a0cdc18d033506de0c781b68373063c0dc4211832208420dac18f036906ce0c781b28363063c0d844bf894612fa25dc4a3097510d61ea843487cf0f441f343e987a20fa2230c54d08c10ffe1e983fea5df064410942178322085a10ac1910429118e2a6846288bf153422f44658a9a1192233c54d08cd0abe0c982ae8557064c15542a983260aa28a6c19322994bb6082916682f3153c0bc41738a9e) (ReplayFast.packedGroup 6 0x10268b884b10f461e6c35b8408a523151c07d9290a71704f4963469f81fa1a7a9bec5690c154de6906876ca6ef01941b28d82a6db3bc415c8ee48d3f0e3434f524781fa491c8aa535b896a1e763ce82d8a69f495c72b53298716081483b52e58dfe2e8a92dd25b26524b9471753298436089c71a52e58442392292dce0d24b6382a845c21b0452089c84552b58442088c85e525b843a384a92bc21b1c8548c600192e4a44f00d48f1c597235d2a268f18a89073a0e4c54b4a8995120e545c651e387320e3c1cd8a8aa3af0e347d44e8389fe3a0a8b6c0f924ad3cfe03292e09d0713e428389c08b5316a42d384f096fb14fc25a4b6d938a140463f498592f64aba4bec6fd180525ee2c4938c9147164c8d7489f81f604623fbc3d909711fc61cd839d17251ede1ab918306a51e763dc87628ebb03ec3a9c297071e1a9c961927105d50a1e14387530eb909761fa8493084d02f627f917480d31ed43fb825d00d22e0c4bf9345170217ac540879d26f2150c356922d16de2b8c24680650f9e1f5c9048725250202f45ac479d969603ec2a180f524be1f442a8848716ed17ae0af817e885f0dcc9c740f581be4df2052c60d0cd501a63fb8547093e09743da934500d226044c180a506be0dcc4ba81430d9e03940ab87350e7248243be921f0f9e12e42a8843712f502969a2898101ea25cc2a380a50d02039425a85bf0f9e2b8c37f8979245e2612052d345014a260207ac54701ea0d7c1b9897502864b0c072832582ae043e39e877a81eb0294340854701ca12d42df87cf0aa2121c4bd40a58a8e1bac30086090c0e25ec05287cf24121e5c0508487088a11041ec851d085a25e40aa897d095e124c74b40a5901a202c2a886ff08fe26144bc850f25be413492d4085a46e4d72034d3450fee1ed48eb87f1010a01a434080a506be0dcc3f4814316b503be031811480d302140348b8901c2034c342831f1e8d02960428069171203840bf83a326be02041928063022a4ca4395406981c24d142a386ad245a2dc403486810d2212d406987bb0e7e4a045ad8373073e4d7c5bc83e501020f6418d8f3e80d31b142db85d7010201a45bc83d909721edc3dd879d0de60294205408581c24d142a3810f01de0214340939e81df0dcc37f854716be4a04904939c81a703d400380ee810b02141d1810f01c24d7c5be808100c648c49bb4085810a03e40878a7c810b043c070854702fe0e8c5b6808526be2df40408681256902161af83730dfe03842a3849f113e228c5af81430d9e4a043f487350e72482415b87730efa497c90f87cf01a60cec08b84b90aa202142f5805f00ba10dc23d842e96fb0f149af93990dd61994040832501422df42438cbd9d2a1be47414a7d8dfe2a1a087c0e10a8e1ab4916916d01ee03e465e8a7d07460bfc18d80810512175c9af810f0d8a0dcc8cd9191000e01e41004a7d94fa489c34084b50b7e4d3a65ec6ad01c2151c9ad83a305fe0c0c14a8cbd0d0212d43dd87650de60b6408a835f26be018c0404cbd87461ab491680e10a8e1b142eb938b197a02041af91e300c62d540a192c8a6b71ab491680e10a8e29f49138681096a1eec379873f022a4a040348a7901020dcc1cf935ea44f1b142db85d7010201a49138a7ea2db1ab4070854722da05fc1d1810d05fe0c6c04082890bae4d7c36283730d0246440d5805b04014d3e3e7855108fe29fa90dc6c50bae4d3a8b6c6ad245a03842a3929f24361cac92f868124121f4436286c70aa213740bf83a306064e2c65e835f02ae050c9ad4cbd8dd6198c1e247f181c2151c3f88b4d01f645b465e8b88a2db03ec18480e10a8e486c34086c50baa2dc43fd8b788fe31ed43f8916d16da0c245a85351890e45d28b6c0fb16a31bfc5a84b6da53e497c9cd47f181c2151c5b680fb23c61fc434084b50b7e1f3c2a8848716912db6070854723c61fc434084b5035616fc02d80630f9e02042a882890bae11a4243916d0cde19c40ff85af0bda224c90747f18d8a175c2ea8081168e018c3f8848716d9489e23f9226a3af1fdc9a2825d0f6a2e1c9b68b8726a22d3c2a3817f23ae4e842a85351a6da03ec070854723c62dcc9a886c50bb6020403187f12743121c5bd539f896a16fc9cec7cf26ed4e6e3e89376a7330f1432c86eaa3c70194571848d23c54e5e28785d508414e562d581b8a727001403c53918efa1cd28dbc681236d32f61898cbca6a31a049a8521782c6485c25a5389a412055a12ec25d0e062e0212ec25d0e061bf45c447338f260002206c0910e6509763fb8547268a18ac3da93890d5a05fc1d1810d23ae0c0c0d193911302038420684b50f621eec3ac873f04b94e462488550a71f0e7c1e253898a8e05fc3818981169a038407d935101c22d3431586810d8a16dc9c48b5b271e0c4404085db16e2123c032922716f14e3e0a180fb01c2151c3968118a7130dcc9c4938d8b0e1baa12ed28116b61b541b9814b25060f141ac80a704c6080c59e861104b91036070810d0d5a0e8c18185470c561a0436286c70b6e4e2c2878b5b16e24e340a1848f00ca0d7c0ab87390f36497c20651d78a8e1f3c90485bf23ae4e3c34080e509694e3e08686ad07460c0c2a386c50d8e4e2c2878975271a050c1af9220a3af1f4492f879b0f9e16fc904810d0d5a0e8c181854701c212d434086c50d8e))) (q (q (ReplayFast.packedGroup 6 0x52b637f8908a957312ca54c6ff189d529e3818b5ca94b07dc14654a3a93e2f3ca50c6fd1799527e37f870317a12cfe3818b3ea93b000c0da549184224bbc0029490999302bc30c8cc8a93732ac64d822d19655266045811e8f93061c3e454978ac20852a4ac191042e15ac00f4d01843634026aacd551a6e08a4680549380625042a48c559033d523e01983eca91b022c108548b8e0e2722a44c58d290f00c40cf432f875e0cba272c4e509ce13a426b8caca90b327c1118cb2a907328c6558227193552063838b308a07051496344098a0610226a8c58d03ea322e015819e990f321c67e8c8b03b63542a3fc5610c1551f62a7817ea8f728ac1c78a349a2f107403d4d078dfe2f62663ca430dfe291a65cc0ab197108362f3820c954b153c545839d07262a92660ca630dfe299a5d9cbaf0dfe2eca65dc5af036532160dd8cc1197607640eb8cc71a763212646c05303612a2e1c38a8a978715342a78a9301562f0a5d5c0ab17552a2e2a7837d07122a2a643cc8703c6075c6834c87991a07646434ced805201ea644d44b19da345c69981bf03ae3222676d44b037633d467e81c503ba33b469d8c869a2f06ec0de81d103a6345c69d8c8a991306eca258d151a7632226abc04d0369351602681b09a77013468cc5ab036933a637f89f294db0e741cc8a6c997f2be437f8afa848b33a468c8245197d346668c8d3a99d333246ab82431a890cbea3b8ce8865b0cb4197547989fa30c2a3bc54f030551d60da80130ae951ce00f81af060151c638389f29737153c5cd8395151951860209460997f096c12b8cbf289a345268cc2470482330ca268d18a8df16bc0da546d808206a2a35c54d0a9e02eaa34c54d0c49519e022825928c151961c7839514d9518e579839514d551862d081a6a8bf153432a86249513153c544545d8a9a516e2fc85af0c51516609e854302a9515e3e6935d89ea4d72a2ac70714e5514e2dd94518f861d42a27c5af238151362a6854f0122014c05f544b85d2354469981d519f9512628986ca9a7f0b1c165902c85d30ba469f81d919e90ba60e881df1a0d0b9e17484d105cd511e287851300f9511602c805308c1510e2f991d2882f105c8d55441a8823cbc1689004a8830aec15c8f008ebb0c243ae543f8cf20aaaa1ec02725f931866308c5d08e631b2a1dc2cb056a3fca805d43b05960ad4805543ba0360afc871543981b20bcc1554c57890a315aa1bc46f08ea316a62bc4790916315a630c46d08fe3182a1ac50b0a961a4c92754338c1a119a9a4c4712691023e06a808f003d50c626184cf0aa248dc0b1542f805a162c20d83e8a85b17cc2c9860aa7c3234c4769329117942262a583ec9b2f002400b809a9b1b16442ca86ea881311fc2044d8b9b1a07540e481e11b1536366c681db0386365a6c6d3e11b1941b6003809c9fdb3fb48449027043642ea7f6d06d043a089c7f6506d9ffa0884836542b8e1228b2592c9f5165e2cac592848701ca3adaa14ce0f1c62088472d54279cee088470c542581ae0abaa11c54b0d31508673d8e350446384aa0fce3f04423872a0ec005002a03b2a0dc1c303923fdaa0cc65523e905a60b4808f0169505e00c800b014550567398e87044a38daa09c12700ed50462c9819e8c0b19042bc8604a81f24cc487847512413ade27a8eb6a81b1af4731540b8e4a1f5a0bac17d02e9021627a8084a8130d9c3f6540791020a5c44254058cb2182aa01c97b0bbd50066f882211bd94ffe14b8b5ea7fb17e48f653fb852e39629fcd01322324fde9da8e64a7eb086c10f900521c64ed472c53f3811a452a6d5c54b0d2e36ac92753f1a18a0cc485253efa12e42a41989066a7db0c7c28380df257a4fae395920902a54fa68b98158a0773fc481d821f20054f9e8ca85f906aa14ea9f2c26920d54f8e14483c880db01c4036801ea7c3073c7ec53df9f6e0acc7b553dd83e2066a9edc5f925dd4f6607d93a18a024e827f2cfe527b2428410d900aa7b3087c1118ff2a0f300540794fe5a0f241941148fe4a7af02349ead3b701354f4e9e993d5201e0b3c77f53d5859a0b2c79c53d3a1ce3cbc16b9004a2030b3473050e1a7a6440435c90e0a7a71af435b90e6a7a3383c10d8e4485fb13e417e53cf8b2606729e6c02f01e505762a4815a82a7054c28c815ca797152c30486970dd14f2622893c78a2a154212ec5d904b94f163f185baa78719c422c866aa78300d425f42ed806a00e425d418b830e062c17651698e8615248b453bf8a0e04629dcd24f277249429dec14b02fd4eee928924f01ae4ee601b80ea8a5314a42958358886710cc00f4f85847e3e12226c39908994ede01780330975113630c83f1085a113437d53b58062228a9d9c08701713cfe2468f3e88130f641f8853f08114ec61d0814b06ad4ebe26e84ed08494eb61148feaa75715a434c53a985760baa9b6d3a926da0afc15d8f68a7533bb47d382d11ec94b5e96b8336820f051c0838174a74f0af417553a58a862ba28dbc2410df5272e38189ca8a3b13d42a384870aa245d43e7851d0f2e16fc22091b709691e7694780e506ce0a5c3ce53a38dfe30829d0c0df0a8648ae9159280a73f116424c539d885a11429cdc2671c914e6637e89c6a71b0dc4739469f8d3e4de494352718cfa0aaa923c0e109f604f492347a38c323ad2258d2712585) (ReplayFast.packedGroup 6 0x14c05a403b87c61fbc9db82ed007554ee14089e4aa7301d412e55378d624ba298ac0ab085a4c52a9ac281165d54ce3f78134aa630adc19b531582ce4c54a98517188e245c2a98c471089d54be24180d09b871c7406745dd9b86033213ec5870bb909c6a97827104fa2cf2a97cbcd04ca2e1aa96c38507022e52a95c3950712302aa94d11305a2407aa20d4412022436415f8f3aaa4f06e41fc85af08cd54968fd81b68d6715942b786b320e1471e0fc91c7040136b62b283d30ad60f546d65523810e547aa90c1050605547e02480b4aa3b0c0c17d86af23b1546e7a782cb20655466033896aaa2f36341f25515806a067aa89c035114552ce10286032965544604380b4aa1f035c8ec550d8abe15b4305408d9a02023202bc1b500ae0bfa9bec55b26f9542e8ca853a888b17cc10b443f887e14542225509872a0e6c5ec5507a14e0aec84b550589b61374180550389b6137417f5501809201daa7fd4ff1f79521e2cb9486a9ff3bdc0898d86a24342bc8908639224908c61028230a91f1654a4742f585663cd2179c2f505e613c2a7ec4d70a7553ee2c78591097d148690f8520a9f3165c0cf53c5872a0e745d152bb8e8a497c95d51818a9a0fd48c043f387e64f124bbc977040153de1c88502a9eb136c8cf54f385122bc24bbc97700f153c60548267019953be46b88db003d53b6026807aa9d7118c23383f509394eae2ac93aaa9d302a40b254e786ca5396102833887c314241f051498006001405a50d7885a02ac0b09315089d41be7ff92b520dd434e10b8559235d41c61e984a509e140ee81d90710452086c84a5071a1ae088c8385093a1a6452410f9092a9c7395c2578dda96c3136c5b054e1a79e06742cb86e8a9bf379c6eb82291bb553760c9818f0601536e8ec8300a9b30124013807aa9af127c2a28794a8eb20f441f801e905b20b4415801e90a3213c428801e8263040c03781308fef15143fb5437831e51d2991c54902b103d607d80f4a577141c95d52cb80ea4c8a5cdc4f725952a965528b9a98c3315c630541388f250da9abc02928253ade29f8eb69a7f0b3c69f52b584364ad25b6ce8316d94ce607e93568e27150c99c43cf879e1c4a1f9c3cf07e5046e184811a866b165419a54198b4a50620bac10102e953560459196a7bb00ac9ee5305812208428c9c19323254a8627a853f26092b7e0808ade8867142495043fb88ca118c1fd843295bf05f456f518189464602a69c14b02e553461c683911151450e09184f0a283450486386332285533e9e98f4705663c2a6d6c62308cd36760f8819e9b1714e437747cb9b1636b43e58fe103a63672a66c3d107a614442125427a84e38eaa65c2890bae07faa64c06325c1531e14483caa98b0654a10822d283d530e15994c1a97e42041149066a97f086c11190aea2b714441e883d30bb2456a3f9c5470fe54cd61ca93349da742dc7698239210d242e2349397121611b423f890c92172454239890aa95b1c1ca5654bd9c8e39b410f8e329b5b362c6d68ffd0382412a9cbc3d107a64e5aa5dc1f3291114f6381853ca973144c25283d3277b1ab408284f0a42f040491e515986ce050c0ab511b9b3645cc94050f981c6037c41f4085810a058a3f9c0e5027a485a29ec5750a7a446a3f4c36d21f114f62ba87f30dfa24ec00e9159103614f447691d90fd2234c14b8309277a52de1e89434a77b206c005801d125203c40718f2e8fd315d43f9801d0a7a476447686fd12764564356881b07a2002c00e9435125203c427d884306ce050c9de87e9077a1a0417f84dd0d8d4ef6071836702863cc479d82b728f914f62ba86fd12761fcc8ac881b075e18ac1e8800b07aa129400e943506e624a407884fb01c646bca5a93bd0a7a210c30586eb0d0212d43dd873f00d24f861b88152a77b1b549de853aa2b30f4400584a5003a0f4c0be884310ce04f49f088ed286a24a407980e5296e234c5b3874324124562a5bc3730a261ab408291af09e252d66688cdb058a33629f0c17d10ce210c09e851307a2002c252801d07a60ca41b391d9286a24a407980e50a8e055c39a8daf250e234c356810509e20bfc1de8cdaa77f143c9a651598e82246a3f9c5750fe6446e3828900a1f303942a39158a06307cc36247f3a77e15d437e893b0016007400c8013235e52d447691d9296e0eec87c90310fe6234c14b949527c222723f9c3d507a60bec35682ff09ba1b2c30791e10fe543e63158622a06323b48188393117940c688d9031056643e2a5bc01d23b2002c8d7862b117a188c30894b72972407415c9110a9730acc158902aa96b0dcc1e3862b003a004c1cf88bd0c4606e446982ab0c2252d4a5bd00d21ca0b1487654b58c5622f43118611296a0ac415c901ca96b4444170905ea77f15d41e586fd12764efc45e54b384d241ba9dfc3d10016007400c8013286a0dcc4948843292a227407988ed040a09a40728f128fe7119c49044b791ee0f6447e432386464efa1f5c4930fe50cd625b83ea86670cd428f8332a08f172c823547d89f61fa26aac54d0a9e2a0c5bf80af167934de04893829a4b049ca3e4d1da9063424a4c8d019a3a3404692822719e1340610e8d009a3b34dc67a82211a393506001809f801a027a684cd551a12089c1168d409a1333d41158d08806700cc2c883eca963120c61954af9202)) (q (ReplayFast.packedGroup 6 0x1d0c93793808f33120c1ec8798ac53151c91056278a264d32b12c16d017555e63b887e08af7008c2bd8405095e0f7cabc85bcac470d0c8ec56218482186ab0fc6ad05fd587690892ed005203cab0dc39f06e658660bf83c6ac2f0a248e055efabde05e2b0ac0f30269584e30e8496ac23003c8cd560f890a1542a72c14306d25392915c0590369169e37686c50d8e169c957517b820601bc8bd515581be0c5c91544bd860a12f48aa47ef8fde555aafec5870d891efe1e687beaadb02846fb551986c655b2a7dd4fb097e4944284931ca3eb16ac8e04fd79fae3bc47e382cf1f693f5e7eb8eef05923be27ebc2c705aa3efa58ecfd700c62c727ebd51913693f4621d840307b9320e64186fd2bf93e8633191f49f0b3f447d08f851d693f467e8824704b23de27e8cead04823aa27e7cfcf0c76191c7eb4fcf9fa218bc7e7560d813602240b950ef801a001403d502da05a43bcb0682d305723ce2816d60f2c2240b41619006ac230aec16a900eac1f3bfc78182bd1e1558368778f3105823d2a877c2d705a20afc8775421801a001403b541fa842507c1128e0aac170e24902489f861e227a922c541248958261928aecac0f01249d956059dde477c7d25603874604340ba817d028e57b4a8e84db23820bfc2b191d8aae71ea46d7813d2ae54d0e0999343025d010e021806aac03143c24e55ff8862119aafdc00f002a02e2641d5fb0e0a1c1c64155fd8e021bfc62855fb988e314a098c003001e03cc09855f995b61bf456c55f781aa0542afac6fd12654c6e29f85410a862942400c13d10025162220c4412636056aaf9d5f116661c0c59855f18dfe1bf4597475b827a0e743ad540ba8160332ae7c20103f601340dc55c7ab8e573aaf7c5132bdb04dc09980490052023aaf5c58d033d57a60be83c8abcf12a425180f2a5d71b9c97555e58cf20aa2575c54b27962bac37455e38af2167c20386430b7557862be87c907ba1e3c3a755dfa51e03943dd873f02a5572e00280b8ab93572cae4403b8a1200eaaeecb41167917ee2fd8216a1cf577480790ef058a439aaeed5dd205a0acc88955dd85620ae480f55db873e56b283ac365040a41d2ac6c18d2b1a46baaecc19706ca3da22cac197060e3d9a016c02d0b2a1a4c1f653fb85524feaac0c6ab0d5215d49079580abaf00340da55d5805646baae9c045047e069aae8cff5203207247ed55cf9ec63d9c0ef8f70ab9b3c04161901eab97572cae682271cf5573672995cb845a08a472455c99c3a38341158e12ab8f571c0ea81d11f75571e7ce81d91f313db67ba8ee5095e3db2ae2c3af0632455a177c6a705dd570e2fd92eeab83037c90255bf820205f48bd488b8f5236bc44555bd8a822d923b3c42d08e202b43b355bb81aa03aa9e3c48d278d56e6243932f267156deabf87ad0a331f3428c55b5868208428edc007000a0d0c8ed8216ab6710141ee557daafa30cc2478c50ab633cec7a382d31e0156be2a586930f6556b6289810525da484435692f110de46f40fb8d3b060150260a19408ab5717f410a55a981c245b23f5c17d020a45ec03987eaab4f07ac1e4405785f6158c3578056ab4b038490255a38e063132a6ec70317c94f26463932d820a1ab4a6e51cd860a0ee28e5c5d525e114660b38165098e14625a9c7a91b5e2d4a3d6c74727921eb4261845296fb13d45be4aa58d5e4cb23fbc4f70fed04c6288813095172a2c55242f185e20d348e591cd042d4f5e25193d6a55b152c956444d8d4e11323ccc4f70f311fee27d87fa835713ec0d5519fa33e1b2aa64c31b29914cd61ca8145015611ec99a9431089d565e27e9596a7030d949c05597891a02acacb55a18a161a4c4374a6989b229a2acfd31f16bd2f1605580a9178956761ac83032b3716bc8fc559988f6515eabf94568f5f02ac3d78450ab2f0fc422755958b9a1b22abfc47b2afd564e0718eb6ab231754362558f8d561b2aac6c00b0ae92c760328b1cab17163438a46f1a44e544c3785589867e0c0a572c2a305fd0476572811cab0f016c3fa4c478e063152617cc2f188e30d2617c48b185d561603183110239560e009801907a602d423055818b9a1b12abfc7a91b5e02ac973c16702ca133c97353af80ea4eba2e7c31f061626522e2c5cf0b894ebe28893af026917162e28574a6c312949b0557d891a124461a557b84f60a0404055798f1e1f7a5a9c0ab16a6133c2295353828a4d4a9e3c065019d113e3a38daf0f5a1f349e3844eaaef510c1ac475b82ca097c3ad8746aaeb11ec2a085510f9a36bc3d49572a64b150499245198a321542ab9c42d111702ac44553c98e8e36bc3d687cd27914d4e0549352aae31bbc37686090d31311e2458c46985f11e461743f987f213c2ab7c37102b94c8626d9320aadb0da43da556b81c212d2ab4c009003603aaab3c3692645559692884bf0a1246aa623c473188d558e00395618ab64762aafc6ff1629557606b955b806a03caaacc3d912350cd601b83348f8b1f143a85557897649049285555806a066a3d1c0bf0c5202bc3d155538a2203a401d55518d1e4cb2aa7c1c728c155360c9819106a5552e01a94f8a51303f41cb9288aa9316442c7924e8f5f1ebc3a5816086ab17cc1aa554788fe30c2aa2c049003d550e3b58158aa8304f490a45dd8bba0592a9fc3a905fd54f60a2933487c7) (q (ReplayFast.packedGroup 6 0x235c4ce8a2f1806150c2808d9b0f9e1e5c90483b12a62054c300835f168a28bc46b899d1806366c3e785010a8601742df956b0a962ffa1d8c8d7133a037c517405d945e235c4ce868100ba2a8409e8323076201945f68c030a86366c3e792090e6605545ff80dd0a12152c92843b1945e2fcc2a4832300ba2a8409e88d7133a03e4601817f1b364b843e687cf0fae36bc9048725258e0564068837706be0ec413183c317c9235690487338a8e03840aa405d80ba0c8ea748c0280bb300c5f98a2f11ae267402e8bff26ba1f3c90480e100bf054c1af851c80bb0c8c0538c0329d2235c4ce8501095628bc46c88d51b361f3c3eb872517e6032c02f806500ba037c3cb92090a8654c498687410b020f7c09f81410e652e5e30c86fa960715248b847f58a8e127c0a192c10d9e4e42191cc03172e2ffc3fa8c0329d250cc5ed8a2f11ae267407085430a0215443e8925f0f9e16fc5f2818529a603dc277929f06460c8460391d516051fd6a748bff28662f6c51788d7133a038495083d70a8614042a887d124be1a041d0930901ee4a7c08b805b00ca018c5f68b030fea1ae46035433945e235c4ce80e10a8614042a895ed0f9d2e5e60194e9172e2f6c5f98fcd945e235c4ce85430a0215443e7920902861d0406e92a72c812e5e5cb8be51f9a300a8bdc54b0a753f3637f95af180d235e5cb88d697f736bc4ff4b978e0e300a1f3c40107b2120c6ff83e71f99236e39e815891af300c067c0cf17ca235c9048a2f0a86591c0ac88db06ce2f6a46dca2f0a86236c5f68b9715c5236eb2094e92c76235c51785432c8e236c5ff849f2c922f6c367879508562fec550810102fa56fc0b9917b247a00a40a3814929dd2fee3678a2f0a8653a42a887cd0ff236bc1ca933513fe2fec26883f528661beab24ca2f0a8615445cbc7cd1b5e591c56f8aa1172e59160549644ac77235c27f84f5180e2ffca7488db945e50d49538bf307ae037498648d7945e150c3a187cf11ae2a8437f8c0729d2154451784c709ea27fc5ff83952b5e2f6a46bc7cf020205f40b98147029228bc2a188d711b62b8c37f8bed180e144491e813722f600a400f40cf945e150c5f29647014e2e5cb1d87430e3e1f3c5718bed2c8a2a84adf805b00ea2c0c13694e9019d59161ce8164ac77482437f8c07145e150cb23963b17fe4a9cad780dd17b60d9c0ab563ba412591c053964506ee5924b1d8aa0ac9328bc2a1810102fa2b7c5ed95ed01ba48f4b2055edabda28bab23ca2f027a050c5508adf17b559165179645027604f40ba8aa0ac8b2e5c0539645078e05f4550839d2c7758ec0b25645945e0d7cb145643805604bab20c6ff180d58fe9a98487265d58f627a87ecac7736bc3e6935d29d3121c5f94385870a53a28eac117096a019434091d517d958e628785e0ac6f4f1c13183caa5bb143c96e56358726186436786faabdb48248ac475b87260e74537410381521d6a047c08f020657b2b17c193031e0beaad9c57d2b65069e0d394510b7158b623f935caa634d2c8ba4a7d92b2273c53c8a8294f746542f991eb042d29e653d83af01be150c280811114fa1bfc1bb8a872c5a29e40a1928106ce1cd439c877324be03d453b95a11502034c03486cf0fda54c4777562d875e04441cf95af14ee034c03483091ddd29f653e962d2c5e5684ad78a770eba29e2b17c3af01be150c08880d300d23bbc184831b14ee02041448a850922446cb0d8a78ac5b0ebc088962d00d20f22b16c3c50dfe2a1c349850b10de29dc3ae837314f156c61599104aadb129c8ec552983ee04ba676c04d19d952860808172a703024c05c404f8206013a9bbc33104920b945c64455a2fe115421a52b58d5a4cca8f3c5e10bbe1ab48f34fe99fd2422c95a90689fd33fdc814821f1fd136e627d80f9027a0394ae0916d05921fca2d3c50b0a96169a6c7cb3d1b722e8c1cf8b9507422a449bb8bcf1b1e1a4c5e38a1d027a0dc45b392032c5136e69bb8bcf1b1e0eec1df837729422e541d195db152226340a286cf167a36e47da85030e8649bc19b93810566489c7b454a1a6ee2f3c6c7829706520b7c34582a90d262f1c36783bb06ee2cf41b290d92702037450e81430a8e58229bbd4a1077e55b2889c1d703963f7279dd059037e40923edd5b10fb654a26c7c3bb077e363cb168bcf07760efcb179635131a0c7c3758b3d2c56544c9bb90e122260b0c79d56358dd6544c9ee812eac5f0eec873962f057a0b24b19c2d3200958b6b168b3cac630af48734d8f9b1e3f5ab17c3bb200e58bab16c6c507764ddcb15962d2c5e58c46c79007ac660adc1669006ac67404416090d8ac630eec9c08f3aac5f0eecb168f4b21ce363e6c795d4ac5b34fc3ed9112ac5707cc8d34d8f967a363c9bbc3711439363e6c79377179e528618e8af9051252829bbc3bb077e3ed26dcc3691439363e33c867b0d8e143c5db9225131a1b142ad8db91b1e07cc0ce4db987760efc18d830915f22e540fb839f167a4ddc5d14d8f8cf619e49008bc7244a263407186c70a1e2edc1dd95b101ae03c401480651b72363c1698db4abab035c8a6839f23b103fe097921116c248f4a24922501fe1624a1f95d528814e061df9381131a04bc9088b61172a512418381f715f14e061dd83bf06ee0c245ca83a3073e2cf45488ba306ca1b3c0a2931f1de2) (ReplayFast.packedGroup 6 0x2d3e5a88b4c94fb4b0c0a183670f931dec39e96288f334dec4c047938a8a1e623c8d3cf237e1baa3c6c981167a03e495d93548ecf121c88d47218dfe2a0a38dc06325911c5e4c184d389a62d3a387c6a701fa0e041b086cf052e49d235dc6e30cd51a8e37f8b5e8d4326045a68a090eba2d6a34fc9811412141c2cc469d8dfe226a2dec5bd17121c0c5c545bd8dfa1bfc5c3459981be29f42c1c13d22d9160607180df140d15ee2a085508aab09bc30c876689a72d743ae8a0a895b1524ae044a18bde1ba221cc0dd01c64a9c5c0440188e64d721f9cb4d15061a7c5ad43df8bda50121eecbb100d71c1c5e64021a9a6008438740438b3e0734022824b034d008601091a1014237f2011c113004601aa010d4d30e1e010c02d80210b02100410f83dd1f3a380401891e307be1c542ad91c303ca0fcc7dd8faf056e3f521f9c0d7229a543c075833f264254821efc03123c63f547dd82cf1de90f7630091cf2c562fb2021c0210802087c02183dd1afe358ca5d8d8487bb35440508e00854314349274021a9a60084387403f96c25122010c021080a18045ff93dd0142358a010c401043e534c010803f1ec6470c6f9403f804216042008043007e470c0cd93dd033a000c6b18557036a37bc0c4c1cf0b3100fe8e18189007e37ea0c4c24904a2093c6f78e05289e371201fc3bb0515008620094d3007e0084012870f03121a742cf81bb0b0607c48f18d8107e636248c486bb25cd06260dd8583043e3d8c6bf91e303ce12847d18f791f321aec2cf92e7231100fe200821f29a600fc2cf81891ec637cc7bc803103ce478c7cc8fa3059e0adc8d68eeb1f2e156c06b914d05ee03cc075850d026d062601f859f29a6134c02181e51efa37bc01891e31f0e0b3c15b91ad1dce3dec2ad80d7229a03cc075850d2679010ea69870e807f06ec2c18401043e534c21c803f1ec637cc250803107e6478c7cc8fa30d7615ec2de91d51dd500fe21c82a1007e07946f783131d5100fea69843905421a740dd85830802179c10f8189278200fc1ee87910fc61af42de403f9bda3a9c0438ce10b060f3421d8603229616ec77287dd0fbe1f8c08985550f1e1c6402183df00d6033435084ad007e1ef438e4439837610e420094d323123e2435181e50e1f02846f646a3814237ba34ec4d31af607946bc44d383d607c47af44398b061d3c9a68750854306ec15085990802087ca69843889433d8c6f98ead00564bf2150c1bb0802179c10f818929a6081c125824d04920a8421cc3f3180607c46f6943d1d4d0fce6bc8d631ae60c4e01892fc8543160c1e6804105421f743ef87e30e9a15543c7871928da12847e895b307be01ac07d86a30c0610e427d80cd0e3a1c8c3d4845107e6134a150c0410b060f342de85bb2bc6180cad987bf0f1a1e4c34e874d0e1e1c6ca36806b01f60a8418980cd05d6498c39045818802087c11294d30c024c449a48f9b006216040dd81f103e607946c18fc31efe166412592fd1d5d16662cf8405004a160caf087c90c06514a2c0c60129a6160498844019f16534c7b0860108021c5c7ca819b006a0b3c7744581a3864d22200c1bb0b323e3c2c185810802534c7b086011f121c5cb1593dd03ca3e547c88d7d1eee1aec2cf85bd0af637c43ef8ee9006247127c4c60117fd1666a6991a11ec11606a698f6128a21804a698f61286616047c481bb03e63e442bc81e51eee167c6be84051f161c5c7ca85990d7600d42de8df123ab1f7c8e2c78f29d13e26a698f612aaa534c7b091bf25c106a6020859f039e06a22ccd2c71dd11606a698f610c022fb4018819b29a63d843008bed00623e248f18f950b0250cc6be81bb238a1c542c685991f223e3c202864529d21e443f191d50aa553a6012840507be12ac079801522954716a698f61286635f477491c528a346ac7c751c5804606eca698f610c022fb401891c50f261c6c7c5811328a210147c891cf8b1a46b28e2c02329a63d843008bed0062478c7ca8581239e10148e28f90a867534c7b08601005635447c8857929d23e245f6864523c63e54a7781bb03ce3ddc7c5859f0d7616e43ee874d2ba650caa77c02b033553a6a6993dd1ec1534e11180a11be1278e0f689e2a8a301ac01e9433a5fa3aaa9e0cf6704463e2a38bd1bf244e165c8f191ad004200e401581bb1baa2fb47018dfd1ac658ac0f285831c0237bc6fb84050b3e0104089806b0e2e1c6c9a6c78f0f860f7430185baa69337e46f882251c054c467b08f73044a3da28f8c66323e14c362cf81a69b3b00ac6ce42ad868a0ab2973d4510b794b867748f95258f0b3c7c551d58d763e2a8b8d1711f7e1af47ea51718d721adc7dd4c078142300c6038bff22e21b8c70351718142300c7e68bff0b261c546ea82cf1bed3f366f8821b1bd9301e6fc821d1be1300e0508df297ff02845f64bf3868e19f48ec4bed9be6380c10f8df097cb1ff43a1839d26aa591430884d10a3e1bea3d5c7ab0e864b9a5edc50f26212a8628786ad269928be8f086c4933b014c05c445380724f021f8c3f108ee114a1b7cd311a5a0b84689426586de09941dc48d981c212e246bc54b254e1a4ca1a86e9006e4872191c39329c90176191805c8787151cab543b1aae61c749a4405d97e6017446b899d145e300c2a185011b361f3c2df956b17fe0ec47e68bda8763))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5e5ad811b0e2e28240be814315064d4c3a1920906ce4c8c5bc471796b61c5c3904731860207bc69d4721950628240a2811b26a61d0c90483672c522e0493d80dd0d991c5e08d8105113a226c1d183c902f256b42de82892c051b363a08b788d470374064805b00ce45f45b846a1820a0c041cf91bc8d3f19e48a645eb9f0207647af45c381523aa228cc0ab2b2e55fc28c45998d56170c3654581820a0c0c1df95da8a0713bc8ae80750d9a45f21cbc2892666103c2eb86ab244e573a08dc11b0f6a346c0d59345072e26045c08705170e282413580e1081e1a041e180d30f760c5c1b694091dde1d949488b5b03020b645a682950d5a4b4a1cbc11b0e0e1ed2188c1851ddd06ae3838d1b286a0f4444d886d2535046e1d781ab023601a4251854b06221b541b995af0dde16f43cc86070b02577421c8503072e2e24184869e8b03153c1d0814b0a760d6404b82148a070ebc08d8069062256bc0d5879906122d042808439072e140a21cc721150d0c461d7811b00d206ac18884a108721e62250c54b094650d434992a70d8a48041e8858b006e55a427386ab0d5256ec2ba92af09410c460d582df0d41046e0d582df02360dcc350811b06e60d7c0d58311101a202c3cc8983128625d4436814325861f244bf44d386124f62188c11b06e606ac21c830906e60d7c18883bb1f6e0e641c78b3686230b7c38184d307920ddc18844398dfe22843ae8b5e86230c4406e92a70b010c461888887110a21b40698eee86231a9c07d82970eba1b3c17589f9104a208c3b4926310da49bc3ff80d306661bec11d8f20823706ac16f83c70b32046c18889830e060c2438b83772b5e0e845c18a85248e282a188c11b0b320f1c0d58b87167a260421c830901f61a9c1bb861106220bac14b8b5b2b5e0e845c08a831b122822188c98106ee1db493187310ffe1bec3678b5b2b5e0e849a292bd1505046e2cc83c7079606ac144938501021e4434985eb13022cf45c080fb0622018c08d87e48bd71a0404082df0bd625c435381a5060e33844ac83a12bca25d4a208297246206c482745eb810217ac59d91850a7e4b422f5c08100c602040d2831105be17aa08dd367023516661e383cb03560b7c2de87990512020418885991682018c0d285ea8b330b7c5c4859915060e8435045eb9b0235147be41ab8d46220c4408b4f0bd61c0c02e886d16960ebc03489730a0206ac53b8d7d14f20dcc4fd80d316863e64a044a7987960f1ca639385074202043c895e5063620067d2915f1f691a8e2f581ab0d4629e44e746a3875e0e8c08686a300d23e5c08383c902f254748f080530f1a06d414485bd2c3e466c362478d8ac61ac43b3d1d905fd1a8e2a595a110021e6445086a32b42150c3b393728bd706ac5a68a830bd6152c3c6880116b60e4c59e480187461b549418373029655dc377478d930217acad08b89063e16f450480df07463cf47db878d078a10bc854835f16b6050c40080c11d9a3994043914a900328244c080df25624b223c6ca091302037c1d18f3d07820a24883808106ce018c5ad8db7250600a4a8045eb9412260406f83a3075e01a40698f9716b62cf41c98ef2835706ac5a68a09075e17acad0806913022e047cb8b5b072a0d9c57745eb9302057c5c485eb06e62d6c18f83950d3d17ae5c485bd0b3217ac1e5459985121e3404041ab83562002281c599114106ae0d585030dfe2dcc3cc8b8506be0dcc9b78b5f0a860e54ae04b8583561bfc2818b73170a152c3cc8b41073a3d8c5af842f0daa0e7c14486ef26e60204332831b090e44527b1c799263e1d0c904936f0a864a025b9c3af2b4248bc034897f16de3e5c5ac8145263e1d0c3a392090e462dcc59d80a92c6d2dce1af8a070a8649fa281c5bd2b421c0c5c141ab875e12ac0348f97035616f4a5389830a060d7c29f8703072a3d8a4c1c7031305140e1e383771f2e529c0a280f90a0602143a185bf1f1e1a04437850f0e062dcc23f8b7a9f1f14fc27a956b12f31c0c50541ab875e12ac0348f970a7e13d40d5879912f20f2c5a08f8f0d021a8c29f84f529ee1d0c2df956b11413e3e375866326e645c4b1f8b5e92f30ebc25580690a7e0d7c9b780d31f1e04f40ab8eef28fa1cd435c8daf2b3d06ae1d784ab00d23e5c0d5835f01a625e47c78f9d16fa3e663408f989f3b1ec43dd8daf0e7e1c4c98f89fc9f33486c77749798956034c27a897512861b3c0a283952c520394a0487351dde0adc3b99164835748bc1d784ab00d23e5c29f83cb298e4e140408681035625c44ba897926b24d4a0d5c53f01f2018c07181aa9f2f0dcc1cf83c690032d3c440888312e61c0c07c805d10da2d2c59a89fb01c202a4400486d8a96142c349886c94f329e44ac479d8d0a0c2c3ce4f9581c60c24b024f91862e3bba7c7c4ab0b013e2e1848fa49f131504adc4f87867e0dd27bdc30f01f63de69609249253d3dde01295b284e709cc2ee4f63ab4a282a7b0d05503aa410a774d1131b313ab60b087cd1d4f131c2a84dc5a08a3b0412590689b1304f427d95a89b0b09ac5044d7fa6821ba26bec0dd01c64a9c5a54d7b8a0203d26bcc5011ae703ecac24d63a86a1a4c2a58d8d260133869449379267112c65af93ff0961300e93982e697ff1bfc45248a1a6de282234ec69d114112c625882e6971718345aec4932675) (ReplayFast.packedGroup 6 0x1bfc50e47b78dfe2e623d7c6ff14411e6637f8bca8f27487c25a4775931a1db63ae8a1c8ed336440e38fdc8ecb402c7a147218f6e08542b482aa8deb07e49ca82008de306fc85646cd8d5a4cc2351c0fb052e48e234ec6af054a0bfa1d8c471076117769ef8fa88b7b02840698dd48b0304f43f644c98a9204f4216847121ae4d1c3d784c90e861bd43ca45058a0a2b9a1dac54701c20e24b0583b51b11107617691e286b7151c94242739b120ed4577411b861e4a42081c3d91d01023e09e80a904e50046047841d00220d6c08d85bd244a1ab42a181030e0e1c0c3da8b8300ba56bc95394a701ba0c961b38143064a4b0a135c8891d2d040e255808f083a00441ad811b0b7a489435687070e061ed402e8a7d294e2b7c0814011883a16f41ad840f04d6020408d92250d521ab42898581002217741e89435113100462c0841d0b7a0d6c207826b01021b142ea811b244a1ab400881930012225c446888100f656bc0338307280e36c22eec86d25262d2c1b9830701424fec5ac45818b02023c20e85bd06b6103c13586c50baa046c91286ad0a264d743e687730bba223c4468b4725264b0c1b98b548bbb023c20e935d0f9a1dcc07292a10b7a0d6c207826b02364894356851307b2224c5a4889125864a4c1b98b568b7b0d6c3498681083a023c08d87070e061ed42de8b8309ea0394a048b7d1d6e529c3d8848715be36bc53f813d2c8a2cfa2dec08f083a0d6c349811b0e0e1ed42de869d16b22b7c5408b77167604f40d5839d01522d2c21782630b02177234ec69306ce050c34e932316ed1a762a1873524121dcc3e792c315c62d2c9178b6e8b7b023c20e868101ca3adc2c0c46906b6023c08d802d26c512c609e87132406058a21cc4f52811107620e811b06b6144c047882510461c1c43687b5140e10e42079293244a1b14437808106e61aa42e685d513f60aa44fe8a0107ca0a5c1838a0307b2437221cc08f083a20941ad882310da281c29f84f50e0e1ed408d85130b321a4490792af0c0e10e4258837315be1bbc4e78a0313f2148c29295b9277a27ea258c439083a0d6c08d85130b322094411920f0c0e1a4495789fd0962187421885ff260a57fa258c08f083a20941ad882310da281c29f84f50e0e1ed408d8513140a4cd44e7810102fa48f409b802901e60354afd8172887310741ad811b104a208c340886d140e13aca24922d266616dc500808100ce1e4c501441d92f2023a016c513245a175427586c5084200b4213435b86b64dd4047435b811e0d6c9b943f38aa245cc991435b811e346c3da835b11420dcc1af854117fe1a7408d86ff16be050c9918735241236bc3b987cf25862b8c2a88b5116ea131c3f5924308710d6e68d87b5011e16f408d86ff06b60f1c1e5837705122d0404083f3169e1a9c0d2830719c22a1c56f84b111410fce0478d1b0f6a0d6c1e58b4104c60f1c37f8541023604147cb83a316be10e40a280a92c8a58fc3a384f30e46481c09b435b811e1bfc68d87b5023605f44508439027a06ac5a88b41073a02a4b2285dd0e86098c904842f26460d9c5af41ab827a1a9c5b380fd07361d0c3a2920924c6516499182bb058e0baa081c0cf14162e0c542839b01fa04f45bd8487010903fe20e849c811f06ac08d83f30b7a28242c08b4d011e05f4541813d16ce1d0c904926f25862d6cad78b8101ca1b32047c1ab0b022d340478377071e0f1c1b98b5a811f06ac08d83f30b7a28242898b870b022d3444e889b01fe0dcc5ad82970e2e183431e862f0c1e2dfc2a6810323be0d6c37186e7244a1b1427084eb0d561aa499085870aea00a42f7808f2bfd0d6e85083bb21ed040e1f98b870b022d340d5811b0b7a282407f837316b61c5c3178297254e2d845c0922501ca57943718f3481ff0fcc2de81ab0b02046c1e380ff0d462d8491e92250d1650e207fc1ab0796098c08d83f30b7a28245c38581169a03fc59e86110e2e2d6c36a8adf2b5e2a0c5c0813d17ca040c90482032c520d6c15882c50a563d9437880e51dd91c5e35386cf25861dd437d40ff83561c5c08d83f30b7a28242c08b4d0d4e03fc3908b5b052e0d9c86c472195be2a0c07e82eb1f6a0af415c8fbf244e3d9a38bc1ab023628242c08b4d0ed21db4937920d25862d6c56f8b6715051a8eaea869f0d5248921f9c581169a06ac08d83f315be2a0c07e8b3d073a2de438b8b890d4e28245b3813d0d461d0c3a2920924c64c8c18593a887e71c5c5c4858107e628240d5811b02fa2cf408085810e2e2e245a68b5b071e1b3c353830b052e4b0c3bb926f243e498c3fe928f05ce1bec5c081a50482143404081330512477c84b4717835616045a6889d1136046c4368a09170203943518a7d16b51a8e56f8a8316f204f48b48b66835716045a6889d1136046c3da8d1b03561c141c18b81170e3614999840f0bae138427386a92b021b4c303830514120db407287e915061a8c1d3814b0e2e1b945bc85032a2e2dc41ec91088e2f139c270917f0a7619a42188503092d1a8e36991071e7a0dd4372914d029604e609c835c8b032cf408d81050e2e1c842178adf150628241ce80a9027a05943a1874724121c8c35185bd051a1ab497881ed0b011a8e56f8a83027a098c1448b7901021a8c3a047218e42046a38bc11b0e2e1c863da8d1b0e0a4bc45c385d71b09)) (q (ReplayFast.packedGroup 6 0x133408b832911f1242e2b5856f0ae615942ae80ce91f315ac2b785730aca157447c80cf8a7a033a47cc56f003a159400981050d5a06d4a6d485fa65e27fa3b3c1050d5a1d9a3cfc2cb1f490c861e883208ea71d4c421854711c91d4e2a1853f119d10060a28143103d045e08b84010e0e170c3a988e50d9e10b40a294d70e8654f23a9c7071235133629e8932822f1c1c08b85c310361b3c2a794b911a6210c0a1891b085a152496183050ef61d4c266879e88031c1c4334321a86a218a08bc8f90a9e045c07b84c701f622a438388d3116e217c2878929121e151caac84b2822f045c467811711ca14042a1915482330f44a1a892c822f15bc2b9855d0ad615942e188f90a7a13ec08c88b70a1e22a41b1814328fa4b0407085471ef21a0439c920909660c8492f87cf0d8a045c48585d712661004488490b90fa21e4201935c91531c1c421411989f612ac2b785730aba15ac2b2853d0016007400c801311522434421882d061e242c9ae87d124be43e408c490d86c6050ca3e8f790d020c3c190840f10e122a642388a900b915ee236857a91f31c1c433870710860ed4472c3d1286a24a2467c3d10016007400c8013286a51d2454c30f1ef1225609e924b257920ee36a883a90bf142c35690708b87170c47c8707124120ee2a7814b26c1170e49085c30dfe249240bd3d3299e0ad415f901e8b87217c2e187eb102e233ca5b891f0ad615bc2b2855d107623941b9958d112920ee40b88cf1152135c4378681296e247c49084f5281220ea454c817119e217c2e194b902fd225641d817f01ca52d4a5c485f902e233c35694b7123e225441d850f12420394486848d25420f6448a45c3902e233c2b7801d1f2e47642e1885f07460434b0f45c39242170c38189228fd752dc00587ea902f2484a5b8971102e247c4ac88a90f9a36bc41d8a7d16ce217c56f88e492e3247c27a80e301f60c2408c925f0fa222a44acc7031216248a46dc13d274a2d9a45bc6ad112b153c08690708d7715bc2b9855d0ad6159429e45c382be15ac2b780190aca157400988b7017e170c3148f85286e531c2eb86bb081d170e00c815f002602fc45b856b0aca0a240da8895042a02a42e180211d56093475986591d6922b62a584ba915704f48b489fe9153247c9ae8920914f4ed433648a1a3820c0a44cce4b043638da448ce111c66088c736488fa8161542446c36902b122262958d8a90471b54411488580423ef2441c1e92aa9209e2a1911a904b26143774823a4ee1bba407c80f0d6e1ae4735480f9d361af473847ff8c0e0a3a3fec34321a51ede1e283cb0f3705b4a8f441b87420e8c16c876d02fa106c3cd87af8e0601723cdc79b0e06263a3cdc8250e06287a3b6c2d90eda1e6c3cec6ff17991e6e37e876d8eda0b643cd949f179d1e6ea1a869324021b14250942f26411db616c83a107461db402e8ba5179229f450f476d8e061bf41d083a3172a2e8c6c78bcf052e1db44c681010a2648f498c91df005203cc59e801504fe026c7224775942a285c1ec8a1a8a3b03cc00195ca8817391c708821b1c650b661d083a305b205f4205841b8eea2e8a205c2d9077a05f41d083a30816106c44187af10461eda20dc3bd02fa0e8c20d8987101e2514440888888370ef41d1841b141e229c4408b9301c214745c8441b8a020ef407d875d104e1a9c4408a1b111e4dfa205c8ad115628444c492e5174e21b45d080e111090b661d087ff0ffa223408087ff07420e8c4488bcf143a2e543ce8bc70a1a152c18592c3052e0d9c3a98777098e133c3b0879b05b21a0435b9251249e477c1eb813721c2016c20d840b176d0b6618592b305b122461d1889907960a243c888a1112e0d9c44848a1966a5764a7948998f6e0d7c44888978f922882448c1430a864b0c46d877a911b1ffc1d183770eea223444147758eea2e52446c7b70dfe223406f8a20911b03ec28086a726d5220e37f89908fff220c3ff888d074228423ffc8910ffe225a448c88d128a0e8c3ff888d298e283c353888f1af22792447c3770e5249643514881a96e2202446c7ff112e224444683a30942221c4478ef106d229e244bd4c70202144c09b9217079600a49c2869301e6003c0a3807b02e657ec449c4930059224644683a301ba485c06e92a701be223e4448986911b1ffc1d088ad115622045d0888d01ba038490b8988911b22b445588811742221628e8b9e8fff0e841af87ff115a22ac508854310da2e8407281530e72482490f87cf16fa2b8c340959117391ffe3ff83a10746209c4148a0f10da0a5c50d88851f2a2512442c9f90746283c1dd81010a2604dc90b83970052066c4f28307032e203613b8ff48fff0e841d18885242e1ffc250880d111329f44c54885910a221e25080d2910b0404289813700520ddc1d180dd0286150c1dd835f0d9e22143e7815715c61cd43b98337052e2e3c03a85d50336571c57848858286150c9c4488387422e8c3678d8f117a22ec1d18b9506ee220c4c68101247a0f2c06e835f143a050c576877b0e7a21b45e3854702b5220e1d08ba307461db63b68b949103142c6b148258e061d745d2480d90461284406482381f60c249d087fc901b034c184880b81be3bba3ffc9870a0222a4453886d141e2e4c06980df28123bbc340831b081e2bc23fed2e5174d1fae00e80f28f93) (ReplayFast.packedGroup 6 0x170c1e883d30232125c28785d5084a016c16c847b055e2174190854109ea0cb42a842af87a250d423d82af26ba0cb63eb872501950abe46783b1123104661e8847b272e04640558ee107a250d405788b9116a0f64459411987a2002c00c885d0642216c1ec809d1d19045e24c8013003202dc2e1856b0aca188408b80ab0ecd045e23d856b0ade15cc2b2855d1dc614f408c886881e3033c2b7801d0032004c078814b022e0e8436a837306ae02e494182aa822f033c2e1847b07a2002c1e980190e0e23dc2a0943511fa027441a84f50aa21f3c3eb87970e4a2c0c25b88f30a1e0abc2ea842500b6045c06542af8b8615ac2b284990c4224143078e9481e302f41e8943511d2238c2a085c308f603c440891ff0f9e4824071805f106103c605e854f0ade0074a5c82af118a03c438388e081e3153ca5c80f10f550cae2878424815f02bc30c839d2b6d0466307847b0df2515c08c42d9815621320dbc5d7259d040e070889e819f033c2e180ad1181033e00c8013017202f4478810310d64a0c46e80cf0b860cac0db818507420b64460432b92762124067881d0b8611ec6cd87cd0f5218349ce891c85b318641cc8edc836f3ad430c88c08207033c40e893b0b8611ec05580f9109204f49718d9a819f170c067886b127611ec0558849027a03dc08184c91239040e26384cf089e1be40b240f78a8604f423d80ab0f5a2d4c75640cf927602f44788adf0e0e242205ec56b0ade15cc2b2855d019e02f407b853d127903de05e80cf0b8603dc081881d263e36bc3e6893b0a0215ec48e4103927621241ca86cf08f60514081892f093e4d743e695bd1239040e2a183d10a96143425d836701ba1c4c2589209098e4ada07bc1b7017a033c2e1886b0a9e1b3c07b8101127611ec45688dd0d660e3c288850d122624bc08182d9089a2472081c3d1282e040c48e40f7817a033c2e1881d109224ec23d80f7114902f637f95f50dfe246c37f8843028602f440d85c300160064216854908e20274179882d12521b3c24f93910e650bce40d800b002601e424b890f00ca35b205ec6ff1236170c00c801307ce456c05e815f028a02dc17984ff2ae90bce0a2800b00320274216887d08e202ac445871d1a86372205ec3e70a2202f44588866817b10041f385110016006404e85c3085a06dc067856f094a00741e9801309fe15042bd87cd0f9e4824179881f0a9e1b3c404813b29ae02f4a3a42f38652050c9918c9519260cb43be8df506560abc1798dfa8803170c0db817d0802207c43384ff0af61f3c904932306d2212a1f3c1b70b860064009849707ce05f405b846d10b6219c20480bd10c511b60058019013a11c40558dce87cf125c2e18019002622dc23684ab092e1db41f3885a8edb170c0db84970016006404e8013020202e423881790eda02b46e7446d892e11b42e18019002622de0af80b708e23ac2236c5c3092e02f40058019013a24a42368dfe817b170c1e8850d0a9612ec06e88b108e202f2458c1b7019e153c08086b3115b0e8c3d540bd8802207c05e8866901348d4404487980320272438c6ff10cd2136056884c836f06dc38080cf0a0920b628483d1001600742a580eb0975202608086b2823b047440448198a1a22b2282d4ad127506de06794ae823b01940318878822f02b445840f78286150c6cd836927d103c62e1856b00321594009841b015a186431480b9037206da067c01d065215bc8ec80cf0016157407b881b11ca12ac27d80e301e2210c0a1875d06ce485446986810d5a205c94586c522f2067a07bc5c308f6033c1e8943501ee206429f8807028603941b3887081ef170c23d81170ea603dc88d883481ef11ec1e89435116e0074194856f23b211ec8ff87cd0ff2140499a800b003a0064009911b21f2564c40f811d01ee134407d9635105a106cb0f411d8d0247fc3e8925f0a020f44a648505023a2084ac38836916f002c00e80190026446ca3a4817902e4f4c15b82c12b9921c6905935c836f3b1c76782e11d79033e0db80cf02fa1fac90b4851a86a03ca067c0cf0b86214407e838f080221c4421847b010a233a438c851250e1d0c93792c290a3207c53e83208f2b14f442347678ad615bc2b985650aba14f443446a180221466a62941e8937226470a4397a1ce0e5cb199006872f439c1649006836f045c067883507a250d453e88fc819f144c08b85c30032004c06788c9297222dc42c80b7030632e2067c513022e0ca42e1856b0032159400981b70d42033ca5c86ad116e4ccc05b82170c52146424d839708f6503a28cc0750bb653321cbcd5d198a349c30782531785033e2b5856f0ae615942ae88d3019e170c23d83770016007400c801322b6232c28c885102fa0e5c90b46a1836e0ca42e1800b003a006400986a111a611ec3b3915b0f56232c42883950a311d9e19486a111a6045c48546a18ade00743b341b7865215bc00e86a10f561d9c2b2801310e206dc3ca47ab8032004c0be8101017205e23cac8d30b86002c00e8019002602dc42894d1015611ec7668ebb2afe072c0e28dc28d4323e4350887111a60ddc2e1800b003a006400986cf119a1e5442882d9015a09b494b882c8f2b1504216847b028a02ac3d5957509821e52350c5130016159400981050d5a48bc437807b036a1a8409a48f98ad615bc2b985650aba))) (q (q (ReplayFast.packedGroup 6 0x3bba5a3c2c5058e3b92169d269168e0b4c1648f66968f3efc1628f7496871cf40a94b4195f20e745394b3f9ede3ee41598fac96772cec7eb919b000e53e259dc0352a1e156c0cf4b37861648ea59ad10720422cd416682cb225e46f47a44b35a20e408415990e89667034c40b4af3820e04340bc81170f1a47023adc75b28c52bc65368af1071e2bca536c39307322bf2470ca6d11c22bc2396c543027a1cb2378c6f116cd2c0e0be81012bde4bca577c2a92bca19ec912451dabf61472036c06d025d1c7638e91e480bf121c9ae80e50f9e482402f47d3826a1c76993812e82c31c743918daf0fa63a9c0b04ae7913e394a21ec73d0f4e10f49914aa5aa860ee21b0c36d06c228ea0a7c2150f5a4bbc0a7853a85fb04f417e4a879d0e38541118e36950b420c35b907e94ff29fc54290a50566400a542c2cd056e3fca541ce45056e395a53fd0b31fea0b0484b4a79a13a42ac15b90cc94ef13848bf925c94d7411c3624a1586da0394b148a0ba2ee1fda502c04908b22812503c2e305c2426a502c0910171280e2ab947e940330b43838c5a93f31a2c33f49e5975e2a445e38b950fd228724e7c0111017008470145e1862e202a0b8c58d03e61782028c05102e1177e2c681f30bbd26765b68e8309ea13ec4e4498f8ee60cea4c4cc0109a631fa4c2d2fd00064eca4c1c735098e2fea4bfc91f133125e67308e8b0662390a4bacf4f1e3a0cc479c497380064c5a38dc0df06361c6a4b8c38b034a300a42ec85d1221256699688d0927b1dec39e9322925f06b4181492581ca037c4d646c3800a4c1a2c4c50b0b121a54361492394ca0c744f9492181c629022c5c31f01c61a147a345898b161624927491f871a48fa48dc2cb20112456003807a92270e4404749118a862b8a487ca0f052e28420d3c0450b3e08fc0d3490d867208ec1dc490b806a57aa484c24b04a6417a47cd25b002123ce7f4801091e31dcc3bf44a9895255b2476c51310dd238e27084e305fd23861cd8a6a91b30edc4f548d385c20172253c191094e12942f992be919f07ec2128080919b079c6ab48bf9a4222fc67788cd19a6327401891e3059e34a2466c4a30952556a465c2412a9d22fe45f8d20918b101461b48c183d634ea45fc2cb19a6327445ec02f2bcd22e601384a50952021caa248b789aa53f245ac5a128ce186e3e2861a9167227c4568de69163087473d48ad843e1c546ec48a59ca638bc1128e48913f227470e821b1c7d227610f82291c15222e16695b090fb155c2ac862290e312342488c5c816b004c00c80b490d31f6c19f881690bf13dc936485da46e4d4a42dc4890922316a047c489011d116e2a684df08b614ea3edc7db10b634fc78182cd1e950e5e1cb900721cd0e5eb18839690b71f6c69f82c505923c2a426c3bf109705b40c1482d851a20b43d6828b08c62d740248091260a01fc56f80b4905b34dc9c187ad260643ba106c1eb041920a6a718e4c903f3f346f946bb8d7620b446046bb917a02dc35d881f116a124c459846907a250d445c83d925420394414482d8dfe22f240fc6bb117a0f4400580190dfe2304a1a9397116a027445c88b3090e4caa35dc6bb117d207604384591339206e32f939e9023151c6dc479b81221e6a38bc38f0e2d1c3e182870e8ffb13ec46c4083843e020a3b3d1db0ff90f0e27d83c28ea70f543b346d78dae1d4a404cdad016d1eb604b95aa8f5709bc13387b48f4747042b091d28f3f58bc8dc476d8a1a4ab23b3d583016d1d4e35795508de3480c991462181ba12c2307c1ef1aad170e35585ab289115ee2a1885e899b03f425844c98dae2a9225bd5c900210836026946e810708e4041820c88ef0d1406d919a855b0ab48bf446da0321adc80f444f845237b2226c44d089e3fec0e49036889f070c0de90c6889b418482481d51fbd109622684252ba207140e68ffc889b11347b081d103b2412a226cfdb1fb2077c7f04425837a070c378440985ca4012200c19700210f9e002821682ef4c140bb432d9bbe37ac15b8ddc864357c459942f3a60a0bcc0bbc17702920842179c3bb08364c149ed8f8485b30afc3cf4117821a547207bcfc91f623e4c9bb8f8281e3144c0be9318817f0a9c7d440b7817e02dc05ec6ff108502de05e80bf0b8603c40058019013a004c05e815f016e170c2b58565015618a445e86191ba503c627f854308f615443e680f70df255fa076c6ff126502f605e811711da02fc08b82d9103603c4005801d055e03b4421892901c20abc49486b5001615bc00c855d0d3202743428dea85b303c416c8adf022e02fc380890085b3045c05e88ec855f152c41d41178dfe02fa078c871017d033e09e8164817f03c405f8901022e219c05e88ed019e002c00e88e50956210c16c80f301ca0abca5c88d301fa0e6c455891a85b3219c4218753103636e4433839d11790abe1b98cdb06e2227205fc0bf01e2045c43385c30ad600642b280130f4622f205fc0f11086045c43383af019e170c2b580190aca004c0c082af11a652e445e80bf0c523322157c0f1022e219c06787e911c9045e07885c3022e246c2aa88bc8233065c70a411781e2240407880bd11da0e8456f800b0ad615bc2b980190aca157404d81172612133427780f1019e170c916890f08ee0bca08bc019002602e2078c0cf01e2045c0098019016e) (ReplayFast.packedGroup 6 0xef41b9883113aa0e3c4f34a11a0123974114821b21ee47bc83b49e7877a0a5c86d90fb00220b3416790091e664544a8990f7043e39748f6907693ab0ef41e08129048a20c44fd8a2d04ee09fc4f3805d081e1bfc5184831906229fc51686ff0e0628c402e86c5081e469a49fca4f215120c61c78297213509160948373144609141858309060e28ec4a489e902fa28dc4ea8831081e238e3818a3890630e6c1b989fd07820ef43718693146a56645198703147228442eb826701524f0c761424586e627f41e083bd048a436c41886e311672e148d88e6490630ef44178831223a0b0c1608f3d20264544aaa87150ab6163453591170d6e28ea122c3730252288c1cc8a1082530f041de837302521b8c12288b3171e28441ce89d5021a28dcb0f86ff147522ce1b9824513fa04a437183c1077a238c91391e30b2e46c40028a11042224fc4ea839d173a22cc15a8e5c973b3c9415a909a927f05f408689492c3e0c7c51d48e386e609144fe83bd11c604a437186dd0dca0f043e4893f28762e7415986f91a5e428c9f38fe4973b0f0467a8efd27e6383249fc26714211f2648d893f1ff234149f98b5e848b0ef409486e30dba1b941e08373048a46fc00887c9170a24fc8df8b8511c63fe46828b5f27e6246a49fc93f0566426a49fc229056643da3e4d1bf072a24fc3e4880c927f46fc349961f020a043406989db139a24fc20080e306363c02406c9f713c2065c0be8957063620325c3d2a516df1be480e82292249091617d8b8716de1f245c780110dfe1af41228b9d218641ac860822303d23fe2122c24514392e765ce91b1173e40bc10d908e973f087c9d64b9d913e07a47424b91a3d608423e4c3930f912e3e85491190022087c732948d20f92e1e17d83af0d26587c35684dd020a0434365806901a607a45bf891b170b42a488c822920252dfe1c9839513a1246e5bf891b1e652dfe15982b51e092dbe5068a21040a0e4c122907720fa0acc15a8feb0487489c78c412987820ef41b98b7f048604a45068a3b14422a161c98267215104a61de8b7f04860dcc51d812907262882094c3bd078204a4527d0c5056e426a094c3bd16fe090c5068373025243ec15982b520663d3ca899151227e087c977909082530ef45bf8243141a0dcc51d82fb056e0b341678f33201204a48d087152a264544aaa8a6121e2163421990f703ce43d4527821f25de10146d042438022090c1b988838dfe28da121c3bd05f60f041b9897504864f6c5428b6f2252369416182c11e8a220c80e4b6f8df2447416182c10d6e3cf48098883222d2a1686d86f921c9090e1b983bd260a0f0418f8a850d72429476490fb0dfe090c5b74a85863e0ef41b982b3056e0ad437f86bd150a40cc1c98b6f872a2dbc4a24a8585f652440f492ef22a23d5a4baca8512ea2e1435c93f0970b086c10f8b85056e0cc489f8979276a40ca5c2d0e10d72403c5c1c1e9234d25d64ba86b920f525d615982b7056a3fc44ba87152a261af42c69092950b4fbc5bd908320e62a1416182c11e2e220c7f34b7fa516587a5bdc21b043e4fd419893f896f34fd4839447f87b211fc9504b6990de2da43634b7591da2bba5b9c211002a588c2b492ee96e30aa41538569002a085a54dc88b21c60b048934a73a3360054108490f832a420416582b3089646f47f24245a32a084498292ef27b602549d58245094614ea290c52105963c4c1118f288a4352fc833451588ee14ea225cf1b1e2608a477d41639e423d0c10f8f1682530f041de84ab06e6034c094817d02c646f4437801115360e5422541638956034c09083bd2c3e05f40b1844b96de10de37f89e082c7004436784ab01a6049c06e849f06e605141ca8163086e112c29f852116f9112e0088395028a112c9a98a1c88971b3c3a1926f29ce28720b1c42b0a2a0e540a286cf07820ef4255835f0242049c54d8a730f6236bc3b987f902ca058c19b94e7014e134437d860d0896243c50c927d08cd2a6e06b950f01e615a4002802f006a085c24d4a7381ba05141de835f086e2df425a84c709f2058c53287432c3e49bc9118a2c886f05141e083bd09560d7c21b8337213636cc3bd920d0182059221bc2b70582404c01a80f3002a465c73242db80221b3c1e083bd093e0d7c0728547028629f4aef91590e6a1ce49048daf0ee61df43b0921f0f9e0b6c1ca8163066e0ce426382950406502415b82c127de3cf4809821f2a26446216dc17d00220ef41b9835f086e2a7c56d82db020a1ab4b0f91bd244910de0be84f50aa22df425c84370d022b2c0be851310de2a6a16dca9f15b60414356961f0a264bc41819225052a04d434082db03de065c5394b6f82fa27725b6cef90dc63bda5afce87045238522f5cb5f0bd63df25afcb5f1f7606fc7b84b5f838607347b3457b81f214042bd4149809202ec05c814902ea50825aac14b06b12d4615e8b5516a23f5c003943e96af00548364b55857a575434f855b2a2a0b4a59dc0e51155200615e880105a646f45a3480196760af615e88011f4e2d5416282c91eca552c7d9480185660adc15882b51f8e3da4aa58ef0857b3ed47d2880105760af4777954b1f7d2d567d28fa7058e3bb25a9c6ff16592d467eb94f9168d2d3e30887169697158c8dd4b4986a649c41ac4b47968e3ed47b482cb1de12d1e5a38f6705a2)) (q (ReplayFast.packedGroup 6 0xacc16682cb1c8a395c8de8dda88db1b9c45e8b7487cf2d7c725433b9fca0cec37c8a1121350cee19d82291a9e440c6a693e6867734bc69693e721450ba636783c106e60d7c23680dd00220ba437191bd02520f9c54d82b31fca080c19d4a9b87820ef440688b28677050c19d8b430ef520365db880d045239b21f3c373077a0f0400882e90dca1b74371846d237a28cc1f38a9b1fca227c19888bd19e24fca519ca3317092a6e1e086f927b6343468593f316e10f9e67a8ff919e63fcc37c833120024f9c7f142e988da0f041b983e7153629fca87867d17ca0ba43744be58782152c57d914b1c192a6e1f3846d0022283c1de837315361b9c2a580a1113e388415b8afb042e15a42fc950f201a1be48044afb800a41e254dc3e708da004450783c106e60ba437486d10da6543c54d82b71fca47b47074a9ba07647b471043e788da004450783c1077a0b340cb8afb15360f9c1148be5173e22f465b4be58dce40ec74f8bc38116452a1f3ca9b07820dcc53f8d472a1e035c2b48b9f0dce152c81d83e701e52e7e5cf86e895370f041b986d11536543c1148a7e973f0f041b986df14f62dd49a74afb8a9e13a42738d591a92519410d86f9060634aca2e8d5e85d311b40088a0f07820ef41b98b9f15f6135c2a784e71a0a344436383950d721be453a8d0d28be0ba25cfcd0f09520adc67b4afb8dbe004423683c1077a0dcc53d8b7509360e541c9846d16ea1b7c1b98a7b0022283c1e086f915f638325bac6df27e52bee7058e211c3e0cc49e886b923be2e7c5ba80d32b422bea5cfc1df038a077470d8e091aca50640268029288e2da25bac17d16ea29d2507c3c1077a0dcc5cf8cfd202633ec37c8a0f0dce2e1a507ca0f1c212e1e36f8b86973f0f041de8373173e34cc53f8d312152543c33e8bb70dce2e1a5dbc80d1c8d2e7e1e083bd06e608a410d8a9b173a1b9c5c2880d1cd92a6e1b986d10dbe543c54d4b9d973a0dcc3748b87194e47bc6914b9d917a32925c3c3c106e629ec9f9840a931f1b9c36f8a7a9237049c01480ea88db00444c7846d0dc61b7437283c1077a0dcc5c3891b11652e1e4c7846d0dc61b7437283c106e62dba28ac4a90a292dbea6f8b6f194e0b2c64d4b6f96e20b2ca608ca51c8e4f9c5b74b718df2387464c8e0d1c3e4f9c44e491b9236126c27284a9170d263e23686e3077a0dcc4c78b71149e246a5b8c01106e611b4371898f07822dc415982cb0a42112c04593fd0136001c8cd86f91e6d1486101821b0a412e1e23b950a96e30dcc23686e3131e0f0437c8a4f16e20ad47f293fd20192dc677f8f0906624ff42254b2d820a587a527cb572335263e1e083bd1166263c00886f9141d263e008880da9824ff45c3446d8d9e0f041de837306be205c14a880d002211b45278b2d131e1f2437c8a0f05ae248c9fe8f44941f3fd480e901b043e283a4c7c143059a0b3c77e8f0702a6087c4c78734965b28a470882d729bd293e406846d00220dcc40b84a907821b9c36f80a11452102c6538a7a94530b34513c2cf1bad248e16b8f2104363c5a236c01107820dcc23690b3144e407a236c373077a0f042368011102e1adc8198f0b0df2039406f903d149e0f0480183730dce3884a7d8277165a2dd44b546b785963cb4114821b1bd63d6c8f78f1c88db11b43e486b92a3511b635a892301021be435b846d0d7a28a481e90392832293e81d93fd1c4128a61658f571eba3cb4a0c82291eb511b623690b3144f08a410d8e71224e47bc84146b78d6a1ae435b846d05ae3d047a28f21283208a47a1446d8d6a11b2491c31d0d6a004437c8a26901b0f041de83731062004440686ff12461f2437c89f3144f065c236c46d1fea4074a0c901b043e3844507d3fd1fcd20364fb880d032e0e547829033059e1f224f6c205129a0b2c7f549d594c21bfc52e483186e604a497b8830929f15642ad8941a5ea085a418c24506e604a45b4850f075e2dd4ad08069078220c48ec855b12820ebc03489d313f60ef4071894d143e1c0c50e494d840a0e4c78c4941881e0f944ea895112a625344a0894f032e11fc1ec9035059e40524eac9d50636028420549d593da27c44f989ef01c611fa418c2450d5a0ef4945830306e604a45ba95a1001e20c44fd89d513a7274c4a949fb94be279e3818a5c93ab04a412286ad077a4a2c181800f10620dcc1d78b752b4201a41e089d514c62874102839327c927560718129048a1ab41de928b0606003c418837316d2143c3818a4d08fe2952418c6c50b56103c0da424582520f041de83732bca477c8c582a716e20054003824516ea2da4953850f1062251c5158a2d144e038c23f8a28906320c418483071282254c20789d38e062552122c37302520a9c003801516e2462c8ef95e507820ef41228831061628ec506838f0136126a418c7c9071e27f404d840a8f93447479e82d7202509161b98129054e001c00a8b7123160f041de8a2313f628c4051849b08160e5418f89d302fa251a094c129048a1f241c9838f141d1f2641886e30dba1b941e083bd116600444ea8d390f92489c5ce49d5877a0f0441886e311661b74372837313aa279c1148a339a061f224f3c373077a0f0441886e31166275450882b3205d275691391e3236200144ea90f7056a3d324eac21f042238da459c8b3002120c612281290782) (q (ReplayFast.packedGroup 6 0x102c6998ff508da248a174c27d046e19f41e082cd059e33d477e846d1c1909f611b867d0dbe1b8c37383730cfe12a41e090b3200635245cf86b6846f19f4371876107820dcc11b821b04fa420c69586b708da495a13ec237043619f436f86e30dce0b5c1668b9d101908de05087611c160dcc33f83c10cfa12a43b0840b0dc6388451491df05d2035c48d81f905ee080416f950f0d5e19cc2b186b9067608dc0dd83af040a326c6b28793064e1dbc3e388830d12161470b8037082203cc9a0920104f9220e25582db01a51e4e08880d309422f3c06388268cfb0dcc33f876107822f9444f8793110619f442a82cf149e40ea33ed1bd0cf9220e7f3821f20352156225821f1e0d19f6a8780d70cfa4f342a586e88f27086ca608229059a243c84a467f8ec208dc1e083bd00221e4c42a867f11061b9436e94c314660cc445f8cf11fce0ad49f9844a910729fc81d82b705822dec7f3467f877a0f0411b876100221e4c42a829705d21b8c36f881708da135c27484e70a9a349417f867f0d8e02dc0fc8201031e25d42d58c0506fe1eba42ac40b09360acc15b83311fc63fc4371889e8f2700443b083c11fca1b8c40b8a7f0f2611b4418d3d11c611e4e68f821b19f11d861b9821125de00542b491d90f261d8400847938dca152c3b2cafb102d1d861e083730fb20844045801525de15a48ec8429012a0014ae191950dd21d84af3853a885310a464d476187821d84a6f42f58452402c17a87648a2b08a472f82b31cd910a621482291a9e0acc6a944299a660acc697433b846e0f041de837302520cec0be801108522dcc5bf89d1040a099c8354429846e04a4008837307820ef41ca8b730142126a19dc245075e145419d80692b4228321f3c70314cd0cee3c985150676288425080d307ce286a19dc129046e0f041de837307260cec36180d7042203ac017849a867708dc1c9835f02520a543c9833b0a2a064c12283bd06e621543e4883113da21244f08211260a043400680050851215611b839302520f041de83730dc629cc4f688b28f2714540948237077a0dcc4a189570942034c4188a73128a08141c989ed20f9145628a86ff12a5145637f831f046e0f041de8a09150a287219dc6cf028a0e5496b931e846f0dcc11b833b0a2a162e4418a3a8a2b08dc1b9894913fa128451a80d307cf038c2c5433b86e608dc12282e9146e1c0c37f8a39256a28ea11bc2e907820dcc1af833b002208dc1f385150dfe1e4c4298855155e21b495395a10d262ab48ef827f14fd1e4e38987351b5e2d9c3c992a72b421a4c8ef840f14fe09fc02e4793827a59145d345158676037411b80110a960f041b9817f0a1a494436e86e30a2a1d861e08a11113e29cc80582291c220ad4707451581ba49445ab93d7276e466c04d8b5f2016022c10f822919e10f9e008833b0a960f041de83730a2a037406f89a70a1a494436e86e301422dbc1f34515846e0dcc1af8aab027a054c39a8daf2c8a2e8a27cc4a1135108de008833b0a96128c1b9835f0a9e05f425084f91852269c18f80df02a608dc39c8a0f170e1d843408a9b05b913e619d817d09420dcc1af84f901be145227cc15324121f3c27c85158dfe26a227cc6ff248a307a19dc01105d20dcc1af8515067603944d2817d18422aa42a1813d02b21cd49048daf0f9e2d9c37f891117ae30945508c1086770ba41e0837306be0cec069812702fa080427c879312cb4e8c6124793abbe30a455784f5027a1c0c8ba8c2b091a176460b44f987820ba419d80d3024e08040be837306be175c2ed896509f21e4c613827f014238323c9c7930e26482438187cf122230524b2cc211552304409e848d09fa45d227cc37306be25946098aab09f213dcaa0496586e60d7c27a84f9242a04f43c9c703155913e634082cd141d0cee19d858b12c90cee3c98373274613e419d49658f260dcc612833b09ea30a23c9c3c1077a0dcc782879312ca1be478447939e021b8c78580a11451145608880df01a608da19dc3c106e60d7c40685210896465419d8cd516be2dc437286dd0a290cee2a3822902a63d0c39c82cd0f2508de1e08237067620361e083730dce1b8c36f881709522dc410d880d23de324453d42378b160f041de83731dfa3c047828ccf19a20c7c37c8f0912ca1b9c36f8a7b1df608dc5d34965931e3bf22c5c3c1077a0dcc2c58efd1e0a1be47848965131f375c78393fd043e3bea4b2c2e90dc61b1420785d3229d162e1e083730b161b9c37186df102e12a45b484d714f6203410d8b70901b3c5c1668f1c8b170f0419dc3730a42112c19d8b73102d0cee1e083bd06e61b9436e8a9b14e60acc19d42e996ea0ba41b9835f13d229bc2c584a1161a1bfc584458b86e60ba45ba89e906be0204537896501be0f041de80d3160e263c57e8b05161a162c18f86e31e7a2034780498f96ea0ba41b98b0706be27a40408a6f01a6259406f83c1077a0c249488f3d1e02335c66c8923131e2032582c1530e72482490f87cf07861a04437850f161224445824a6f82fa2c245378543027a056439a92091b5e1f3c5b386ff12222bf45868b05245e1c0c5854b7596ea2f961e08373014228425dbc6e329f52e16289868110dd2dd613b801096e33c841668f2c96bf2d7c5b88f21057e425a5b8c2cb05663c7a5afcff528763bf2508ce0d1c8e) (ReplayFast.packedGroup 6 0x2a6c553821d04563fba553cfff044a3f8a54dcfe9211608b48374a858a42004253dce631c8e08ac7364a73aa122a7c1c78aaa941329cc1b38365141129ce5ad8371146d29be14b8f8a949f1b54ae14a338dfe31ca514c3731689284607a8a9c90bf497c07a45458a8a217a27cc6ff09f1283e3ec95c30ddd28362a586d10d1e1bb24fec9fd2082086c82249fd844e088481f49c58dfe27124f6c6ff12ad278637f8ad6937f0e745e34155a71604f43a1920901be055244fc89f278a0e4c54849979cae39fc10e8e42914b265c4528f20932f541c452c997058e22924cbcf2305623c7a458ce45056a376a452c2b5213121566518c9f043a32aa290c8a50a4222c471f85218456087c71a444b8896148442a8efc932708fc820494981a655a44a4498f859e3dd24c3c4a322f525e640f801092eb002400d80f292934abc57549458a2616649079581244904ae09595e72285250e10892ef001a00542b08569036a476417d493f801e000c079491b8056228a487c51310de041490891bd2c3d22ce3b7808b089d229e84b90050452438a44fd3c51555220e07280df134920662868760901b547418180d716c11f1e92e86c68f2712041ec843e8edf00843c9876f1f3d1e4e0108f928edf086c7b9467d86e61f64034837308da1426a46844f9be6113c70142db80d20f2213ec027287a5832122c89f04f9090e1089305012a05ca034c01104860dcc09482df00d205f41228509071e0e6c5548aab00be2a9a11bc02b1aa2058e8f186c480d314241d780690252058c1c7824282c70ef41e0823702520dcc16f918b048a0ebc284806901a6058c4d280e505b63cf479982b71e9e46c46f142db82520b7c122850906e60ef41e0823723160ebc03480d302c6269407282db0cf9058e16f830901be3cf479786f905ca3d1478687d502c5142611b87610a12143427991a1286a04a416f824506e6462c1de835f0ede4b0c0a1838f0eba1dec59b873d264626fa3b7c76f134e037c9f580f48edf150c37f89a9182e0c2407d8f3e8ec3152c20ed1a1083904a609480108d6f121c413416382c64ed46ef44118a9612fa0b2c1651e2e420c161907282cb059478e82b520f5059616782b71e2904a611b837302ca04a42089191244e46c423686b6882304a41218373046e46841e084110dce544c9da88a3097e001c015846d0d6e476471787611bb11ade7198dd9056a38c2208c12906e608dc1e08411014211b471894bd0d130adc7214411832a19fc2088673a97a390c1678dd8825319cc06e820304860dcc1de8237067646841e086890dce1b8c9da88a3097e001c015876f04ce1d848ec812905f6039435b476f9c8e0b3c72b476184ce09fc3b082cf1cce35a425786f9018e2f2473786571cd11d862b485631ae21be40638ea11d2e195c3114689840608dc1e083730d12464420894bd059e395c10f8e9e8d130f0405086888d6f2f2c4ba8ba08d13080ca5e82b51cbe087c72246738406090c11b83c10ce60b6c9139513014252f4541821f0663397c15b8e9e85b708dc1e08331043e1a247a18f351bce0adc8d882da8d131b8c9da832c8ce70dcc1de823706760f048c8867f08221954451802b05b6377c6ed8d6104ce09fc37c86b9018e37a45e886571bc919566ed821f1bcd10468d68b572ac10b6e7968deb043e4ed47ad4243846e0f041de837308da1a2412184110caa0b6c33982b523623972344c3c1077a464433f867388da0b6c3399091059e3c62339c6730ca919fe38a855b2a1d19ce16d82cf218a3a2c10f93b5227d0b6e9fb8b8e84870b6c83b82b7056a090c848446da5de08442ac91b285b72e3c3ec907c832b253c8ed91ae82cb0594122823723420dcc0ca846d05b62f64339943517ae017c5ea42db848a08dc8d0839505b6266c37f899f286a266402f899685b7091411b91a102fa0b6c40c8a9c88db05941b9823723160f041de92272b161b14339839508da05f454f86ff154519ce6838bdc832b08dc1e083730222065433992272b1600d4a8986c30d8a026c8698bdd063e52f2339c373032a091406f823723160f04198826717190cc67908f1f1bb60adc8d88f2c832b09141af80df02a61cec3aa811102ca0dcc11b918b032a0f041de846d0ce63c7c198822e8ce70dcc1de83c1046e462c122811108da037c0b2867d066219cc9da8ddc8cfb0dcc0508c91065a323c6ec86f90dca1b749f38de88ce70cc410f8f3488db489c01a95130d86026c8698979297a0adc5418e31043e397a0b2c24506e608dc8c583c1077a0d7c23686cf0286059406f81530e6a1dcc19c86550823489ca89893f043e104232acf251bc6087c9da8f4c82cb09141af837308da050c367816502fa266c2a181590e6a1dcca73898682cb09141af8373078211b40a186cf046e46841de817f05b605945fe854b0a1a107620e924e82cb150c37f81590e6a48246d787f90f9e1c0c02e8165153a50d455141658a8605944ff84c709a2154437d8469018a18344538e4a88db11b44c9817d17b22a5c2a1813d02b21cd49048daf0f9e27fc2638551090e2f52236c0df02a648243e78bd9248a2f52208d0f722320adc89f433b86762e0c17d919105ed0cee35686c50d96464426e961e85ef1ab4945830285d317b432a91dc84fb2b9c70682231c5d08de0088761078219f411b827d05d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1798c7f242603741b3960885e7023c03186b70af62ff41c786cf028605f45e3836706160a5c576871712e21ddc594926305120b9c1e581a30482093417990668af705f40acc3a307920a2422d40cba9722c0a047c6b7005a152404780cb1552308437f8c2503562f5c5b88ba081971adc016808f0a92032c56989e106ce056439a9209170e1f3c54e8911245e2afa065c0630d6e00b42a480cb0022223439a8daf26a61cba065c08f0a9204142bd80cb0f3248bc9468bb48197121c2a483912c7e032c27984c700b64cfc455457b811e2f1c2bd93528e5f4a1c5c946b780c61adc080817d0e5e308c495892d18fa2ddc581833b08351cbe39780630d6e05f437e870318fe249c494814716062ff45a7841a8d6f00b42a486b71846023c1b381590e6a36bc56a46b78e5e1adc016870312262f1a397c70318411ade5178ad28af71d0c904836726450cee00880a1048605561028df081974d4c05487470e46032a047c13d02862aa2031c02d0676018c52e89510a020dcc4ea870314be49143e887d724be1c940aa83a1011e4d7c5158d7313e10556016806314ba254492287cd1b5e276c07c93551435023e1d09283021a1ab40538303078a098c8f093c70d96143c52440638676018c4e089c306e6271404783a126be25ac077899901420c1c397898a81df0e8436a83732545023e03189c1138a270c016854912ba04f44da81ab1331018e19d802d011e0dcc0aa8487248a1f443eb925f0e4a15ec1d0806326be037c6bd8aff063603ba031c3a125064d7c05380cb00c62c749178b528af700b40aa92450fa2497c243850102fe1adc50887f10af51ade7cb833a82ab023c19d815507421adc49e472f8732399235bc3a106e64a0c9af80a71652037c18d8063022a1cbc39180c904da2f1a0aac02d0a922b4c4df8154811f0cec016808f0d6e121c92287d10fae497c3928d7b0f5e4a0c053842f04c6033235bc33b011e0e8435b893d97fa2f1c1cc80d301be02846f146b7867631f437e8c7f005a023c244837307421b540a59283021a1ab40698303085e567406f91e1178e1b2c30896011ea1023e016808f0a0228bc35b87af1f122dd2047c02d15a631f435b8bfd0736023c5e346b7ac360cea351d4eb09310cee01689650d6e29744a88a35127a49143e69259067628aca3d86a70d450cee51a8147074601a450d801106760e4c1b28b34927b1adc52e89510a0200b42a08a3513b6220eb1f8a1a8d6f00b44c486b7134a49143e792091106054c1b88b588d6f26244b2802d02861adc4bf8b9f13324b0c1b3893c973f051c1d1806913160cec1b38393166925fe0a1802d0a9225744e186cf12fe26d6917898b164226d235bc9890d6e00b24c4c02d0a9225944e08c21173e26225e5c3bf1c912e7e61086cf173d26264c48ad2933b149c29a86ec9313270401685490e6f1cdc98f496593aa25944ce898917951cde39b8742979726744e0875d17f926760a1899d005a2f2c4e280df26a12f2e0a1802d0a92270463f86fd18fa034c1b380df063e4fb438d8ad316520e8c9af80691ddd2ee60a19566974f106c5814b9f8eba4a045fe8735021a0e8c3b9961f178e0a541c99164973b0e8c1e24b8f82a64aac0684731820a144c97686ad2422512436391bd0e612b161808ac5001e06d25c6c0750e392e1e3b992c295ab2b549a98bc896ff480c9a94b7b8ee62bb2446c14311192dde38186ff19012dd63818bc893871c0c4e14b738e0e2f824c4c9c50dfe26225b8d22f18222c869ac964491434ccc94183a511412b162898599266629460da8d5700065852519c467016d28be3818ad493731c1ca54491981be0c5c79e49178e0e568a42ec35f00d2055c09d92348e5b138c9844129a4ba48b2016cb210e5a2b14016885d17de0e8c094485d8e5a2b14016817d13722174528402d98de28cc3968ac51232245c51789b916060e8c5f7921301ba31bc98d8a51005a0c9460c4a2f98de28cc3968ac514a221745f7802d028f04341d186ad0606587c91a814702f20f248cd8a2e90bb00b43ae8c188e5b00b460c86cf18de29443818c711466247c5f7922f18b221745dc402d98de28cc6378b75005a29443968ac507422b7c91489b901a62fbc06f8ef307322ee2396cc6f14a21cb45b94b5186e20562396c13d18de00b439689b9177259146d787cd122231641b98f9725962d441e3472d98de00b406f872d1af63e5c5f7402d805a2c865b88c3a805b00b41cf812994a20b7c637870318e204a49af8b7701422c843c88371032e384a016cc6f17de1a9c5dc839914a21c1c61d802d158a052c1d08175137203ec36a806906ae0a5418493691af500b66378a510dfe31cc5b38daf0f9a057c0bf891118b21c0c638802d08d2124c0578c6896eb1c1c61d4b738e0631c25b8c70718dd2b96572961c95e73a6470d822d1cf1116e9148af280ab015426f853b08b64e02492c02b28212486492892112952dbe90786ea96d31c04a404b5b8e0e1c045e74b19aabe2c62575cb57279927f64fe81bd03822baa585ce211cae089c73f488b9616383c114888a968b2c2c2054b378c1250d492e803725be4872585c2b3160f0adc7104b059d3e0b0c72f4afd9146478c3754aeb9b5208846cf4ae7a11a091c75f4ad79bb6359c0898e46955f0f4c1ea845f016d2a9e0088a9b9fd2) (ReplayFast.packedGroup 6 0xeae1d781830e0e055c54f8305074f0eac7db427386820d0c17f418b8cc2199c25b411b80d6000413983a703161c1c08d43a7875e1d02177c861060509ce035800109560ebc0c080d303161ab4916827307120bbc340840f0d8a469c2e683e51eda0b3443487c885df0e242ff42738956034c1d781810d6e1c1c4af418b8da60e2413987070985055e1c18389153d0346826828b03660284711400180d600040ab818b0d5a23b491693330d021c1c2a383b506da034407282ef2812040c27b8315163d0bbe60980471835062e035800102ae0ebc1d3818b0e0e0ebc1da836d079e0bba0c5c06b0002055c1d783a70e0e4ccc20784b30d02062c1b683db14fa13fca0444b38bae140a1edc3af17b20c14177c375220d055e0a082ef0e0e03440ab83cf860a0c5458042ef8e0e4ccc20785d702820bbc072836d17e2140c0238bea85df0bac0a0818b01ca0db40b991cc85d709ec1378b3c83170e1c1c18707172905062898599020205020abc3af2531050635688a0827f11a433440d1850209bc57c40678906019c06841158baa0faa023ca0b02a5000603580470e0e000408a811b8d5a48b439740a584c6029208ac001134e29f44cd410386c64a52000c707000212ac069836d0d5a03841d783750022054c39c921f07861a0496f86eb0c12103c0ce81031e061fdc0cb8b1e8207306c62d919d164500061b684fb0a8e00045f88bd902861fd42598a15085a0f5c5f58bf90baa143c1f540019ef6000460d4047808e1c1c1d7929d13360e0c378836d01ca26040a992090f0209944c640478e0e0ebc94e806b06da03843c18001062e011c34083c30f761cfc8da404789f603842a381530e72497c90f811509721fdc02d83d717d617542878fab25bd000627d80e10a8e127c08d80fb02060c3c35383830ff61e64394872b0de61c9c1e6858507b649643fc920905d60bbc0c58157255219d402385a3028204fc37d80010e22184c1e7478397e21e0c5dd43b5870e0df45d1406b8e0e01ac3828387076a0db444c883f15b122661b680e5070e151c2558271121a226461386cf22b21cd490487730f0245941dc8315056e2cbca048aa109ee319244cc6ad02020db41d292d306060a8c0b983b9062a2cbc97881ed03d242d47928ff906864f3444c8010921b0174138830506da03941c384d182e60ee21dac705138e13441da8ad889a31c144e384fb00d60e1c2a384ab01a60db418b878300ba244c61381430d9e4b048aa8735241213443b987f90f02243437d4913874a24623c1c31706da03841c386a7020603ec394872b24be49643fc92090f060bbc95491b7239901ae382806a91d300340dc48e787064732441c5db0a06589a431c0fd115520fe3f4883f0a45218627891fb245520fe5c2805c907b04143568ae4820713ec08147fb81f60c3c3fd480380be2b2a3fec13d18ee2f3c5bf93228fe330141bc8c288e8306043a047998a8e4a7c90c87fc8ed73b0492990688afb15f40d347478e8e3ed23a5c24500211d1e1db8f9a8e8312ac06986b68e5f269c4db89bb02862852378c30513351b4e25580d3075e060435b895b01ca0c1477746b781c23e4213ac275077117fe1b68523827a148a292d2ef11e5148eb1489830fd913fe27b8bea89fb0f6473a44c38fd2266a1f8d4ab0e020cf63838c7e867709ec25e42f3815a0fc20b9c76b02a502be5b98bfc811f06f4812406380c6023c41f883d015e276c56f810102fa0cf490980f100520bcc52f89450da6181c57d80f301aa05ccafd861d086208442ff42f3811e279a057c08f107a20fc031802d14ba0bcc243833b06e60cf44a28607143628a405785230a4a149c52c86b70c3a28ac5ae8f8909fa292219ec08f13a90cee016808f00c6297417984870a8220f441f8a35028a0cec53089450da6181c2618a2b28f603f4943829728621d0c3a586cf0d4e4c5493788030df60cf452c860d040610c42ff44c3811e0cec530814514ba0bcc0168541245e286c5908a488677023c52e802d0a8213fc44142f393f6023e17984c300c6023c56f8373151e0284540826706e22f2c6fc42f38986018c0478adf05e60dcc19d8a8f0daa218443189450c0e1bbc29185250d6e2a741cc80a1271a2a0235bc5130b3204141cf86ad26be13c4915830286770cec2618063011e2b7c4f044c385e60cec031802d0a9204f424386f10e5e1adc6d787cd15c6154426384c321ae06ac5fb889317d11ade09e8b670d6d1cbe378802d06761bfc0d58c008de300b419d82f3090e023c1b9813d0a92018c082839f26be00440b087990a261ab4b0f859906060a8c5284161a9e202a40b046b7ac8a2e4a179c33b00c6023c56f8a2f067600b417981ab0f5d0bce19d8063011e04141cf82f316ed0cee031808f15be00b4569813d06762ff415dc0fd0de22d9c1cd86a711561d1415d82c724c90cee031808f15be2b4c1b9839f137e02849c68b8085e7144c356961f085e4bc418182a30b5607b4528408f80c61adc047817d05e6239c4748c210af62f5c37f8c250a26484c0788599128a00a42b4942515f603cc04e800f1bee37d40dc82e11bdd0bce031808f02fa0404016814305e6121c19d921301e2037402d80290e8203cc39d80d50e464c3c0b9433b85e6018c047817d02020cec3cc42f380c61adc047857b005a050c2a486cf17fa)) (q (ReplayFast.packedGroup 6 0x36a485c8403216d06962a381a480031c04000430f8f4210fa186c5412c7d0b9e2d09620841714cc10542a3955e0fea0a3d229028d0a7e35489f8853b018c52042958d26169a142c0910f6d082e293845484134df4375416ba0a23b1412c90ec819b13ac357930a815f112412c88b480c303748ac403d978a2a540568ad0803f01946de4001803e02bc3838c290d9e0d8c5e7826f0002301417388f111cd0006057801f0e0e30a41b18bcf00c200f4000406198521ff456d400185460414137801f015e1c1c614837d000231fc151854b02860d8c2868c770a922a9418a8135166201d43f7403d85460414383826f003e02bc61486cf06fa000463f854b02860d8c28684a3127224d449d8937050a037463b854926461554552873518f60c543b982eb16620ce419b820b04120a5414e829f007a54e4633403da6461cec39187350ff215242a78105090603345c7803d04a6016c03086fb026e1a6c26586a505fe1df4388816b085615dc98942f38c320bca173c01f015e1c1c6148c050fe22bb209fc26f16b502965c38734803f0a8c05783af05ce029409f836d03061c1c56d813d16b60e143a19209003e49ea175c54d0d620fe209fc2a3014a0414173850d09460a14057854f02960e949418707127624dc2a586d50dae14ec3b0801127ae2d6c02a87ad070e13c454386b106fd0296057813f014a1c1c6028adb06da004409e833a827f0a8c173850d09460a14057854f0202052c3598707126e30141b6854b0daa0e0c29d93cb0856004413d91cd0f021e1c904879702a6037425d925107ae1a3c5ad82eb18f610c463b85750a92110c21e861f0b52180409f42eb815e155463b42e7800202bc19e42a3815e522c0578b5b01be0c5c1b68011070e0eaa142c0af075e320a140c3d307aa28ca130c78d1aad04c634992a70a962b8436a8b370dd1040e3498d7f2869034634988ec815f02bc08181310a16152c34992a7286a2b8482683d1006e098435688ed01a24b7c9a0894884c31c1c1304271a86a0f4443642618d26103c1e782612a5a0db413842759f963dac1608fa884e31a4c20792a701ba09d2130d43507a221944364131820602bc000870704c21ab41d78ad3071209c44e0810511da04c40ab91bd2a7d04c6356933302620a8c0c1961c84e30db40d295c084c31c1c5698bfd06da04f41c082eb0979040e00082612b42040a130c001015e040c383826104e21c1402e870f184d09c6a96813d0d26152c36a86ed06be1c1402e82710979040e1d78917020509863828ad882071c1463e40d18a161a54aca40af8002034438388e502060a044ac80af0d261c144768260815f0a04289810306da0ebc61080af02860df45e3826f0e0a31f4366802d1652152418a8aa485030ebc0c284a11382034c2f0410386da23941428693254e0374173828104e2040a140c40f10da21ec140810285cf23ac382886d184d0a161c1836d18421c5c9618297060a1ddc93792630f020b9c4738241178d09d6abd84d0834b152401641419d96096488840d1800209d406881410e0e0abc4ac82028283034413a870717fa1c140a08c7c81a3034438386d50d26152c59c92a7055e03741c18203113622ec18283aa81a31c1c1b68275178e09bc1c183af0e0a31f48e687810f0a482439180d1005a2e040a980dd01420694594828b237e065c70641a58e3a2e3402d952f18c503465e382df0a26103c59481a501a109d612f8275075e0614914870717f909d613a825f855e097c95342758e0e2f1c1b6826f13820c3c1c183b90f02482406f815284cb0a14a9a426190da0172081c30506f24734081877f0a2e2dea12fd56904050976056929684074a9c349854b0946153c0a586d501661ba42f78b3707c105ce23080b681671b5446b40b1a9ca043c5dc401f81ba054a000c707003e0004614837d0d9e050c07283610a8e127c1d7924d0e6a48243b987f90efa1e048b2842b19062f3c13783b9056e502426284f72c6a1bec6338b8b18f5007e383830d00020db400f8adb027a58a439a8daf0709007e186800102e612ac072836d070e48a41d29283076a09bc053810d075e320c49b893b126a151c5c481530e6a1ce439d92090eb2487c39187550f020334064826504ea016c59883db016202cc00f86150c2e080c27984f704ba319a101c4b509721a1c34182cd080600943df843b0465007e130825f0346080c17d8303054a0a8c26d86b1003e4b341bf802f006a2a1a1edc51d130a378a1dac3af030905ce000830d06da0394602826f02e6239a1d5c17304c90c363838001179d09d618a8274823714ac93340a587060e24551406b8a2254e2000c06b0002046c38380a5071204f4072836d0fd2148cb1486810e6a48244768daf0f022d345f889ff142a131c3f38beb07ae175496f915d079e09d4580415783064842052c4ab075606ec05286ad245a23b43408131052a1c1c2a38ac101ca0db418a84f726b504c62898599020a1ab456240a587561c1c0dd85130a8e12ac1d7886710ca055c54f80e506da251430383b50d020c34a2484ef09c2139c05284f71582060c09981312a9654942f540a58d4e0db40728547096a1fb43d887bb0a3e1fe43c486fb014a239a186ca9f09560ebc2ea8ac109ee12d43dd8789061a27921dac6c50baa2b1c0238ac087570eac356933328a9) (ReplayFast.packedGroup 6 0x1ca63c0872920be09248464781a10a44b412690568eef536424996068e83416c7ee81d920a51ca612b825120811c9e233832b8656125a391ce7d04b2372a21dce77087639d2129c72320be41041298eb88e471c8c484824d1db11c8e84682591d7d1b5e3838a528b2316942eb877687b30174a158a30848f07046d4423f8c8242ea09fd4870dd504b62aa813f0d6e1bac123812d108e0f6411f89f50ed21d642d781c929f200ac0f0423f825a04fc35b86eb07b21a4c3488a630e5e091c38386d7078a1c8c11f859115091c76042848d1499164653187070dae287c01885910e4e1ca42d7871c847f0f142c88a5f108e17e48fc925d143e16bca2481ff12aa034c3cd80e31d4608fc78743d9827e1adc660812d87b204b43b4470fa8e227aa096c12d07b2091c3a0813f0ce21a963ac861f0d490f6639786eb025a091c349813f0ce211a43408785298e018c9af872307b22a1401888790f02287420d8eb702fe03744a291a90c3a1c3a1ecc247027e1e14375812d0d26018c39786710bf21e0c8c78b6f0c520f4441c84931cea0f6441b4785825a091c09f85f50eea1e0633887810f07187c33886a58d4a125a3c0c72f16de1d6430e88f3150a125c0188aa10e511dd650e8707142517fe3838834825b225c096826d0a4504b63bf813f0dd6091c09685970e464d7a096c12d08b30284542426f8bc21af42ff412d8efe1bac123826f08b2158ca11812c8d370e840bf412d8dde28a4ae14125825a04942784459848e463c2fc813f0ce21cbc314849308b246ac27e8e75119a1e042a587750d36372a3c0c6ef14524abc00c82168eff331c3bec7070e022992397c18d032223ca36bca450e06290a2fbc5a5291257ac542800b0eb117d64548834827f091c09f946912f6169437588891696188c8fc85f70bea23cc5428987006253e40f486d70d3104fe12385a5027e1cbc3a087778eb21da63c888f28eb306442fc8b6e8e83208413686ba8e5f148c13688968a4733a44fb413f827e091c39782470cb623cc54281f500624bf4291472f8cb609bc0fa918f018d09be25b852501160274001802726be0e7c37a413f84de175c09f8cc68a4b23cc2fc85248daf1b5c38e8a1e8de716948fc468d8d1a4802137c6f304de54ea394c09d11d21c72393cb9d25e205fa391c8f30bf214941cf86868e3b00c48c7809d010e08d2063c0c71ad51c3e32d93af092d1bce509826d13d5075629e8616839307540de81c9204d07567ee81d520b51bc65ad8bb28daf192432986b7270e44d2369c38f07362ab235bc6490c9e44e2359d57b0f5609dc57a46af8bf232ecaeb938f042d1a9628785988473003410a423584723afc11a8eb88d3708fc71342398472264a34acd750472368a063c0c71ced148e2918dbd018a35d2343c1fb0b5e573a307c60f1d5d0e161c282008c2f241438389328b4f02ac4e84247848e15560508e488a2352b4480870112750ede20d816d0475091e27f83b70cd6091c2d389f4848f02841db85110cd62a1427f855509fe0edc335852b0a22079c1238a1e8a230edc33584ff0c2e0edc0508a850a2207fc1e283cb09fa168604885a0848339f41208e268a230edc33585108a2f02441f143b78a5635441db404b809601dc09283ca89a330fc6268c3508fe3142123c24720be08fc76c4051812201421dbc517076e02841e283cb09fa47d427f84d08d0758942c6c44708ad145e1db80a109fa47d46b58e271cc6071c46c44d188ae111cb1284fc88af145c6b543b78a5607a405084ff076e164427e84d1078a58942238a1f0a2e37041208d98876f14ac0f4858d0142063433685d90b8e46ac1db83c50796222427f84970a9a111c27e845702da02d495789870a2e37046cc8dbb04821dd228bce7d1cf6145c71344fd8cea35aa1dbc0a10a5617648d58e63076e171c2c6818d147e28f441a92af0dde152c27e829c8ceb03046e5461b8f3a2f422dad20f24ba1b2c26c85b4809f01ec03f8513009d185e0f089f4838b07146da461583ba414a309c0c71f81183e0608d8283c307846df81dd221907860f081df1b6917fe6da80c11d9508ee573823b04723b622f0cdbf01823b5a2e6c1c52021074e0e98d9103c2409a0e9c1d503a636fa2d3c26d143d168e3b481d3037a36622d0c16d07c516461e587471489161625b84c9804e13222bbc4871799155614284d0848f09041238eb88a57028425b4523818e030476a451d8b42186ca3045178bca0b9a288c4d109ff192431e913c89a3287c1378a44899741140608eb88993106447944c58dd6261c34c44c38fb21b540a744bda41e1322255c5a50c1d11862d785f908b218a222ac48713dd112633080fe8887199c07f443d804e345a201c48710e10b9e46587c505cd0fee2c98d9c87f3164498e4283987a312c1ec8c3284cb0994628828316290f96a96839b17c50f6ea098c5f090231aa1e7c3cf01522eaa1e7cab5015a2a321dcc075092d02ae05480ab14310ed684a9105227e4ddc83143ab9baa37f42578e0687133bac77282291ded0e1e0108ef6870b009c4bb4383a9de066c01a812e86fb32244304379832e09e4119436d85663912187c30f0e750d8e61a83d9187d0d86a8e878d0369011e0708046867b1abc15292d2819b124c066918081970e8cb17854f01950cee358892e86733f141268f8c866f))) (q (q (ReplayFast.packedGroup 6 0x10c170824b0376093c0f88e790af201149ed81411b96398c12a8e730a560e7c469414184ae01046b540458af2167c022804104ae050435e85b90fba1d340b592fa84af5034986424f84ae0042125c08b0832465c01381fc808702bc021832b0046028435081f1015e06ec12580111cf639e42cf8d6b281a398c2bc85b90fba1d34a3682e3049e5052125c23f008602841ee8df9109a39cc1248e34808702840578e790086190473d4043814239ec05080af00460b840088e790d4207c40dd8043281a15e4020824b261915fe73d86411cf10cae323881b0fd9010e6df864100850b86147823f814239ec11f80a105c2071e69b81c71cf90b8611f80a1004602bc19581f105c2197c2aac0c31ad514ae72d834d1ce50b8601180af014208fc19581f1051218ac0dd80450a561e242cf857902821af42dc87dd0e9a51b40b5c2df05c205ac0d086ea8a5737e437581850306489c08091e50de101166df8d751b6a37042bc80450d7a0964986432b802218ac12bc1bb15e6398c6e580450afe167c35e930d0b72095c39187dd1ce64f6c3a6834d25f60b8472d423f814239ec11f80a1004600440578e790b3e1a840f8862b037615e4a0685b90fba1d346b5946d1cc60b8ca0a884d269108fe0508e7b0046028435081f1015e39e431581bb0af2010c020940d261a094c32f80c2808736fc6d18d75008636d2057c0af046b028471340af814202bc73d411182220612061ce770186372a057c023015e07cc05086a1046a18bc3798e7c846b07cc35080af0de639f437c8e730f061c8c3c283dc815f06ec31586670cba028473b8e7d0bca02bc6e581c78df21e0c73941c1846a3712011c1c100461bac41b8584808715e402140238382071c2aa8023047e03042c8423f8642030635b823f2179008e2c6855503820304011413f9f363b0442590b4818319c43b480c110b6002c35240c18dd61a4c33884b701160274a47800b0eb2187c2d6832a804715540e381c10f6e008c6cc904501823dfc75c93c32c4a0f12011c6150382071c2aa80230f6e0f2c1e2813f09fa044e9e19624804704b437587b70c5642f46d490bb0af214acaa58f230b3e01041e590a70d7a044c59885b9261a25bc2a187e302fa1c6453a8683004516362aa81c7038219ac3f685f7038e0c822aac1c7038215542c685f70b4a1cbc375868b0d221da42fc88670eb117de27f812d0b9b1bac3408693165e150c59245918dd61a4c34087fb165516360e081c70aaa16342fb88f30bf2164432d872f07960f1429283a102fe1d4c4a24591825a000443b85908b1b18542aa81c7038217340e0866d0baa18ac37594870b1a125a2e6c6750b991a0e09e8b208ceb04b437586932a96018c0728f228b9b1fd43754555838e07042aa832109fe1694a0144ff89fe173485e45558aaa19d432d8869018d19d643285550c56071c0e088690f6e0f141e586830ce921a6a44861490cb1854a448d6a8aab07042aa4615838214aa027c6bf0d82013a0dec1bd1fed013e96a804e8b9b18bc85f41d1a08a18546cc41c783a2071c2e68d990382411482981df1aa2416a2e6c1c1038e185482241c783a2070443281c58b9a071c0e245cd9b52072c85341d1838217348228fdd03a2414a2e6c1c1037a17347fb41bd837e06f485342478b46091c7fb48678a7a21fa432c02b10b753e437547e99b3a35442cb86c48383070414646b59ed23dfc0df8fb484af095c12a8e7d1a6e372a0e0c7e901421e4435080111c4e18ac0e08e730df239f432e8d3715e6372c2bf804504aa1ad20e0c0a10f0a07023f4c7910382028442d865f0fd1216e05086a10382219421d8d8d10b64e0c9ed8005211228a2432c1c10142389c350885b1a6e372c3c28e7304aa2efc37f8bba90b7070441fc0a10fd339f43bac7850df239ca36bc77507ba00043818bae8c9b193452a41c183820a42326c001187d07063c8883f038219740e141c18142070436b800110b619a42ea864d0fd228042468c3c8daf193436b8a3e838302840e0885b8cce070a0e0c77f000219a441c843b285e389c6b581c11c25211e080817a907f1bac3db87f58d261fd241ccc3d0dfe310241bc02b29f1208624b86688ffb31440008a628ff727d459780e50a8e13d40a9c15322ee12d2387c70f00022c5c3818b148feb1c3c0008b13162a017c58847f18e521bc23f7c5c300ff1b2c287807e8c9b070c3268443285e10ea3f6c7ed227218bc89d47ed8c6a190489e45778aee2ef23f4cf3b22151d0649887071205123e247885a8c9b193477490528c9b19340e09113202119366c881bf1b69191e32391350c8244ca323c6470c9a44e235ac6b5261a070e3a081c3221a06fc8134065963601944b440438d7a010a125c24b049f0efc9a4424b849e092a2bfc5790afe40a2127c24f1d72092475f424f84aa093c82047e785660b2c798424b9da2415c12590848f9348b44a2807e8387070c3a041cd839a409c6c881e3202107360e681d703b236fa3e2caf50e0e2be23dfc8bb0e0e22ba0e6d10d03b636d20e1c1cd038640423dbcb6916311e763918e268f3747048a48557033d1e6673e8e27049a38d2394c25306731ca44268338887710ec73d4789a276096476b4787a45e29a423384968f0b0efc6fc41b3836206cc00694968f0721346fc47818b3206e219cc3391efd) (ReplayFast.packedGroup 6 0x2ef45e6812d1791023e73e802304a6528c0248011011e509c31d857683b70ce4a5141bf8d46023c293853523d1027e3458208811f182c2f886a280b3023c19c802300620a240508665011e027c5578058813f0ce4378408f8062008c33280a1155e0a2412986f104a600c401180598f7e181c304925d047100c6018807c8093163cafe4031851a0044011866500621ca457c80a1284e121c57b4031809206fc47c8111022600c401183cb078a016404f83b70c7a548c0e084490aee023a0dfc0490d6a0efc0df86f900b1074e39494a2837f441c82b81bf204106f637f89ca8063008c018807d814223e2024c07d0e1e0a2c47c807d022206f402481c983821b5a0dec113022210f4047809f04ca194c243864c813f06f4822407d851601f43e287ab028101f6011828b022619840888607013e00440e0925b004e2abc3df86f10baa35044a2807c82834114834824d217d04b62a084f5111d023e85c808f20b1044e0e49045283642ea088c2470b46411204fc01124b6021c935824713fa3f72041d20f25fd016682f902b037e4442018c6630385008e02c80a1096e2a14018812d0046566c27f808302260164096803100460284542959b09fe04442e684b710b6000c0158d19013d044602c812d0062008c0508a852b3613fc04184b70222044e0f38235079616841e241118062016401180a1150a566c27f861b064209b472440c784761daa060c5ab0b62170c9df8384810700046288083190502be029816d2a21027e0f090bb214e078c6d4409d83a63fdc6d481db2175020e12586ea8063008c0188059013a020c1e280a103ce027c1e581130469027e04e8023022216bc018805903d21abc02c8a85013e027601181110062016425b85250b5e0f141cf80c0806301640578671004604440188461010602740f394d50469027604180af00b21614100403180460164057867102222a1440e808311e600c40f385af025a00040c786eb10f2165c04e92af018e350437781b90a962bec0a08b6f1542584a0a0c8f30de24eac6d38ed3114a18a42f0826f0d2a124c462413fa4ba5122041c0230222513c02c85af0106355c11a40838046020c08840af8222196c09f85d70ba2016401181e911e614942fc81ef0b5e063ca2d8511104a15d4293944503720cf402c80230306145c057413f82220164011944f027e12ac11a413f8222196c01185af031e04fca2d8d19288a004c2938824827f0164a4488f28223016433580a10046016425b81e910b6000c68c409f8062008c0f4809f1a310166011813f00b2566c41f8059051d030e49f8b6a80b3030c011813f051201648c787d51a6e4f6c941814080b3008c09f91a300b240a4887913d056643ac17886f922550166011813f0186016416f81ed00220a2431581bb2346028473e8af31cc615e42ce86bd0b721f843b8811125e2069a088c77f00020c9c0888df88283060c6fc4059818604fc011840d0f5a004431581eb03da06ec8d1824f0372000c00680591a8208548c184671cfa2bcc73185590bc615e42ce86bd0b721f7c3f087a50f82050433480c70e4d093e09f802301861eb400882890c5607b40dd91a30ac2166c2d985b126e2119c73e8af31cc617942bc86bd0b721f7c3f087a50f82050411cd333034f06146fc41418186004401181ed027e468c5798e630d7a0a2431582630de21dfc00086051892097438640c3851a008c09f80c30b5e575c9c140c3818605020b5c5570ab208e40da4141804604fc145866903661eb43d186eb028206d40068211042a05ac3c393aa82831bac33487ad0aae15842b1821302d61e1c34c40c3827e008c3d186671a3205046a080c28283008c4608d411ad504fe05080230d42079409f81b50006066a09fc6a10aae0672060cd410371020e2d78d410369010e97885c30371008e0608e270182417402190450c9204b400080230376050409f81fb29aa50f40414141828204fa041d0452082087c75c81c1050e020a09fc0230182366402181f900624bf406080430995031e84486ee8183010c0508a85018e18ac27f86f30181031e02180a1150a04fc0d38285018d05ae2a58a28818f031c0b541a7818e010c05080230376069a063c043014212dc09f802303ea0f2c1e2824f046a58942238e49018e4e7c22b424f80860284127813f096e008c1e583c52c4a111c0fa8e49018e196c22b424f8046010c05084b703ea08d627e8e488283010c11a8022827f010c0968023027e028425b8c83028207d406086eb0ffa0004125cc3f0d2608fe02f8c4c828304fc0508c8300862a143978023047e13fc06085f90b4a174c0a0423f827e02846418043004607fc0968001187e12dc542872f0b96176c8d5843b1ad61254223812d0002241437586930eb22dbc62685e306c642dc1739130846b07d426441418a7a15bc5b7413f80860284011813f028206ec11a41a7834e392211ac66b150a19c4502862b0469069e73c8e7b1b9650342bc81a6846b12dc20b8e491cea39e46e5940d0af905060218141027f010c05080230bb212dc0fa81c70cb618ac0dd8497088e115c85e8da9217e179428e86f904b204fa0e3c0c71c9105ae021814183fe008a057c60f1f3501168f284ef2891010e11a80af0046010c125857f004602bc021824b038e008c0578043049639ec01180af047e)) (q (ReplayFast.packedGroup 6 0x15430b86c50d2601240298043031e23e42f9925d02e501561e28285079602bc47c401f809606fc8e38aa10d5a00c40d68201004603040248053031e007c17486d7017223e46ca93b3093a023c5578295255e00cc02a87470c260cdc61a4055809205a402a86e1244a061202ac54d00aa020c2f8845e803f012c0df91c7154200c40d6820100460304024818f05d202e447c80af093a4bb43a3808f2afa30d400f89b0837f00c4025805303d2010c01180c1018f4ed40d340c180a60f141e585a1015e05b447c81e9008605fa05cc5f3043202e40f084bc80ff1b6c37091d0809b355c2d8804d1a32010c03f404b806206fc025805983d608340508e7d0eea0a2a025c031037e008c02c804b1aae16bc00880c71aae155c64591f7014223e411d83c480970164011801100960304063c6f1018e52649cd40c1806206fc0f780c1009619bc0118607078a0f2c05081e7009a23e43ec806f0f5a0e84a9383b902fd012e01180c10cae028402540c180b2320c0df83cb078a08e402c80232946031ca4c804b0d4612748ca80750d35016601881bf009a008c02c8d5723ee34642b281c680b300c40df804d031e008c0f781e7008607e414080c10c0e5604094824100b20722060c031037e01340f7804303ce08d40608385154206e211ac1bf0062008c0fc82810092079c0c788f9009617cc24e925d277d07e602681ef00861b140f3818f0bda16bc343920f1542002c03c41c9823e23e20dfc0a1004606fc11a86650aa906fe05080310046155440481c9037d04a60248128838f063c02481c724ba1fba062c1f91fda10140624241a66648b41c241f983f236a20b9c6cb0a1e05ca11dc06f036508e60118031041316bc2f6862283f700043be41f99b46086c6c840c5a046031485b41d58dfe30da0e4c18f0bda16bc43e8b4b0ae9071e90786c4824b049442041c398c2319463a846b18f107060008a6481b3036415341738ffa1c1c49084d081071d0430b808282c7483c3e340b983aa411a018c0b9004600c409fc5ed027d050662b83da827f280c31140b9804604fc48d80b8827f008c01886590022028492d80230cae34dc32c804a817300c401186590cae02e2096cb0f0e0e2c7a092c00111fd031610d908680e70f4c1ea81728097012c6e540518be6130a025ce49018a39da018c0310046510c140804b0be606440398023006217cc9b8944300a21e74a514073809201ca089c8390e021c1c63b4051804600c402881118b2646cc08f4059801a4e4a028c04b00a207ec02580510046182401885f30322044402c8215003204fca10405980b2008a088c051009602840898e49048232fa028c0230c12012c01885f303221994557805100e716d43624051a88617cc028828926e21e743784051a88617cc9b881c30f3a32fa025c0230062012c0b1942d29aa3544127404b804600c40e480230cc22abc331812d00a200c42f981910096171c2ec8285042a0034002801505460ffc01185f30cc60854002800d00225264a4181910b0e15d425383cb00f2049433b867b072d01be1cf92ee8097008c3308aaf025a014401881410046198c00885f3022232a4a41942f0322070420a841f0b8a01cc0378a0d009613c433b806303a24d5c6fc41c1a1de08520a0c5f328420852096c12d0046161c8d28030825b04b40288031004617cc0c885870cc22abc92e85d7004617cc0c887c8825b0144011803119061984a17812d0b8e17646418191004614441bf8a0d02221dfc0008e771cea20e42438282825b008c641866300a21edc01882090223022c935405182c607e40e0812d02c604440a080230062526402881c68393161c8d24051804652642c385f3032208d424e84992c021724209854d094e07242788051078907862b781d48383058c096811103f21c3a096c163025a008a0a0c14102c604440fc95f282c7008c01885f323e105060118663025b198405cc0a1038d01662f99499042a024411a403982820702018c0310046246c0b1812d004600c42c9818d03c208e49da86c514d246bc3458003000a002c01c805917b617c424e845f0172155211cc1e1025a176c01881f302c6028412341c98d52219c92e4163804600c40b1812d29964f3a0e2c5d70baa01ea0b1c12d006207140e4802b02c5072611c8031038a07fc0ed41c5825a08e4018823b039207140fa85db049507160188d5104760712125c313048f12740e341c584720714387423b825a08e401180310bae1984a49823a847304b401881e103e61b140118593031a2bf400587ff0b6904b601882470259070685f86352175050631e864f227504b611c81c1006204b418981c7028239f431e8499088e092a0a0c1c104720504a5141d19bc239d42578e7e838b07140e84239806208e4123c02b15f908e61238239038207fa127c661038d08e61238023006208e42c9819f0f3200ac96d8cbe849739f47138e351ad617a417342478046198401881c1047208ee6a881c68473008c9da80308413004413b8e4883a74e644e441c183a607040f0c03103b74f3c01141c185121fc2096c1c12945023e047863b0ca642fa047d0b90c7a44da018c03100f9016653590470b6900c6011803100b202840088e7d011e076c02480a704c65434305856b052a078419c812c83c318d431d9427093a176c73c412d8aee) (q (ReplayFast.packedGroup 6 0x7bca9b80cc82930d9c0a189110f9e482499181128207152c349943515c20f444a240f580fa029405785430002320c953869301ba23b419294dc814b02bc05289b900be044a052c0af028601f4000851301ea040c8e5836702922f8401680a5264505261b385d50286150c27a940901ca58a4340873924124b7c90f87cf09d612e49ae83d708d21082081c0af0286150c000817306ce040c000962924121f3c106410382d20fcc01640f5815e01f4000891701ea1a044768a7d29b903d621c891681970ca41ba9519003d0326219854b09461754953869301ea02fc570874880cf09b403340bf803a0f4442840af819202bc065807d15be05f40808011048602fc37f8bdd0206043e1448c0682070e0c2ca8b0c817f2b7c0be80bf298e2002064c07d019602bc0be801106d2007c05f81010a861bfc0648b99111a043c12c40bf95be05f408082430a2603c411b859904fa207c00183bb017d03261928a7d01ba49e403140bf82fa03c49098029020205d408381790a7203cc0a48893020502be03e8adf02fa040405f80af0776090c008801f06d206c407887e904fa5002057c0bf083601f40be8101015e06fc00840af817e106c03e817d020204dc097850d15f607340578010817f01f4080817d0a8605d40bc813b014e069c13180bf00b6032438f920916a2004205fc07d02fa041c0658adf0202459c3d781b129460a5c1c580be834f57a403e41558c5a432a07ac6ab25d1032e03e817d02020e8c0bc810715be1e3408b80cb2c2e0f22065c3a300fa2b7c0be810123fa05e406581b12946004498281cd02a903160be83a315be041c08b850d267a569c22d407d800201f4062825f0a02037c0d3826f01ea1cac151d20927c21ed212fc0c5000201f413340c580fa069c18980c504be037c0c285bc818b0a8c24384a101890c4e0d3800100fa150c409899501060c944d08203135a017c4d541a780fa0614914829e80fb01f406f81a70a0200441b893e1003e1ce4904806924be1f3c07a92450b7a128437f8bf4834f069c1d1801106e2007c03493e300220dc400f80690746116a0d3c2e100fa0c4c0d3801f063f0d9c0d8c7030361069e06f810d074614042a1835f00d2217400892350e7604ec3aa9175092206c41e481a70463528c13182308627051c034826485e34d7c14482da85cf143c4f14003881e175c14495cf0b2e46bc11b80030372532a03ec07d05c30dcc132c01f025b0dc4008407d80fa13e403e812d0a861b3c37f8011094209944cf888d021e2bb2096c07d0a861bfc170812d0022223439a877304b22642096c10d0746153c28586ad0d9a04b418142e1ab4206f203ec06300fa017c4d1407d86ce01f400f42a38a0200046cd88270fa2217c5e9429f80021ed41ba828786e2007a142c6a707322e5a141c721169109be37f8be684cf1bfc4d94265871e267a12cc6cf0645023e000808e83870c642e74053ab8a014a0a0c1410385095e16287e6841714b410542538d521a32127c6d1053d04ae014812a82731b6409c424b89ce29da123c2cd12450906456889c8207152c0814203855e080a11dd2571c4108e692d84452b9106c637f8c2a821732340d8810b261108d61b4801e84331d5439d420d82e64c940fcc911185907be37f8c4883cf210c000890083c32f8c0008a2c83b7207c222844e839b040413e914b025d07260bb907c838f2adc00089dc837f09f405741a782f24c14010417389ea51e20b4d547005904b6251850b10c103e61de83bb0edd031e2a0888e818b069400089ab17be00b460484fb01ea492494040c1827a58a490180ce8127152404940b981423752057c2671be502769018b668127180c220408f862e0c144a3408381ba4a9c490407f8a0e037c18f858280fb018c0698069014203946ea40658d5a04141804059956200044eb4055872a37ea029c5cf22ad012e18f8aba8047008c720403980722582021c0f9027a151c070924b253d00e61ca89a8806300846c340239c3e088c74e401f8062007c02c8022806702ec1f1809308bd008e0118039003e1964019804b2886010c37880a11cfa37e471a884d04a239ca021c039003e00c401186590cca2abc303818f0066251405081a68073007c14780338066012c011801f288600c48f080390cca0a246468011014235ac73c9427080e010c73c81cd1cc61af45988487164d010e91792f1039a2c7c24380648073008c00f8031041220fa019c031003e008c0f293ce803f00c4025801f0066010c0298d19289e00e433787a30eee23e201cc031003e012c0118033007247042b291f700a634640e38c82808747042ab8c8a8073249402a40338062007c02580531a3200e4a27818f0046010ca499499013a1edc38788810cde004401980c52766124c09640438096008c021944311f1010e00f81da8073007c02580310f46323405088f9173a1e6a00fc04b0046007ca21807c803f007c189804a803f007c025801100724e6c378403987960f140b6914915f9007e01180310096007c01c840f00a6010c0f386db0dc2510c8c3926b11f1010e36687808073007c2eb82010062012c02980430072031c0114039803e175c018804b00a60f2c0218027878a05b40bf401f8062012c00f81ef0d8a063c011803928d6009c45c807e807300c400f81ef004607e401c804b03ce) (ReplayFast.packedGroup 6 0x73410a91d312f636340b5800d000a2beca7a813500f60fac0de41bf8072004403495c9077e0a2428c801f006215ec0828a0f04224c149ed92ef0a9600342b080b3036a073418184eb22de06f605581999b8e08b46e84039806200447cb8039003e0f2c14481990fb25234a4881b19bda08b4701419987960a240508df104420e0c6f6403980623e5c0828011007203bc0ac819903c62d5c40540ef8dc602846f68df7059a381a01cc011070611b4087403181de00440de835f00d200e401881b12b4202cc03180d313a6038c1c3948d1ba900c601c81bd00d203bc0088031037e0e8c0868177020e078e405876f1a820a241b041bf82b20664010876f1ee63f24144828483330564a46844f0512250a0acc3bb0a1203e2018c06908da056401883bb180d00c623680211f92221417894ef234e1d6c01881e31fa505661d19235246614e417894e0807300e445181bd0dce1b8c2298063279e06648d69513234201a41d54039814203bc3ec81bd0dc618040348011037e09bc0ac87d9180e0eec144866322e237ec6fb803906361d6a137c6c50cc6301a0dfc0ef037a01a41af81b12b4202cc03180d313a6038c5b6806780ce3bba0d8c0c7019201842a180df0362481403e41bd837a007c0df80ef014209bc3c8846d05122a12137c01f014206f407786a104224bbc00a86c30ad2476411f41bd81de1f6413780a111f2007c0df80ef0fb209bc14486630cca19641328011014206f41df8800837f03bc00881bf2b4202cc38182a484df007c077879115fa001c137828903e607940df809f258a4764a82426f973a05fc1e541d99bb212bc71c41bd803e509c22a81bd1c1638cc0ec8e3c837b088470f86f91c2903beb0d826f0daa0dcc1cf961b02960d64941810d05c21ab4ad0842f0606018c07781bd0f46274c3408aa102e6564a152c36514710a8e1e481eb04b10986082826104b10a160cb875a81df0e7c1b9935f1f2e05fc077826e817304141cf837326be1ab4ad785130b3202e4181893f036909be36a8373073e153c0a59283067a0d648e994430f5a156426240e98a1a03a2136d5c908322a6a12fd4011bf10976676830081d303a4a994259820a203417d4109a7724eec08482fe84af269cae08aaa849f04f4574938a847f510412b82c705623bfa0fcc53d016624ca081c55d0aca15cc2b5879481ff040c75b80dd05a20b1c09a8d5101fe405a056c5a7015602b44ec41b1a946058444f8391036107be081935c83ab1ebc60241d389ea0c3452b41cd886e27720dfc0c7063e0d9c0a441bd8d8a0bdc437897b05cd01363568513020a23b459683030d16543c02641a78a1a466417694f9054105e64a38061133505d67cb873082e7100c2478c65090631d20b4c5cb2b1d058603e95f88293309c37e8c288207121c2488a54819306f40e940c7818e0f9c53240c78dfe1bf45314057854a015a007d1bd2336003c09a40c19eca0ad47b340b385c200440a480c7027a02cc0318543019202a40b080c10205052607a806281830e441b280c08207121c60f40c78166018c37f80c681eb0dc4aef40c980be2efa063c061100502ce17080b28173144c1cf86ad020a1b34181804d809a04d2059c2650166031c289859900c60394034873115de093c05c801115f625d43f5821122960dfc405400f801e2452059c2e100c6018405980c70a26032434088ed25161b141d6801106e2007c0348137294a0f22064c13d01ca13d42a19409096a3adc3d884911b5e59145d240b380c601840648681018e144c476928b075a018c0308543002203d41b89209003e1f3c0348ae3026e0f2405980750519032607284f500c2502475b84911559031e03180e500c205fc2de40b38e062b0a057c7cf241204f439940a585924e9a03ec6ff0e062b72035d62d0b821512033c2cd1dc9018603080af00fa153c00086ff00ce152c28680a50166303c62386d527ae1ed43b08113090e031c249806b1c32065c3db40c7815e02cc000811303de1bc43d5825c816701f4033854b014a554c00080af00c21c0c28684a30202153c34980b302961b54101853b031e005c0c6856d120623d421a85d5081e121c249887505161132059c00111be032460640a5800201f405780610dfe1c0c033850d0946152c2a78543014a303c0ea814b0daa2b8c29d87b50f9e10ac904879727c2037425d83d722a63102052c0b311be040c6064067814a019c06381490142121c057807d00022eb43d5825d1886124c035828b1c9d052602f80a4818f029438180af02e9029637f80af000231040168067015e01f4000814923962f7c5d480a5112630e2033c6ff015e00040b4806700be313a033c0af02d2000402f8bad015e00040b48173264a01f4381817500be23f461888fb0fae1c943e687a9090e0bcc0338c43162625142eb861d086229a423387ab014e031a0bac001047d05a601680af000207e407282a30f9d052638180af0c9903d607293e0819b589c259840e814b11ec056861926ba1f343d487f908a2146c1424061815e000405280610dfe241a030c07d0002029405793c906ce050c2a192c30ef61cf40668061254d03360008543244223ea052c07d014a143425180af028604042a78543000203d408194ad06ce05240ea84330226121c991873524121dcc3e7855109821b3c9618b6504de))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc00883bb003a009c43982890e0623ba013c38f077601a40c681930bb900760c6818f0326065c183901308123f6a00cc011003e365c0c8818d032650a40c682b105723842009c17d0e061bfc0068a6700062b7c08088451606090c51c8011174e03c4909805d052e477c83a83bb046e09f4418400b8306202a001c003001624ec48e8849017a003403088dd035621aa005c56b0ade15cc2b2855d0a7a03b404d80af0a96002c00c855d0022505c0098077004e195c3a9883b003a46bc11c4027815e0a0401382af0169009e1408aaf00ee505c00880af003a040c40c802707950076057854b016e15341e8800b07aa129437192eb054256ec25f4013a82e0044057854b0016007400c85650aba004c514949501fe0a2435d8073036a067c0aa8a87022e224418e8a6c817b000c28240af800602bc05e8848815f026c03180b3015d02fe1d08b54815f000c49d80f50021026e001851080e702dc1ea83d300e5000e00181e70e0e026c001885900c220d204dc09b0a02000c1e88707286a23f447b9325015e20d204dc003017e2054000880680070f44a1a80e70016006404d80b707aa15ac1e98215000601ce3a980b5029a119a001c56b00320854005809b00221574039800301fe0a240cf80e900f30f044054003800601de3328659155d000e2b58019042a02fc00585650aba46bc03b85d700062a844bb40778d7602fc05b800b0aca004c03b81b5047a0454249866100f104560098565036a002c05f8077155e4e5c17480798f960472039c56b00320854005809b002202fc2b2855d00260e8c0dc8115029a01cc9cb816d00f2532c0cf81550cb2207a0aac0ff077603a20a6c6570cbe03fa08ac3a10016006404d8011017e02dc2a683d5094a15740098aaf05022d740b780792996067c08183bb25d60912081c0190472199407440ff8022002c2ae91af048902fe08183d1286a03fc0058013017e2d840979449038a039e073856b0ade15cc2b2855d03f1040e1e894350a2602dc2a694b90ad615bc2b985650aba079c08185f5000221644648b670a7a36bc48287cd022a083207fc0ff02fa040e0f380610bfd03fe0c180b70a9a52e4005856f003a157403482ab235e02fc07dc23f003d03a62b58019042a1a82073c56f0205031607d937e81770f446c6829480fb098c03e80aa81331ff43018081987a0004529405b81fe0264251850d020a0314a9b85310a5e153c1fb80e905d61ac42b08557009a46bc006839f06e60cec1ac830326e251342d785ab051a0204a4d8cb50cca109c02d814d1682321412d85a717822a441d88bba813303140aa800d0946143408295370a6214b42a780e905d6158402692ef0176227c050809901ce49ec1df8cae81cf1ac42b385650ac60414073950f28e5055606284a30a1a0414a9b82eb0a9e0ea405d8a8b19860cbc1e740c5818a03fe07f828b01d1031607f80e90d62158c02681050a1a03141df8155267a09749a140c5801a03142a580ff034e143425181050d62013418191fb0b6616aca768c87168202840a64155877e57549a140ff81d21ac42b18105035a0cec18080ff077e575493d40ff81fe1ac408281ad06023e1c19d40ff81d20a3c2b28567266e00e2040c0811aaa3212077d45514e103a607f86b1020a14342a584a301d247ec2d781ad0b5614bc0d3944b02aa1b2437487b700d203ba0aac6930dc619acaf940e981fe0414358856306060c0419f950f24f60ef4a3b80ff0d620414181856306020cfca8780e881ff1ac42b18561009a041428684a3103203fc181830102aa54dc2d484f1119e0ff40b5834d128105ae2b385650a1a152c251925b15360fe415084bb0db6039c4b141558d620414251850d01fe0c04181801129063424680834d23dd03fe35891fb035a0df468e808081d3128c2869537009a152caab40cf819e431c867863121a1033e06786430c6e4352067c155219102ae8a0863f0c96451a03ec6390ca2451203dc69319050136082854b01d100e6132877e8063521464d400d802200c4006803906be0dcc0348175018e02cc03088190a1a49ec03e933d01ba039c38987351b5e01340508057077607ac130405783b622cc3ec881e809b143440c854b00d205d41b9801104b20ddc1dd8159019e528caa480a7229e3e1201cc00d0062041400f80390166018c063851325e223b434080fe80730034ad0803384ca031a006c031020a15ec01c8069001a1824050807b009a0e7c36a842f0d3a553417880b90cca19643a9837f0d620bfc18185b3035e00cc23280570f5a047c3c58351015605ac4c386f9196905ae034869915f61f6a055c14d0166018c34c8afb07da07340558edf1db612bc752414d8a1a32b202bd54d0daa0d64294814d01d255c2026c07b001a028401c8069006215ec08287d911f20a241df86650cb258bc026875300ae128c506850d06fe1ac418185b310c232d437c8cac80f700e403480310af6206403d935f073e4ad402bc0b300ad01ee01c80690f21015e0e686ff00c602cc51d81d31441003601c806900620044375800d01421e44913935f05120e7c290919127b619ac6a881e92a0a4b32006c0a1007201a401880112b920a241df800d01720132006c039002201a4ae483bf051200c428c87ad29361bac444801f0af604140df86d500ae261c05993ab0d32) (ReplayFast.packedGroup 6 0x84497780950dca14ec26f95ff0d460064675409b89d2139c17f8a8909c901fe8ca930527b65234a7586a300323862039c027003600441dd86e50dba01dc03f948d1c1e01cc6eb407f80220eec03b9195178610a464c8b9080ef01dc5e1851506da391a03bc2f516bd01ce15a8e1080db08a472240278036009c2a58a4f0dd1012653f888b114e39c41608e10804f205c57d821080370dcc36f86e70dc6006c2f9942d06aa4654222860b116e253c6d587648037009c00d80690dc60dcc300804900da23b4039807700fe205c06380af029101fe03b83bb00d2012403680730dc60044476937d06e64764a878b5722c204bc03180c705460394af981971bad01de034804900da01cc371801111da4df41b9802700fe4764a878b570816005c0a494a3059e0b341028efa80db0dcc9be82a90092009c03486e30dce1b7c039881700fe0eec04d807700da02ca03bc0030dc601241b9937d055201a4039807f0776205c06e8027003618040048b03018e01dc0a440b394e6397473282b31c29026e2a78a73014232ba03fc01101420272039d5132c86228a036c8bd27e5012603f807300da009c00d86e306e6280c024889f0135012636280492c7221ba04dc35f016501fe03993cf00da009c00886e306e64df41548a73102e026c06992550776128408c95f280e701b4013801b0dc61b9c1b9937d00120d7c03984a923b20aa406d889f00fe02ce0638161095a032203fc00314d621bc26b85ee80e7009c00886e306e601fc51b8a1d040a0594a898073018d01fe1b9806d004e227c00d86e30dce18041af854900fe095c0398817013602be06e80778022050c03b82192add01b6013806900221b8c1b9937d140601b40578a3712a6031c0a386c5055228b42ed8073052e0c240b88b79212d02be1b9802700d2004405783a3028e041c0a481172946082410280a11c821be471b40af8dc61b9c1b9937d055202bc03fd3b52a2601fc03180e5065902be1b9937d0552006c00880270dc6180403980c90292037c0a1956f0e761d5403b809b8022205c92a809c80ef0d7c118801080e7221c40b406da6fa0dcc013801b279e01b42a4807300d20d7c91a81472be604ec38d80c880e700449be8373004e4f3c036860106be01cc61389a71612037c0cb827904662d0c3ab4073803600449be8373004e4f3c0368601028601cc1af805d02f22c0406f819704f255bc10c823280e70d7c96187170eba1de44e3896d0eaa18f40cb823280db01a40088a63146e031c4f98147032e09e41548a2d052e0e3c7f983bb2011009e00180690dc60dcc9be8009001a0aa4013807300c601dc9da9513279e228c002800700da274c071832c80ef01cc013837326fa003415486e30dce2ccc009881715f657dc0638049244a182c27084e70bdd01ce05086e70dc61b7c008809b0eda0f842f9916101ba01dc03f84a3004e0dcc9be800d05521c0c51c805d052e0e3441883bb00e502765a288308137009c1b9937d001a0aa4034809b0e1212841ec895714de28ea04dc00d14720174537895480ef009c38189df002612840634027801a006c00886e30dce0dcc300835f01660184013805d090a01dc54b8143104e256c8b082a101ba0f5c187956e80ef150409e93230e7648243d087cf087e15441eb84f31009009e1b986e300364df400682a90dce02cc03f8703004d01ce72e8d4b27e63cca013c06100d20d7c0138377102e037403984cd155901ce030801102860a5cab787351b5e1dcc9438333040a2a4a013c0610da609d200dc06906e64df4013801b077601cc16f82a900ee31d460e8061052e475c5644077877601a4371870300ed01fea89956480ef306c14b875d0e2e1bf41c789bb0c7618d463b90f321ea4894221932080e7006c1dd86e3140601cc3818bf10dfa31dc43780490d8a4a2c17b84d509ae13640f691e68037009c03486e306e60d7c00d80730e062fc437e8c7711da051cad0889f13762b1c0d295c080e731d4006805c8037009c371837326fa0d7c16f82a9003631d460e80b300c2134c56480731379006e00d829700ed006e00d80778e06306a00dc70300221f6400d8bba80e703f41c6862122c1009e52a870314a5006e13480728033006c00c847108f631d200dc47d09121244635401998f2121c63640178476395a004c077002e02bc4638019001223ec41980e500c2236c42b40098012005c03b88330032018442b80af118e026c483818d03261a4c04e807e8013005c03b88330032018442b80af118e026c483801b0012063c0c980eb010606040138eed05ca3b9a057c01700ee026c4838019031a006c0048193265a204c280883301d6020c030854310ae06049b68eed1dca0d7c159889481371bfc00c407fa2c20374389835f072d01de383801880e708148324027802e204c419802700fe241a013c0171066006c00480eb1026204495388fa803b153c29d4019824a005e00e801900d20dcc00888eb004e000c00885710ada064400d8009002e157c0c983bb0f3e234414b93291175007600c806906e600440c68193001a0074461882b00c2213c01383bb072a1772013c18d002e365c0ed401d803201a40088191031a064c00e83c9004e0a5c6cb8830804f0ddc034837306be00440c8818d002e20bc03080b310a6152c07e84b101f2076c06e8bb6803b)) (q (ReplayFast.packedGroup 6 0x1c1c067808f065202ec0af83af03c21ab41d48109020a2cb418181390e0a022209cc6ad11da4bc499996111a310426047832902be0ebc1d4837b0002254c0c083171f6d033e38081c0811f07ec04780cf02121c1c3568105026e09cc28988ed25e200041d78705009a004437186cd170627cc18a80a1112104deac48300821302ec1d7870703c1033e067808f8e0e023a067c707019e002438281fb02060222067c70702be00041d7818112a62974069831701c63bba05dc30507020b7c0af83af03060e9a055c5790b3e073c2dd40a59816023e0008a36810b023c4a58309144901f609c814e80f7033c03e8645015501761af808109ea01743838581147d01763838ab2804f1c1c14e401380f60224006805d014a009c03180bb0026277c07e839b1982021400f837300ae28e408481450e39021600989df001a01741cd80fd0d4e00441af8085021227d4075830704ee065c0748ff5077e404a084c5db2c4e140c3624085ab32296c29f84f5093e2934571848d0f9a02146d787f90f7a147c0b386fb07de029c306849d08c902ee03d8089014a009c0318955001a017427a80c524be1f440f7402780f6022400680a5108a3304129850b254e50d4ad78761229a009c05d40a580220dc400f801b00f702c4522804d181a1b3c1b381430112150c0308ab9123e1cdc641805d136223b406886812c7a3132026c0b1148a1b54026805d0d4e02240308ab9027a03f495c839b0dfe1d0c3a28c552412498c03d8c4d09ea1fcc052962880f7152c953869301ba1bb41af84cc809b02c409b80b1148a01344d8808900c201ec55c837710221284626407b8d5a02c4522804d00c22ae403d854b0d26142c084407b936229146268811073a2ec2026c0b1148a013403d8c830d2620f4044806103050136026807b811223b405886ff18a90136058804d0d020e9455c8bb100f602c4522813d189a02245be87b11b5e5912026c105148a03740728c4d0a1a152c953804d00b61a5c25d813502762c5c0cf91f31aae0a44212413b80ea490209bcc550dfe0222058c70701132f343fe808906ee298c63a8011026e01741cf8c270d9e02c209bc13715b2298c09e82bb18e904de0448a630ffa006c00883a1046a309a044c7fd0022298c1b8801f06e601a416d8c270d9e298c0a1801106e2098c5e68393040a539c3bc877b0eaa4834117935315b205dc0e48e37059602244a64131a35e0aac01592cc825322fc094821d043633fa094cd35044233ca08cc1d50f5e25f208bce45043a38c2075c0570f2102fe0e8882904563a3c74f84af1bcd01ce36a80be80af0dcc034805500ae00449e791c329222fb202bc06900220dcc050805680ab01cc0348373077603ac02a8117001a227c2ee411780aa03ac05083bb00d20dcc2ee801115e2065c6f6405581d601a41b981190cf201548ef806680ab046433c85690ac602841dd807300d20dcc006811704b2243c10989cf1f4245c4614805515b5045e08c867901d60eec034837300ce034c2a58116823303ac050806906e600448ec950f002a019c3718211101503ae0508373033a066cab180ea822f477c069897301ae4eec26e8360820f1f64ae186e880e70284034837300e60eec0bb807300d20dcc1dd810701d6045c3718119016a383a08cc07300d20dcc1dd810701d6045c3718119023b02d4051411980e601a41b983bb020e03ac08b86e305660adc7ba411780d2273a075c069233246fc8d39555070610443628063065a039407189ed12a501ce1b9801101d646649e7819d033655548df94910822156c003806323b201cc582807881d70dcc03480eb00221f6422740eb80d225e2044cb57005e452c97e80eb01125282083c10708b60a9a036c2bf00da397a001c0030251045600181628207000c09840ff8006251207cc003160503de001824a81eb000c1bf40f18006483a076c0030ae903a615e82d30d3e2d1a073c0e7045a35bc0eb8e6c81cf359470481cb1c21037e26a84e3026d036e73b8e93045a3862064c22d1c21031e6178c33188a11d462840c1a2c64a0ca1f406780ce0304165898e81833efc16b8f66817b02f416c80c0817b3bb477782b31dc9019e0338ef8816f102c00b809d059e0b348a68dd6816b02d473882c11cb102d6159910081470284708409b848a102c3718017048e289a03bc1b11bf101ce03981d91c8501ce10f88288043008471882b504823c4a010c655043e0ad4722401b80d201cc00d8373002211b4010401b86e601a40398077244e46fc8d8801b2322026c1dd81e505f611b407b409b802211b403f407780d201cc00d809b00ee0f249ee962b025e53fc36280c880ef0dcc04d80732342006c008807723160654208800d00c6028c0a494a3018e08140728f1a81470dcc039809b003601dc8c58069001a06541dd8011046e05d4a7f898d134e271ca5989ba81370dcc00d8073006a02cc051867f22a2004404d8215015d02ce57d88190d8502be19894bc8137006c039867f2aaa0eec0f282fb08da02841da8e6d056e397a03fd4bd1cbe0ad403c407780ee01fc87182c3224d01fe03b82cf056a441203cc6551e3501de7ad8f35056e3d0a039c3730142009c97b801b00e60042013c01b0022009c050807380f20912013c0270dba4654039807f0022006c03b930527b6523404d83c1004e) (ReplayFast.packedGroup 6 0x6403780a1002201a4304805d002618d409f810c807b02d408e4019807a043c0378069078a01bc0348095133a046c01e810f02fa153c050944302f6138c00c80970a96014200cd443140647e400c86a31979025e14480eb023e50743ed4095807a043c2a786e128861f643968050807b01bc0348111018e02542f9806f0512510c3318659077e19943d6846302fe064407f80a1007a025c2008e110d7a386a04bc011050e148a01ec03d1ba61be46e6409581420044a41801f023e025c04a80c90db61b8429d81079942089c64c40c98022028400f80c905922c2a063c5f30026182c2c38a030142510c06391f90d46006474a86351d2103267238e63044e3842037c0c90be6041c305801b285a4df41e3858f0be601bc08f801505561f643d9854b15f640b2087c3a10fb1041e064810f0dc61b9c1b98106821f0324a6383c70fb20d3415e40c9822a00440878145014203240084145822a051402ac28900a905160a280a112f105160088115021e4f3a086c10d1cf904c672086351c79045600d83cb002604542c9914f01d602840f98e050c6a380208ac01b0022028412f410d9c82088470f401988d200648b58172819303ac12f407980f2398a02ec05d1cf1031e2f8899d0b1e182a058c0a10d4102667198e47043a398a03fc28901d501e60648e6c80bb386c1108e3c80a706646e5404d8dc2014201dc7f725b21e4a016c5d903e24684211402b80c227aa010c0212362489c371803b00561eb403f402b807614dc2968533009a0dcc016868b0d261b94371802123c600ac0038005236246fc9138597031a0684b11805d154201e40f481ad008a03b449082ad086205d4058849500f500ee026802d0dca1b74371802102e246c48df92270076068423b805d0d5a22dc0f486ca807701fc01d83490a76353c15a8cde809b1b8c016802123c600148d891bf244e46441ba807f031e006a01dcd4d056a3372016c02102e2478c00291b106be489c34086e3005a01fc09880c7007656d416d403b8326014c629816f148e2aec40c813d2c7a313a016c6e50dba1b8c8f18005237e46440d08477067e369c1b9876129ea22dc0f48175190500860b891e3000e46c48df92270b2e0634300802d0042026433c9191034211dc5f981e9035a03b408681150dca369c25187610076013208ac10d0b2e18040b89227236200b40108679031a02648df81a1035a03b40f491e3000e2fcc17c8477232200ac8d086e517b61b2c26a804d89ae22dc15684310cd6125403d804c821b00b404c85970c0205c491391b10042472416d402d828e478c00287670c0246fc913818f005a07a49c18145002500b608682db028e478c00291bf0c02063c016802b03fe1b040bc82110692004c1348d151a2604520a3d1e3000a56d40b881310c02031c8f180050ece00b491382db00a620640bb8193148e2e0c5f38c4f02de039455d839b1e2104c68f180050ece0434a8182150ec24eaa086d1e3000a56d2063d1e3000a1d9c8df9227018e07a40bb402d8346026401680c7a3c600143b381712b6a0c64185835f05f60b6c0e18163144a206454c82fd17c1026630081712362489c2cb80212322068419f94f500ba1d846d3405da44e19e42cb91e3000e464419f81a129ea04c48df802b03fe46c435f85d70bb604dc27184ed021a0dcc3b080c7028d00b60d1860102e2478c00291bf0b2e1a043b3814f0dca054410a82110f5a56d42b4834906e622dc17d87610d32063c026809904d2180c503802d0e16058c02e4151a3c600143b38171034618041af817902a2085c1b9834105f6014c40c8193148e314c5f38c4f02de039417184cd1575064e0008305146105be523806118a5054637291e3000a053c00391b10bfa4eac40c8761116e0d240b7815108360b6a0bcd1e3000a18048df818f0036004c3018ba90002285a0b8d1b10dc6478c00294bd029e329c652817102f1063e2eb93830cd505e637287ad0a7504562cb818d19061b7437281690a7617f408a4177a7060514335801282eb19c4105866a82e31b8c8f1800502e20d241084171a36252f20b7c14b06ea06041a48bec82db0394a55414b82960dd20b5c16b1c1a091472382b3059639148c98dda82d7489c6ed816b0cf2391415a8e4682d7394c37291e30056359c9138ddb000e46fc0dd8597234239347238ad7056a39148c881a106e60cfc16f8e4b076605ac7288b8329ea1074098892082d71af42028641064e55e42a94167820a1ab428982ee82cb0c64185816397c60184512416180020c6418b895680fb0d2403e4155814202d20a7c34b0bf5050e374854b15d502d605a8142829b552c41b81348293338c67382b319c9051e0a389211ba9051e000808f13ba1c2c4ef40c783020414278854d0026031c24a8d3d0c92356a0a2c145028e42bc85082b51e51051e0a38149056a3cac3168f26829342b431690b0828f428c316909e828b051431986451eaa43fc15a9122828b44840a282b51ea618e47ac4145a1fa18e48814143960e383a09dc9cd011e27aa062d1ff24c2031209cd0df202e0b0488f40a583c2029409c80010eba26ba09cc7051485042624394b08113121c2448088819f023c52140c7818e023c0678089158611cc56740cf8212033c23a8ac08213122c23c8abc819f2b340478c44817738f41118e1a811f))) (q (q (ReplayFast.packedGroup 6 0x1a404080cd26661384273801d16c6060c2eb800902961b9407886e30dba14ec8bf843110410076037801d081e1b14945801303ee459c1e0803680df01bc34980d5127e03cc01a802900ea4ccc038407581021ab435f81b903f901be03785d700e3004c00d803680df220c37286930a261b7457586910dc6020400480f10d96138427380f70a7617f42188821092a0504008871501210076040801d00e201d435f8201006a140c03740758d8a176c00e86a9081e1ab48a68013093a05cc53c827f002101c600e86a90d5a4534040807500e201bc20786c503ea0554076406f89ce138400486bf0d261b9407886e301e603548bf866b093a01ea00ed6270a261b1c19a943515f6452c28986c70dba1b8c040800901e21b94b138335286a4ccc082807100de1274af380f30e96006c0b980d501ae17f400e80e4820b589c28986c7066a50d449f8105024201a400886e300420dd43a582730de9041649f92ed0022008437a40bb8042032c08280ba819f033c0e3408f806a1d2a02cc059011e28f2082c3430329028e2898101029900362c58a3711c600342078105001a0a242eb80190cd64f6c22c400d93d228dc0068a2301d600440cb830701450416144801100d20b6c01086e302b1040e4a58061135d03f613389ae818f031c71040d98266041406c40d1889e22cc8a540bb804252f405d80d081bf037c5af40cb81960cb2076c49d02e604e2072c183167d0386372803a81bf14547088e0f056a537a068ce57059e195478940afa97a02bc541821f0d1238c2065c0cb1cc20ad473840cb859e0b0c72c40bb8042032c32a821f01763a7a065c0210ce502ee16794bc804b2a1c3a581ed004a0ecc3a586a107820614978816f0d7a02ec74c40c79c86088c74f40919c323a4c1118e3a810f0244043874a80f701ec009405b8d2e1a3c02d80ec8187004c01bc7050e0600da052cfcf0025024e45f8ca104363262044cb15000227ca03ed48d149e00ee1a0834300f900de52180c700021c0c01d86810d26312c2a380e500220dc40448037154230cc27b8152806f0224315803b0e0600040638011050e1b8c3498c4b0d0207845d782690c22024c4d78037051e00848e3943d02d5024e1cc86a706e203942a383c30f621eec3fc873f0df6147c0ad40378022000438181e1175e09a40448037038e18ac063803b050e052c36e86e50dc60a7c3498c4b01ca153c04080c3108e0a3c0dc8341067e00840b5836f27e6112a044c0370e06071c00880010c56031c01d828702961b74372829f06e21a4c62580e50a8e1a0438791bf04f2065c04481e1060e0b743af876324b21ee425a84c70fca2eba044c54f25062ebc315861105264004679845d0c49020628981688077004414380010e0618ac0928037038e031c0658c0b0406312c040860301120d7c072803b1866024c3ab83791b261c3a049c5490e7a1e9c9a5815c811318ac0448080806f1c0c06f813d0002031c62592a701ba00dc62280110126020201bc0c70002037c6259435254e00dc06880e107d2152c28585891b561ab436a80a481c3000406889af0a9a031c31580df189650d495380370a961a4c251843301020384a9586d50dd256ec2f7860a81c3152495380dd049d0346063800101be312c95380dd01a20f940f080fd1156020206fc001018e03840408703135e040c0728107188a037c61984810fee1ec46d7810916ce0782084c0e5000230cc27b868125e216dc5cd84cf175e0e743f940df8a9a03940af83f502120414356815725ba04ac0c180de82130f9443181e0820f0394040813d0022024e237842d06e2024a081c0c701021c0c00080e1135e23b40f080fd07ca2cea070c0e101031c0c04040e189f6038409e81030e861d1490485bf24be0d6c1e182c92579040e09e88d5271613ec2a380010f9e583c1ce8bae8193000404140c78c56320a05ac4ef09b649ac8a581348157121c51f4099890e120c084870118cd025e7438e73045a385203bc18500ed02562438c5280ff0d0c1ba402b80562c52020c00902060dd2012c8911cd652f401293dd1ad10096a5e8891004a38940f2819d0336155ca4e40259cda025c01283cd0af222440c3859f0082062404a81a905be38cc11285e70492081c7318e65231a01fc72c40979122468473340958ea21f0c3a7878f080a3ddc30180aa80ff0a6414d871080df3544365405d820e32a2028cc9f1936086c651401980de01a400f8019001a01441e2839f1411006600880a10032014400f805d0132004406381a10562045a028c05100fe0172028c05d0142006c0758095234201441fd81f317b6544c24e81731bca39a4163801e80a3004402e8051229e004c00d860b003202841e28097016a392204ac05d00a200448a7860b0036006403780a1012a0efc00f8013016b026405a80c78592265a05ac0971942215404c86e1244e22c42f7834f2321025e31e8e410c7a087473e40958022004c028805d01d6453c00d80190142025405a809703ca04c40638e891c5a0924a5140c7818e3a1412894a2818f18d400940b5816a087473c86391cf902d672086391c79025e0508095002601448a78e510c6a395204aca0300ba177c00d83c480bb014400c806f0142004402e83c1077e0f7c08686f91ce638dc1108e1480bb0284037801900d223e2028c5870b26) (ReplayFast.packedGroup 6 0x14e005805280c3002c04b405f801601e202ec00b0161016e0058afc80b3002c0394039801600e202bc00b0505015600580da80a3002cb0c404f801609b2026c00b2761012e00582868093002c04f404780162bca021c00b104501060058790807f002c25b403d801603ea019c00b293500c600586a0805b002c553402b80160d4a00fc01900162224006842f0016003436a80112342007c1ab81a10c4e152c031955d017d007e005801114f62a1497c8afd006a007c16382b11bb90036005801f005604b4006402b8016007c1b28010805338241168e2a804f002c0194025801603a2011c00b078900860059227004223e402e94830099008637086db244e0084005914b01160232010c00b293204a200dccb1045a326200bc00b072d0056005801e801f1bac005c071002e0064013800f002e00448d0951300160084208801907e24ed4414801700220064089800f2342544c005802108224ed413d94ab0efe005402f8deb0d0a314a00bc0110016003c00b801b0142002c0078021005602bc1b9867e8037002c00780210056006c38a8023015e19fc06b8347279600f2011c00b001e00841ba86d50285006e005800f002f028405d400b8036003c14581e5051e002c32c8665005a009c00793b500561bc408980991c523a541268e3a801702840078011051658ac0158017206207ec407816f0015005e0078011244e00ac011800f004e1dfc0fd93dd06be206409794ab0052060a00ac0270081003e00880a1002a003c1ba80690056207a007c01500560d7c012800f06e61b54050874b0816024c028809b0dc61b9c06e809d002e0cfc1a286b9059a126c29d81fb0efe044c629816f1576325c21585490dee1c4c09e9390804b0284015801508161d2c1b9809b0dc6034c0aa801709420cfc35c816101fa126c0b7804b073a1bc200ac02b007e006c050801500470614405401580360dd4007801b0086052c015803f01422244018800906be1b543bf81fb02de00540b286b924520e9401280c7150e0d74a9086e52bbe1be427094ab00460ab402d4043805600fc050801b001500fe00c86e30186198c3329365022602840fd880f012a09aa01ec02b279a023c079403b830a3752015c02b002100de356919e805700dc01587ad007a00dc1a583490dca009c45b803b01164dc49ea93aa807700dc01e80270dca1eb41a58349007e261c01d93ab042a2bec64780418efe07ec0b6403f8a9e060c64a403d86e600de01b83750037015400d40378cfa0dd401f8021006e1b8c01e8cb1193208a4650403d807e1b8c01e9193004200dc2148048807b00fc3718041008600fc0108037008e326401e80498696038401f404780da537a021c67d00fd010601f8021006e326c65182290dc632ca01fc67d007d00de33e8037007f00ac1ba403d8cfa0dd201bc0370cfa009c9d59370806f128c3728419276e135c03e402b805600dc8a880b3042900de015834329aa032a015c343102e2f0c01e4029abbe05ba013c037008200a40138061001e0d7c01f892101a60c42013c0c30056009c0208a43001e00a40818043147a12340db95928087290c29f84fb1542289405580c48057010400789210052040c069802b06360c42020c00f00820c5c000802701c6034c0078310808300043838952804f009c52e4029808600dc020800f01a6060400881970052033c38389211dca470c6ea4029801e034c1af802901923bba021c0370082003c069835f011203bc09d870700522c4c021896680830104067800f008e2a8402c804912420a7423f8a3e80931c1c0674047819e003c0698181010a1c1c0418eee8083003c0c08041018500de00784a0805300dc0144041801e0004207801106ea010404186e30dca1b740698ccb199a00ec1c3403f800226bc061831b061202245f18aa10d9a30cc2858c4b0002011c61e4029800200a40c0803f00ce005404186e307120042014c001005100fe0c08b46806f00dc000801f23860054041803f005606046ea403f80020c6c08181811dd6077c0ee8ef51aa235da01bc00f003d00a6081831b0055007631a86411d39005602b828a801f007400a8037001e00a4349805706ea0cfc0c1883c806f00a400a801d287e001ca7c8036801f007402b80c3003a015c00a86e30d2600a405181010a2600dc35692f12396003c09b83a50022030401f83430516021c3e9926b013500fe49f8d18806f015c37195e5287e0d0c1458b570e9500a600e8057002a007428980290fa61a4c371801115f60a2c359914b02d500a600e802900ae0dd2014c015003a20dc289803f0b3200dc6ab80650092049c0378adf077600a447085dc8053005400e8837006e144c01f85991aae012409385eb006e005400e8837009200a4af3812702460524027406f803a0a2c01b4049803a0a2c1e080bc806f005400e883700ae00443598036807f007402b80c2806f2d7c0938b5f0dc6034200ac0110d8a007428988ed244a4a2c3548015121645343558057001200dc009804101ea2bac1458048802b015c09a8d51102e0aa41a182ab0022005405a828b016d0076289801d007e23b491286c525161aa409a81f703ea205c15483430556005400880b5013500fe01f806f018500fe00e8075078254a401f40758022007428980210dc601a41b980d90142037a037c01d16c6)) (q (ReplayFast.packedGroup 4 0x5c009801d00a5004e00280190142001c00680a7250600441d080610026528c1cc811880270034053928300220e840308015007e0a24085801304aa00a200bc005002200640508007003e014c00d8016803f0064003800d1452152c007801da756474a00dc0070152004a00bc01500220dc40e64013802a04b444b4007800e00140088019014200fc01882890026005c0b491f9003a011c2ed8173093a015200bc50f2c0205cc02a4007800e0a3400280a1003200fa003c00d000a00440038023002e0d3400c802c802f00f400b8021007e00bc0274007803200340028011003e09c4050805f002a0b141638007074203e40698dd6800f0044002800d0142012c02e801f000e009c01280ff0bf2083ca8f8053003602b2012c17f0049009e0068f97017205fa00fc1911b2e00c200dc82d2bfe018c5344007802a0034008801b0066001c1cf816700a1001e01880110366039c47081b1077e0182002c0a1000a007c00680eb2b5e0a240134005803e4f7400a962b001a03ac02d828903ca00d4003800500560efc6fb82c71ba90016075805b001a1b540269149000a0a2408887ad2706010c35183bf0149001e02d8035000e0014006804502220d441a6800f00ae00dc6d34045801a01640138049008a586c155400b801601da031c00b0315) (q (ReplayFast.packedGroup 2 0x42002c0051485002e0028a3e8007001405080030082016c0668035010600ea001c0050006002c01f80cd0515003e0028038800300040028a3d00960042000c707000a000461940038c0e000a000c0011495003600280c2800f01ac16a847e800b001400c805d000e003400c80050022003c514854b0142) (ReplayFast.packedGroup 1 0x220034007800904e2004c00a8371000a0a740058003000e0002009c01506d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32053 : (runProg 6 (evenMask 217) (s32053,get4 s32053 0) p32053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32053 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7431,(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),(R (R Z5093 u78 78) u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,Z5695,Z1837,Z1837⟩,⟨Z2734,(R (R Z6927 u6 6) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z193 u72 72),(R Z4322 u86 86),(R Z7593 u92 92),(R Z193 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5216 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2061,Z5857,Z2061,Z2061⟩,⟨Z2946,(R Z7009 u6 6),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R Z4572 u112 112),Z7725,(R u107 Z545 107)⟩,⟨(R Z1410 u92 92),(R Z5358 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2249 43),Z6316,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7192 u92 92),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z4961 u86 86) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1578,(R (R Z5494 u86 86) u112 112),Z1578,Z1578⟩,⟨(R u49 Z2527 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3615,(R Z7315 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u78 78),Z7453,Z35⟩,⟨Z1100,(R (R Z5112 u78 78) u87 87),Z1100,Z1100⟩,⟨Z1884,(R Z5738 u112 112),Z1884,Z1884⟩,⟨(R Z2834 u127 127),(R Z6944 u6 6),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z4358 u86 86),Z7639,(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1270,Z5254,Z1270,Z1270⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6054 u6 6),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7034 u6 6),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z592,(R Z4656 u112 112),(R Z7759 u92 92),Z592⟩,⟨Z1430,(R Z5391 u102 102),Z1430,Z1430⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6410 u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3394,(R Z7228 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5002,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1601,(R Z5536 u87 87),Z1601,Z1601⟩,⟨(R u49 Z2588 49),Z6807,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R Z7340 u16 16),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4170 u78 78) u112 112),Z7492,(R u1 Z91 1)⟩,⟨Z1155,(R Z5151 u78 78),Z1155,Z1155⟩,⟨(R Z1967 u6 6),(R Z5765 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u64 Z2851 64),(R Z6968 u6 6),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4412 u87 87),Z7662,(R u8 Z359 8)⟩,⟨(R u26 Z1316 26),(R Z5280 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2210 43),(R Z6132 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3092,Z7109,Z3092,Z3092⟩⟩,⟨⟨(R u45 Z627 45),(R Z4905 u78 78),Z7833,(R u45 Z627 45)⟩,⟨Z1494,(R (R Z5428 u86 86) u87 87),Z1494,Z1494⟩,⟨(R u45 Z2331 45),Z6480,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R Z7252 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z992,(R Z5042 u112 112),Z992,Z992⟩,⟨Z1665,(R (R Z5567 u87 87) u112 112),Z1665,Z1665⟩,⟨Z2654,Z6853,Z2654,Z2654⟩,⟨Z3724,(R Z7364 u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4230,Z7552,(R u8 Z154 8)⟩,⟨Z1173,(R Z5180 u78 78),Z1173,Z1173⟩,⟨Z2044,Z5798,Z2044,Z2044⟩,⟨Z2878,(R Z6990 u6 6),Z2878,Z2878⟩⟩,⟨⟨Z472,Z4516,(R Z7692 u92 92),Z472⟩,⟨Z1362,(R Z5316 u86 86),Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R Z6233 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3201 126),Z7152,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4934,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u26 Z1520 26),(R Z5464 u86 86),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2511 113),(R Z6714 u6 6),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R Z7294 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z1008,(R Z5070 u78 78),Z1008,Z1008⟩,⟨Z1771,Z5666,Z1771,Z1771⟩,⟨Z2677,(R Z6908 u6 6),Z2677,Z2677⟩,⟨Z3797,Z7406,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,Z7436,(R u65 Z22 65)⟩,⟨Z1056,(R (R (R Z5097 u78 78) u86 86) u112 112),Z1056,Z1056⟩,⟨Z1858,(R Z5709 u102 102),Z1858,Z1858⟩,⟨(R u126 Z2771 126),(R Z6932 u6 6),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4330 u86 86),Z7600,(R u65 Z225 65)⟩,⟨Z1245,(R Z5223 u87 87),Z1245,Z1245⟩,⟨(R u8 Z2065 8),Z5984,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2967 u62 62),(R Z7013 u6 6),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4580,(R Z7734 u92 92),(R u107 Z554 107)⟩,⟨(R u26 Z1416 26),(R Z5368 u112 112),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2270 107),Z6336,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3281 64),Z7199,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4968 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1582 63),(R (R Z5500 u86 86) u112 112),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2550 113),(R Z6777 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R Z7320 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4136 u78 78) u87 87),Z7457,(R u65 Z63 65)⟩,⟨Z1108,(R (R Z5130 u78 78) u102 102),Z1108,Z1108⟩,⟨Z1889,(R Z5744 u112 112),Z1889,Z1889⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6953 u6 6),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4376 u87 87),(R Z7644 u92 92),(R u8 Z308 8)⟩,⟨(R Z1302 u90 90),Z5262,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6066 u6 6),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7054 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z604,(R Z4676 u112 112),(R Z7766 u92 92),Z604⟩,⟨Z1466,(R Z5403 u112 112),Z1466,Z1466⟩,⟨(R u109 Z2316 109),Z6442,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,Z7234,Z3432,Z3432⟩⟩,⟨⟨Z960,Z5009,Z960,Z960⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5543 u87 87) u102 102),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2604 113),Z6820,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R Z7345 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4180 u78 78),Z7506,(R u65 Z115 65)⟩,⟨Z1159,(R Z5159 u78 78),Z1159,Z1159⟩,⟨Z2006,Z5771,Z2006,Z2006⟩,⟨(R u64 Z2855 64),(R Z6973 u6 6),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4476,Z7674,(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1320 26),(R Z5288 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2216 43),Z6160,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3102 u92 92),Z7126,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4910 u78 78),Z7844,(R u109 Z659 109)⟩,⟨Z1500,(R (R Z5446 u86 86) u102 102),Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6488,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,Z7257,Z3465,Z3465⟩⟩,⟨⟨Z996,(R Z5048 u112 112),Z996,Z996⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5573 u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2662,(R (R Z6891 u6 6) u92 92),Z2662,Z2662⟩,⟨Z3739,(R Z7373 u16 16),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z161,Z4240,Z7569,Z161⟩,⟨Z1205,(R Z5193 u86 86),Z1205,Z1205⟩,⟨Z2049,(R Z5817 u102 102),Z2049,Z2049⟩,⟨(R Z2887 u128 128),(R (R Z6995 u6 6) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z500,Z4532,Z7697,Z500⟩,⟨Z1382,(R Z5321 u86 86),Z1382,Z1382⟩,⟨(R u107 Z2237 107),(R Z6264 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7175 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z752,(R Z4944 u102 102),Z752,Z752⟩,⟨Z1527,(R Z5469 u86 86),Z1527,Z1527⟩,⟨(R u113 Z2515 113),(R (R Z6721 u6 6) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,(R Z7298 u16 16),Z3574,Z3574⟩⟩,⟨⟨Z1019,(R Z5077 u78 78),Z1019,Z1019⟩,⟨(R Z1780 u102 102),Z5674,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2694 49),(R Z6914 u6 6),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3823,Z7414,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R Z7444 u92 92),(R u65 Z26 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z5104 u78 78) u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1866,Z5719,Z1866,Z1866⟩,⟨(R u63 Z2796 63),(R (R Z6936 u6 6) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4338 u86 86) u102 102),Z7610,(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5230 u87 87) u112 112),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R Z6036 u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u126 Z2983 126),(R Z7022 u6 6),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z565,Z4608,(R Z7738 u92 92),Z565⟩,⟨Z1421,(R Z5374 u102 102),Z1421,Z1421⟩,⟨(R u107 Z2277 107),Z6344,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,Z7207,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4976 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R (R Z5524 u87 87) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2554 113),Z6784,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7327 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4148 u78 78),Z7465,(R u65 Z67 65)⟩,⟨(R Z1119 u6 6),(R Z5135 u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u109 Z1930 109),Z5755,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2843,(R Z6960 u6 6),Z2843,Z2843⟩⟩,⟨⟨Z341,(R Z4384 u87 87),(R Z7649 u92 92),Z341⟩,⟨(R u26 Z1308 26),Z5268,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,(R Z6086 u6 6),Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R Z7062 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z613,(R Z4694 u112 112),Z7779,Z613⟩,⟨Z1477,(R Z5409 u112 112),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z6454 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7239,Z3437,Z3437⟩⟩,⟨⟨(R Z983 u87 87),Z5017,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1626,(R Z5547 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2616 113),(R Z6829 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3707,(R Z7349 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4208,Z7513,(R u65 Z125 65)⟩,⟨Z1163,(R (R Z5166 u78 78) u102 102),Z1163,Z1163⟩,⟨(R Z2020 u47 47),(R Z5779 u112 112),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2859,(R Z6977 u6 6),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R Z4494 u112 112),Z7679,(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1324 26),Z5295,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2224 43),Z6176,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7137,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1509,(R Z5451 u86 86),Z1509,Z1509⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6552 u92 92),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩,⟨⟨Z1000,(R (R Z5059 u78 78) u87 87),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2667,(R Z6897 u6 6),Z2667,Z2667⟩,⟨Z3760,(R Z7385 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z181,Z4268,Z7576,Z181⟩,⟨Z1210,Z5198,Z1210,Z1210⟩,⟨(R u8 Z2053 8),(R Z5824 u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2892 u128 128),(R (R Z6999 u6 6) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z509 u90 90),Z4544,Z7705,(R Z509 u90 90)⟩,⟨Z1397,(R Z5328 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z6300,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R Z7179 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z767,(R (R Z4952 u86 86) u87 87),Z767,Z767⟩,⟨(R u26 Z1536 26),(R (R Z5476 u86 86) u112 112),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2519 113),(R Z6729 u6 6),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,(R Z7302 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z1027,(R Z5082 u78 78),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R (R Z5682 u102 102) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2713 113),(R (R Z6919 u6 6) u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3861,Z7421,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4100,(R Z7448 u92 92),(R u65 Z30 65)⟩,⟨(R Z1094 u87 87),(R (R Z5108 u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R Z5726 u102 102),Z1877,Z1877⟩,⟨(R u63 Z2807 63),(R Z6940 u6 6),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z244,(R Z4348 u86 86),Z7634,Z244⟩,⟨(R u26 Z1257 26),Z5248,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z6042 u6 6),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R Z2996 u90 90),(R Z7027 u6 6),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4628 u102 102),(R Z7744 u92 92),(R Z588 u16 16)⟩,⟨(R u26 Z1426 26),Z5379,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2301 45),Z6372,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7219,Z3357,Z3357⟩⟩,⟨⟨Z925,Z4996,Z925,Z925⟩,⟨(R u63 Z1590 63),(R Z5529 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2558 113),Z6797,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3653,(R (R Z7333 u16 16) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4160 u78 78) u102 102),Z7481,(R u65 Z71 65)⟩,⟨Z1151,(R Z5144 u78 78),Z1151,Z1151⟩,⟨Z1949,(R Z5761 u102 102),Z1949,Z1949⟩,⟨Z2847,(R Z6964 u6 6),Z2847,Z2847⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4400 u87 87),Z7654,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),Z5273,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2202,(R Z6108 u16 16),Z2202,Z2202⟩,⟨(R u64 Z3065 64),Z7086,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4699 u112 112),Z7787,(R Z617 u92 92)⟩,⟨Z1490,(R (R Z5421 u86 86) u87 87),Z1490,Z1490⟩,⟨(R u109 Z2327 109),Z6462,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3454,Z7246,Z3454,Z3454⟩⟩,⟨⟨(R Z988 u87 87),(R Z5030 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1646 u16 16),(R (R Z5560 u87 87) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2650,(R Z6846 u92 92),Z2650,Z2650⟩,⟨Z3713,(R (R Z7356 u16 16) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4216,Z7533,(R u65 Z130 65)⟩,⟨Z1167,(R Z5172 u78 78),Z1167,Z1167⟩,⟨Z2032,(R Z5790 u102 102),Z2032,Z2032⟩,⟨Z2870,(R (R Z6982 u6 6) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z4499,(R Z7688 u92 92),(R u65 Z446 65)⟩,⟨(R u26 Z1330 26),(R Z5303 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2228 107),(R Z6196 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),Z7142,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R Z4922 u86 86),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1516,(R Z5458 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7287,Z3536,Z3536⟩⟩,⟨⟨Z1004,(R Z5066 u78 78),Z1004,Z1004⟩,⟨Z1742,(R Z5658 u112 112),Z1742,Z1742⟩,⟨Z2673,(R Z6904 u6 6),Z2673,Z2673⟩,⟨Z3765,Z7399,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4280,Z7584,(R Z189 u72 72)⟩,⟨Z1214,(R Z5211 u86 86),Z1214,Z1214⟩,⟨Z2057,(R Z5843 u112 112),Z2057,Z2057⟩,⟨(R u113 Z2928 113),(R Z7004 u6 6),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4564,Z7709,(R u43 Z519 43)⟩,⟨Z1401,(R (R Z5335 u87 87) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2245 43),Z6308,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7186 u16 16),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z775,(R Z4957 u86 86),Z775,Z775⟩,⟨Z1573,(R (R (R Z5483 u86 86) u102 102) u112 112),Z1573,Z1573⟩,⟨(R u49 Z2523 49),(R Z6764 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3594,(R Z7308 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z5088 u78 78) u86 86) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5688 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R (R Z6923 u6 6) u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3880,Z7426,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z7432,(R u65 Z19 65)⟩,⟨Z1042,(R (R (R Z5094 u78 78) u86 86) u102 102),Z1042,Z1042⟩,⟨Z1850,(R Z5698 u112 112),Z1850,Z1850⟩,⟨Z2750,(R (R Z6928 u6 6) u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),(R Z4324 u86 86),(R Z7595 u92 92),(R u1 Z206 1)⟩,⟨(R u8 Z1220 8),(R (R Z5217 u86 86) u112 112),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2062 8),(R Z5863 u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u26 Z2956 26),(R Z7010 u6 6),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u107 Z547 107),Z4574,Z7727,(R u107 Z547 107)⟩,⟨(R Z1411 u92 92),Z5359,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),Z6318,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7193,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R Z4962 u86 86),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R u63 Z1579 63),(R Z5495 u86 86),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2528 49),(R Z6770 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3616,(R Z7316 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4130 u78 78) u86 86),Z7454,(R u1 Z37 1)⟩,⟨Z1102,(R Z5127 u78 78),Z1102,Z1102⟩,⟨Z1886,Z5739,Z1886,Z1886⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6947 u6 6),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4359 u86 86),Z7640,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1292,Z5255,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6056 u6 6),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3015 43),Z7044,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z593,Z4660,(R Z7760 u92 92),Z593⟩,⟨Z1432,(R (R Z5392 u102 102) u112 112),Z1432,Z1432⟩,⟨(R u109 Z2313 109),(R Z6412 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,Z7229,Z3395,Z3395⟩⟩,⟨⟨Z936,(R Z5004 u102 102),Z936,Z936⟩,⟨Z1604,(R (R Z5537 u87 87) u112 112),Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z6809,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3674,(R Z7341 u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4172 u78 78) u112 112),(R Z7502 u92 92),(R u1 Z92 1)⟩,⟨Z1156,(R (R Z5152 u78 78) u112 112),Z1156,Z1156⟩,⟨(R Z1968 u6 6),Z5768,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2852,(R Z6969 u6 6),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z360 8),Z4470,Z7663,(R u8 Z360 8)⟩,⟨(R u26 Z1317 26),Z5281,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),Z6140,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3099 u128 128),Z7110,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4906 u78 78) u86 86),Z7834,(R u45 Z628 45)⟩,⟨Z1497,(R Z5443 u86 86),Z1497,Z1497⟩,⟨(R u45 Z2333 45),Z6482,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R Z7253 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z993,Z5043,Z993,Z993⟩,⟨(R Z1672 u92 92),(R Z5568 u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2659,Z6860,Z2659,Z2659⟩,⟨Z3733,(R Z7365 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4232,Z7562,(R u8 Z158 8)⟩,⟨Z1201,(R (R Z5183 u78 78) u112 112),Z1201,Z1201⟩,⟨Z2046,(R Z5802 u112 112),Z2046,Z2046⟩,⟨Z2879,(R (R Z6992 u6 6) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u26 Z475 26),(R Z4524 u102 102),(R Z7693 u92 92),(R u26 Z475 26)⟩,⟨Z1365,(R Z5317 u86 86),Z1365,Z1365⟩,⟨(R u107 Z2234 107),(R Z6236 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),Z7160,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4937 u86 86),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1522,(R (R Z5465 u86 86) u102 102),Z1522,Z1522⟩,⟨(R u113 Z2512 113),(R (R Z6715 u6 6) u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3569,(R Z7295 u16 16),Z3569,Z3569⟩⟩,⟨⟨Z1009,(R (R Z5073 u78 78) u86 86),Z1009,Z1009⟩,⟨Z1772,(R Z5667 u112 112),Z1772,Z1772⟩,⟨Z2681,(R Z6909 u6 6),Z2681,Z2681⟩,⟨Z3799,Z7411,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u86 86),Z7440,(R u65 Z23 65)⟩,⟨Z1057,(R (R Z5098 u78 78) u86 86),Z1057,Z1057⟩,⟨Z1861,(R Z5712 u112 112),Z1861,Z1861⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6933 u6 6),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4332 u86 86),Z7601,(R u65 Z226 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5224 u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2066,(R Z5992 u92 92),Z2066,Z2066⟩,⟨(R u126 Z2973 126),(R Z7014 u6 6),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4592 u102 102),(R Z7735 u92 92),(R u107 Z556 107)⟩,⟨(R u26 Z1417 26),Z5369,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2271 107),Z6338,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3284 64),Z7200,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4973 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R Z5503 u86 86),Z1583,Z1583⟩,⟨(R u113 Z2551 113),Z6779,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R (R Z7322 u16 16) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u78 78),Z7458,(R u65 Z64 65)⟩,⟨Z1110,(R Z5132 u78 78),Z1110,Z1110⟩,⟨Z1890,Z5747,Z1890,Z1890⟩,⟨Z2840,(R Z6955 u6 6),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z309 8),(R Z4378 u87 87),(R Z7646 u92 92),(R u8 Z309 8)⟩,⟨(R Z1304 u90 90),(R Z5263 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,(R Z6068 u6 6),Z2155,Z2155⟩,⟨(R u107 Z3033 107),(R Z7055 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z606,Z4678,Z7772,Z606⟩,⟨Z1470,Z5404,Z1470,Z1470⟩,⟨(R u109 Z2317 109),Z6444,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,Z7235,Z3433,Z3433⟩⟩,⟨⟨Z970,(R Z5013 u102 102),Z970,Z970⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5544 u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2605 113),Z6821,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3682,(R Z7346 u16 16),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4196 u86 86),Z7507,(R u65 Z116 65)⟩,⟨Z1160,(R (R Z5160 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2012,(R Z5774 u112 112),Z2012,Z2012⟩,⟨Z2856,(R Z6974 u6 6),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4480,Z7675,(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1321 26),(R Z5289 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2217 43),(R Z6170 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7128 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4911 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1501,(R Z5448 u86 86),Z1501,Z1501⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6504,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3467,Z7263,Z3467,Z3467⟩⟩,⟨⟨Z997,Z5051,Z997,Z997⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5574 u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2663,(R Z6892 u6 6),Z2663,Z2663⟩,⟨Z3756,(R Z7375 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z165,Z4244,Z7570,Z165⟩,⟨Z1206,(R Z5194 u87 87),Z1206,Z1206⟩,⟨Z2050,(R (R Z5818 u102 102) u112 112),Z2050,Z2050⟩,⟨(R Z2888 u128 128),(R (R Z6996 u6 6) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4534 u112 112),Z7701,(R (R Z506 u78 78) u90 90)⟩,⟨Z1383,(R (R Z5322 u86 86) u112 112),Z1383,Z1383⟩,⟨(R u107 Z2238 107),(R Z6270 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7176 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z753,Z4946,Z753,Z753⟩,⟨(R u26 Z1530 26),(R Z5470 u86 86),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2516 113),(R Z6722 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z7299 u16 16),Z3575,Z3575⟩⟩,⟨⟨Z1021,(R Z5078 u78 78),Z1021,Z1021⟩,⟨Z1781,(R Z5675 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2700 49),(R Z6915 u6 6),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3825,Z7415,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R Z7445 u92 92),(R u65 Z27 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5105 u78 78) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1869,(R Z5720 u112 112),Z1869,Z1869⟩,⟨(R u63 Z2801 63),(R Z6937 u6 6),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4340 u86 86) u102 102),Z7625,(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5231 u87 87),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2081,(R (R Z6037 u6 6) u16 16),Z2081,Z2081⟩,⟨(R u126 Z2984 126),(R Z7023 u6 6),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z579,Z4612,(R Z7739 u92 92),Z579⟩,⟨Z1423,Z5376,Z1423,Z1423⟩,⟨(R u107 Z2278 107),Z6354,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3327,Z7215,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4991,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1587 63),(R Z5526 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2555 113),Z6788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7328 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u78 78),Z7466,(R u65 Z68 65)⟩,⟨(R Z1121 u6 6),(R Z5141 u78 78),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u109 Z1931 109),(R Z5756 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2844,(R (R Z6961 u6 6) u92 92),Z2844,Z2844⟩⟩,⟨⟨Z344,(R Z4388 u87 87),(R Z7650 u92 92),Z344⟩,⟨(R u26 Z1309 26),(R Z5269 u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,(R Z6088 u6 6),Z2177,Z2177⟩,⟨(R Z3047 u127 127),(R Z7064 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4696 u112 112),Z7782,(R Z614 u92 92)⟩,⟨Z1487,Z5412,Z1487,Z1487⟩,⟨(R u109 Z2322 109),(R Z6456 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩,⟨⟨(R Z984 u87 87),Z5018,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1632 64),(R Z5548 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R Z7351 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R Z7522 u92 92),(R u65 Z126 65)⟩,⟨Z1164,(R (R (R Z5167 u78 78) u102 102) u112 112),Z1164,Z1164⟩,⟨(R Z2021 u47 47),(R Z5780 u112 112),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 Z2860 64),(R Z6978 u6 6),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z429,(R Z4496 u112 112),Z7680,Z429⟩,⟨(R u26 Z1325 26),(R Z5298 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6182,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7138,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R Z4916 u78 78) u112 112),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1513,(R Z5454 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2490 49),(R Z6556 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,Z7283,Z3519,Z3519⟩⟩,⟨⟨Z1001,(R Z5061 u78 78),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5653,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,(R Z6898 u6 6),Z2669,Z2669⟩,⟨Z3761,(R Z7388 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z182,Z4270,(R Z7578 u92 92),Z182⟩,⟨(R u8 Z1211 8),(R Z5203 u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2054,(R Z5825 u102 102),Z2054,Z2054⟩,⟨Z2893,(R Z7001 u6 6),Z2893,Z2893⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4556,Z7706,(R (R Z510 u78 78) u90 90)⟩,⟨Z1398,(R Z5329 u87 87),Z1398,Z1398⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7180 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z772,(R Z4954 u86 86),Z772,Z772⟩,⟨(R u126 Z1549 126),(R Z5477 u86 86),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2520 113),(R Z6732 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R Z7303 u16 16),Z3589,Z3589⟩⟩,⟨⟨Z1028,(R (R Z5083 u78 78) u112 112),Z1028,Z1028⟩,⟨Z1807,(R Z5683 u102 102),Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R (R Z6920 u6 6) u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3866,Z7423,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4104 u112 112),(R Z7449 u92 92),(R u65 Z31 65)⟩,⟨Z1096,(R (R Z5109 u78 78) u87 87),Z1096,Z1096⟩,⟨Z1879,(R (R Z5727 u102 102) u112 112),Z1879,Z1879⟩,⟨Z2810,(R Z6941 u6 6),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z4350 u86 86) u112 112),Z7635,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u26 Z1258 26),(R Z5250 u102 102),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6044 u6 6),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2999,(R Z7029 u6 6),Z2999,Z2999⟩⟩,⟨⟨Z589,(R (R Z4632 u102 102) u112 112),(R Z7745 u92 92),Z589⟩,⟨(R u26 Z1427 26),(R Z5382 u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2309 45),Z6402,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3359,Z7223,Z3359,Z3359⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4997 u112 112),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u63 Z1591 63),(R Z5532 u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2575,Z6798,Z2575,Z2575⟩,⟨Z3654,(R Z7334 u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z87,(R Z4164 u78 78),Z7484,Z87⟩,⟨Z1152,(R Z5145 u78 78),Z1152,Z1152⟩,⟨Z1955,(R Z5762 u102 102),Z1955,Z1955⟩,⟨(R u64 Z2848 64),(R Z6965 u6 6),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4402 u87 87) u112 112),Z7655,(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),Z5274,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨Z3067,Z7087,Z3067,Z3067⟩⟩,⟨⟨Z618,(R Z4700 u112 112),Z7788,Z618⟩,⟨Z1491,(R (R Z5425 u86 86) u87 87),Z1491,Z1491⟩,⟨(R u109 Z2328 109),Z6464,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R Z7248 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z989,(R (R Z5031 u102 102) u112 112),Z989,Z989⟩,⟨Z1653,(R (R (R Z5561 u87 87) u102 102) u112 112),Z1653,Z1653⟩,⟨Z2651,Z6849,Z2651,Z2651⟩,⟨Z3715,(R (R Z7357 u16 16) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4220,Z7534,Z141⟩,⟨Z1168,(R Z5174 u78 78),Z1168,Z1168⟩,⟨Z2035,(R (R Z5791 u102 102) u112 112),Z2035,Z2035⟩,⟨Z2872,(R Z6983 u6 6),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R Z7689 u92 92),(R u65 Z449 65)⟩,⟨(R u26 Z1332 26),(R Z5304 u112 112),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u107 Z2229 107),Z6200,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3189 126),Z7145,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z696 u6 6),Z4925,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1517,(R (R Z5459 u86 86) u112 112),Z1517,Z1517⟩,⟨(R u113 Z2508 113),Z6660,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,Z7288,Z3540,Z3540⟩⟩,⟨⟨Z1005,(R Z5067 u78 78),Z1005,Z1005⟩,⟨Z1749,Z5659,Z1749,Z1749⟩,⟨Z2674,(R Z6905 u6 6),Z2674,Z2674⟩,⟨Z3773,(R Z7401 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4294 u112 112),Z7586,(R Z190 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5212 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2058 8),(R Z5844 u112 112),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2934 113),(R Z7005 u6 6),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4566,Z7710,(R u43 Z522 43)⟩,⟨(R Z1407 u92 92),(R Z5337 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6310 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7189,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z776,(R (R Z4958 u86 86) u102 102),Z776,Z776⟩,⟨Z1575,(R (R Z5484 u86 86) u102 102),Z1575,Z1575⟩,⟨(R u49 Z2524 49),(R Z6765 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,(R Z7309 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5090 u78 78) u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1828 107),Z5689,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),(R (R Z6924 u6 6) u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3881,Z7428,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3890,(R Z7434 u92 92),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5095 u78 78) u86 86),Z1044,Z1044⟩,⟨Z1853,(R Z5699 u112 112),Z1853,Z1853⟩,⟨(R Z2755 u62 62),(R (R Z6929 u6 6) u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4326 u86 86),Z7597,(R u1 Z213 1)⟩,⟨(R u8 Z1221 8),(R Z5218 u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2063,Z5960,Z2063,Z2063⟩,⟨(R u26 Z2962 26),(R Z7011 u6 6),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4576,Z7728,(R u107 Z548 107)⟩,⟨(R u26 Z1414 26),Z5364,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2251 43),Z6320,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7194,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R Z4963 u86 86),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨Z1580,(R Z5496 u86 86),Z1580,Z1580⟩,⟨(R u49 Z2530 49),(R Z6774 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R Z7317 u16 16),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u78 78) u86 86),Z7455,(R u1 Z39 1)⟩,⟨Z1104,(R Z5128 u78 78),Z1104,Z1104⟩,⟨Z1887,Z5740,Z1887,Z1887⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z6949 u6 6) u92 92),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z4360 u86 86),Z7641,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1293,Z5258,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6062 u6 6) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7045,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z596,Z4664,(R Z7763 u92 92),Z596⟩,⟨Z1433,(R Z5393 u102 102),Z1433,Z1433⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,Z7230,Z3399,Z3399⟩⟩,⟨⟨Z941,Z5006,Z941,Z941⟩,⟨Z1610,(R Z5538 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R (R Z7343 u16 16) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4174 u78 78),Z7503,(R u1 Z100 1)⟩,⟨Z1157,(R Z5153 u78 78),Z1157,Z1157⟩,⟨(R Z1969 u6 6),(R Z5769 u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2853,(R Z6971 u6 6),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z363 8),Z4472,Z7665,(R u8 Z363 8)⟩,⟨(R u26 Z1318 26),(R Z5286 u102 102),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2213 43),Z6148,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7119,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4907 u78 78) u87 87),Z7837,(R u45 Z634 45)⟩,⟨Z1498,(R Z5444 u86 86),Z1498,Z1498⟩,⟨(R u45 Z2334 45),Z6484,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R Z7254 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z994,Z5044,Z994,Z994⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5569 u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2660,(R (R Z6885 u6 6) u16 16),Z2660,Z2660⟩,⟨Z3735,(R Z7367 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4234 u112 112),Z7567,(R u8 Z159 8)⟩,⟨Z1203,(R (R Z5184 u78 78) u112 112),Z1203,Z1203⟩,⟨Z2047,(R Z5807 u112 112),Z2047,Z2047⟩,⟨Z2882,(R (R Z6993 u6 6) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u26 Z478 26),Z4528,(R Z7694 u92 92),(R u26 Z478 26)⟩,⟨Z1371,(R Z5318 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2235 107),(R Z6252 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3203 126),(R Z7173 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4941,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u26 Z1524 26),(R Z5467 u86 86),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2513 113),(R Z6716 u6 6),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3570,(R Z7296 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z1016,(R (R Z5074 u78 78) u87 87),Z1016,Z1016⟩,⟨(R Z1778 u102 102),Z5668,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2682 49),(R Z6911 u6 6),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3800,Z7412,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4064 u86 86),Z7441,(R u65 Z24 65)⟩,⟨Z1065,(R (R Z5099 u78 78) u86 86),Z1065,Z1065⟩,⟨Z1862,Z5713,Z1862,Z1862⟩,⟨Z2787,(R Z6934 u6 6),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R Z4334 u86 86),Z7602,(R u65 Z227 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5225 u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2067 8),Z6012,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2975,(R Z7016 u6 6),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z557 107),Z4596,(R Z7736 u92 92),(R u107 Z557 107)⟩,⟨Z1418,Z5370,Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z6340,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R Z3290 u62 62) 64),(R Z7205 u92 92),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4974 u87 87) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R Z5521 u87 87),Z1584,Z1584⟩,⟨(R u113 Z2552 113),Z6781,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R Z7323 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4144 u78 78),Z7459,(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5133 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z5753 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2841,(R Z6956 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z310 8),(R Z4380 u87 87),(R Z7647 u92 92),(R u8 Z310 8)⟩,⟨(R Z1305 u90 90),Z5264,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2170,(R Z6070 u6 6),Z2170,Z2170⟩,⟨(R u107 Z3035 107),(R Z7056 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,Z4680,Z7773,Z609⟩,⟨Z1472,Z5405,Z1472,Z1472⟩,⟨(R u109 Z2319 109),Z6450,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7236,Z3434,Z3434⟩⟩,⟨⟨Z971,Z5015,Z971,Z971⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5545 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2613 113),Z6824,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,(R Z7347 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4200 u87 87),Z7509,(R u65 Z117 65)⟩,⟨Z1161,(R Z5161 u78 78),Z1161,Z1161⟩,⟨(R Z2017 u47 47),Z5775,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u64 Z2857 64),(R Z6975 u6 6),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z4484 u102 102),Z7676,(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1322 26),(R Z5293 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2218 43),(R Z6172 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7129 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4912 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R (R Z5449 u86 86) u112 112),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6518,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3498,Z7268,Z3498,Z3498⟩⟩,⟨⟨Z998,(R Z5057 u78 78),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5577 u87 87) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2665,(R Z6893 u6 6),Z2665,Z2665⟩,⟨Z3758,(R Z7377 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z175,(R Z4254 u86 86),Z7573,Z175⟩,⟨(R u8 Z1207 8),Z5196,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2051,(R Z5819 u102 102),Z2051,Z2051⟩,⟨(R Z2890 u128 128),(R (R Z6997 u6 6) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4536 u112 112),Z7702,(R Z507 u78 78)⟩,⟨Z1384,(R Z5323 u86 86),Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6296,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7177 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z758,(R Z4947 u112 112),Z758,Z758⟩,⟨(R u26 Z1531 26),(R (R Z5473 u86 86) u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2517 113),(R Z6725 u6 6),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3578,(R Z7300 u16 16),Z3578,Z3578⟩⟩,⟨⟨Z1022,(R Z5079 u78 78),Z1022,Z1022⟩,⟨(R Z1782 u102 102),Z5676,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z6917 u6 6) u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3830,Z7418,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R Z7446 u92 92),(R u65 Z28 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5106 u78 78) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1873,Z5721,Z1873,Z1873⟩,⟨(R u63 Z2802 63),(R Z6938 u6 6),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4344 u86 86),Z7628,(R u65 Z237 65)⟩,⟨Z1254,(R Z5232 u87 87),Z1254,Z1254⟩,⟨(R (R Z2096 u102 102) u112 112),(R (R Z6040 u6 6) u16 16),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨Z2986,(R Z7024 u6 6),Z2986,Z2986⟩⟩,⟨⟨(R Z586 u16 16),(R Z4624 u102 102),(R Z7742 u92 92),(R Z586 u16 16)⟩,⟨(R u26 Z1424 26),(R Z5377 u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2299 45),Z6356,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7216,Z3339,Z3339⟩⟩,⟨⟨Z883,Z4992,Z883,Z883⟩,⟨(R u63 Z1588 63),(R (R Z5527 u87 87) u112 112),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z7330 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u78 78),Z7472,(R u65 Z69 65)⟩,⟨Z1149,(R Z5142 u78 78),Z1149,Z1149⟩,⟨(R Z1939 u102 102),Z5757,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u64 Z2845 64),(R Z6962 u6 6),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4392 u87 87) u102 102),Z7652,(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1310 26),Z5270,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,(R Z6092 u6 6),Z2178,Z2178⟩,⟨Z3052,(R Z7065 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z615 u92 92),(R Z4697 u112 112),Z7783,(R Z615 u92 92)⟩,⟨Z1488,(R (R Z5419 u86 86) u87 87),Z1488,Z1488⟩,⟨(R u109 Z2325 109),Z6458,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7244,Z3451,Z3451⟩⟩,⟨⟨(R Z985 u87 87),Z5023,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1638 64),(R Z5553 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2626,(R Z6839 u92 92),Z2626,Z2626⟩,⟨Z3710,(R (R Z7353 u16 16) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4212,(R Z7526 u92 92),(R u65 Z127 65)⟩,⟨Z1165,(R (R Z5168 u78 78) u102 102),Z1165,Z1165⟩,⟨Z2025,Z5783,Z2025,Z2025⟩,⟨Z2867,(R Z6979 u6 6),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4497,Z7682,(R u65 Z437 65)⟩,⟨(R u26 Z1326 26),Z5299,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2226 107),Z6188,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7139,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4917 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1514,(R Z5455 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z7284,Z3531,Z3531⟩⟩,⟨⟨Z1002,(R Z5062 u78 78),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5655 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2671,(R (R Z6901 u6 6) u16 16),Z2671,Z2671⟩,⟨Z3763,(R Z7390 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z187,Z4274,Z7579,Z187⟩,⟨Z1212,Z5205,Z1212,Z1212⟩,⟨Z2055,(R (R Z5828 u102 102) u112 112),Z2055,Z2055⟩,⟨(R u49 Z2902 49),(R Z7002 u6 6),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4558 u102 102),Z7707,(R (R Z511 u78 78) u90 90)⟩,⟨Z1399,(R Z5330 u87 87),Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 (R u63 Z3213 63) 64),(R Z7183 u16 16),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z773,(R Z4955 u86 86),Z773,Z773⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5478 u86 86),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2521 113),Z6739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7305 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z1031,(R Z5084 u78 78),Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z5684 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R (R Z6921 u6 6) u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3868,(R Z7424 u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4112,(R Z7450 u92 92),(R u65 Z32 65)⟩,⟨Z1097,(R (R (R Z5110 u78 78) u87 87) u112 112),Z1097,Z1097⟩,⟨Z1882,(R Z5728 u102 102),Z1882,Z1882⟩,⟨Z2816,(R Z6942 u6 6),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4352 u86 86) u112 112),Z7637,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1260 26),Z5252,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z6050 u6 6),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3002 43),(R Z7031 u6 6),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4640 u102 102),(R Z7746 u92 92),(R Z590 u16 16)⟩,⟨(R u26 Z1428 26),Z5384,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2310 45),Z6404,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3392,Z7225,Z3392,Z3392⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4998,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u63 Z1592 63),(R Z5533 u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2576 49),Z6801,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3656,(R Z7338 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u78 78),Z7486,(R u1 Z89 1)⟩,⟨Z1153,(R Z5148 u78 78),Z1153,Z1153⟩,⟨(R Z1965 u6 6),(R (R Z5763 u102 102) u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u64 Z2849 64),(R Z6966 u6 6),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4404 u87 87) u112 112),Z7656,(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1314 26),Z5278,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2204,Z6122,Z2204,Z2204⟩,⟨(R u64 Z3070 64),Z7092,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4712,Z7791,(R u45 Z622 45)⟩,⟨Z1492,(R (R (R Z5426 u86 86) u87 87) u112 112),Z1492,Z1492⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3456,(R Z7249 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z990,(R Z5032 u102 102),Z990,Z990⟩,⟨Z1654,(R (R Z5562 u87 87) u102 102),Z1654,Z1654⟩,⟨Z2652,Z6850,Z2652,Z2652⟩,⟨Z3716,(R (R Z7358 u16 16) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4224 u102 102),Z7535,(R u8 Z146 8)⟩,⟨Z1171,(R (R Z5178 u78 78) u112 112),Z1171,Z1171⟩,⟨Z2038,(R Z5792 u102 102),Z2038,Z2038⟩,⟨Z2873,(R Z6984 u6 6),Z2873,Z2873⟩⟩,⟨⟨Z459,Z4504,(R Z7690 u92 92),Z459⟩,⟨(R u26 Z1333 26),Z5307,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3191 126),Z7149,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z4931,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1518,(R Z5460 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2509 113),Z6664,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7290,Z3546,Z3546⟩⟩,⟨⟨Z1006,(R (R Z5068 u78 78) u112 112),Z1006,Z1006⟩,⟨Z1754,Z5660,Z1754,Z1754⟩,⟨Z2675,(R Z6906 u6 6),Z2675,Z2675⟩,⟨Z3793,Z7402,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z191,(R Z4296 u112 112),(R Z7589 u92 92),Z191⟩,⟨Z1216,(R Z5213 u86 86),Z1216,Z1216⟩,⟨(R u8 Z2059 8),(R Z5853 u112 112),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u113 Z2937 113),(R Z7006 u6 6),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4568,Z7723,(R u43 Z531 43)⟩,⟨(R Z1408 u92 92),Z5352,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6312 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7190,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z809,(R Z4959 u86 86),Z809,Z809⟩,⟨(R u63 Z1576 63),(R (R Z5485 u86 86) u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2525 49),(R Z6766 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,(R (R Z7310 u16 16) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5091 u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1830 107),(R Z5693 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2726 113),(R (R Z6925 u6 6) u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3882,Z7429,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u78 78),Z7435,(R u65 Z21 65)⟩,⟨Z1045,(R (R Z5096 u78 78) u86 86),Z1045,Z1045⟩,⟨Z1856,Z5702,Z1856,Z1856⟩,⟨(R u126 Z2762 126),(R (R Z6930 u6 6) u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4328 u86 86),Z7598,(R u65 Z221 65)⟩,⟨Z1223,(R Z5219 u86 86),Z1223,Z1223⟩,⟨(R u8 Z2064 8),Z5972,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u26 Z2966 26),(R Z7012 u6 6),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4578,(R Z7733 u92 92),(R u107 Z551 107)⟩,⟨(R u26 Z1415 26),Z5367,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2252 43),Z6332,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7198,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1581 63),(R (R Z5499 u86 86) u112 112),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2549 113),(R Z6775 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R Z7318 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4134 u78 78) u87 87),Z7456,(R u65 Z62 65)⟩,⟨Z1106,(R Z5129 u78 78),Z1106,Z1106⟩,⟨Z1888,(R Z5743 u112 112),Z1888,Z1888⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6950 u6 6),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z300,(R Z4374 u87 87),(R Z7643 u92 92),Z300⟩,⟨(R Z1301 u90 90),(R Z5260 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6064 u6 6) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7053 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z602,(R Z4674 u112 112),(R Z7764 u92 92),Z602⟩,⟨Z1438,(R Z5394 u102 102),Z1438,Z1438⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3401,Z7233,Z3401,Z3401⟩⟩,⟨⟨Z959,(R Z5007 u112 112),Z959,Z959⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5539 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2603 113),Z6815,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,(R Z7344 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4176 u78 78),Z7504,(R u1 Z104 1)⟩,⟨Z1158,(R Z5154 u78 78),Z1158,Z1158⟩,⟨Z1996,Z5770,Z1996,Z1996⟩,⟨(R u64 Z2854 64),(R (R Z6972 u6 6) u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4474,Z7673,(R u8 Z372 8)⟩,⟨(R u26 Z1319 26),(R (R Z5287 u102 102) u112 112),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2214 43),Z6152,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7125,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4909 u78 78),Z7843,(R u109 Z657 109)⟩,⟨Z1499,(R Z5445 u86 86),Z1499,Z1499⟩,⟨(R u45 Z2336 45),Z6486,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,(R Z7255 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z995,(R Z5047 u112 112),Z995,Z995⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5572 u87 87) u112 112),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2661,(R Z6886 u6 6),Z2661,Z2661⟩,⟨Z3737,(R Z7368 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4236 u112 112),(R Z7568 u92 92),(R u8 Z160 8)⟩,⟨(R u8 Z1204 8),(R Z5187 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2048,(R Z5808 u112 112),Z2048,Z2048⟩,⟨Z2885,(R (R Z6994 u6 6) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z489,Z4530,(R Z7695 u92 92),Z489⟩,⟨Z1381,(R (R Z5319 u86 86) u102 102),Z1381,Z1381⟩,⟨(R u107 Z2236 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3204 126),(R Z7174 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4942,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u26 Z1525 26),(R (R Z5468 u86 86) u112 112),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2514 113),(R Z6719 u6 6),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R (R Z7297 u16 16) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z1018,(R Z5076 u78 78),Z1018,Z1018⟩,⟨(R Z1779 u102 102),Z5669,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2688 49),(R Z6913 u6 6),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3811,(R Z7413 u92 92),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u87 87),Z7442,(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5103 u78 78) u87 87),Z1088,Z1088⟩,⟨Z1863,Z5714,Z1863,Z1863⟩,⟨(R u63 Z2795 63),(R Z6935 u6 6),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4336 u86 86),Z7608,(R u65 Z231 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5229 u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2068 8),(R Z6034 u6 6),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u126 Z2978 126),(R Z7018 u6 6),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4604 u112 112),(R Z7737 u92 92),(R u107 Z558 107)⟩,⟨Z1419,Z5373,Z1419,Z1419⟩,⟨(R u107 Z2276 107),Z6342,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3317,Z7206,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4975 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1585 63),(R Z5523 u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2553 113),(R Z6783 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R Z7325 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u78 78),Z7464,(R u65 Z66 65)⟩,⟨(R Z1116 u6 6),(R Z5134 u78 78),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1913,Z5754,Z1913,Z1913⟩,⟨(R u64 Z2842 64),(R Z6959 u6 6),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z320,(R Z4382 u87 87),(R Z7648 u92 92),Z320⟩,⟨Z1306,Z5265,Z1306,Z1306⟩,⟨Z2175,(R Z6072 u6 6),Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R Z7059 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4684,Z7774,(R Z612 u92 92)⟩,⟨Z1473,(R Z5408 u112 112),Z1473,Z1473⟩,⟨(R u109 Z2320 109),Z6452,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3436,(R Z7238 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z982,(R Z5016 u112 112),Z982,Z982⟩,⟨Z1625,(R (R Z5546 u87 87) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2614 113),Z6826,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3688,(R Z7348 u16 16),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4206,(R Z7512 u92 92),(R u65 Z118 65)⟩,⟨Z1162,(R Z5162 u78 78),Z1162,Z1162⟩,⟨(R Z2018 u47 47),Z5776,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u64 Z2858 64),(R Z6976 u6 6),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4488,Z7678,(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1323 26),Z5294,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2223 43),Z6174,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7134 u92 92),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4913 u78 78) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1504,(R Z5450 u86 86),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6520,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,Z7270,Z3500,Z3500⟩⟩,⟨⟨Z999,(R (R Z5058 u78 78) u86 86),Z999,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5578 u87 87) u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2666,(R Z6895 u6 6),Z2666,Z2666⟩,⟨Z3759,(R Z7384 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z176,(R Z4256 u86 86),Z7574,Z176⟩,⟨(R u8 Z1209 8),Z5197,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2052,(R (R Z5823 u102 102) u112 112),Z2052,Z2052⟩,⟨(R Z2891 u128 128),(R (R Z6998 u6 6) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4538,Z7703,(R (R Z508 u78 78) u90 90)⟩,⟨Z1385,(R Z5324 u86 86),Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z6298,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R Z7178 u16 16) u92 92),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z764,Z4949,Z764,Z764⟩,⟨Z1533,(R Z5475 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2518 113),(R Z6727 u6 6),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3582,(R Z7301 u16 16),Z3582,Z3582⟩⟩,⟨⟨Z1025,(R (R Z5080 u78 78) u102 102),Z1025,Z1025⟩,⟨Z1784,(R Z5681 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2712 113),(R (R Z6918 u6 6) u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3843,Z7419,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4096,(R Z7447 u92 92),(R u65 Z29 65)⟩,⟨(R Z1093 u86 86),(R (R (R Z5107 u78 78) u87 87) u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1876,Z5722,Z1876,Z1876⟩,⟨(R u63 Z2805 63),(R Z6939 u6 6),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4346 u86 86),(R Z7633 u92 92),(R u65 Z239 65)⟩,⟨(R u26 Z1255 26),Z5247,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z6041 u6 6),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2989 126),(R Z7025 u6 6),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4626 u102 102),(R Z7743 u92 92),(R Z587 u16 16)⟩,⟨(R u26 Z1425 26),Z5378,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2300 45),(R Z6364 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3352,(R Z7217 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z894 26),(R Z4994 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1589,(R Z5528 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z7332 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),Z7474,(R u65 Z70 65)⟩,⟨Z1150,(R (R Z5143 u78 78) u112 112),Z1150,Z1150⟩,⟨Z1944,Z5758,Z1944,Z1944⟩,⟨Z2846,(R Z6963 u6 6),Z2846,Z2846⟩⟩,⟨⟨(R Z348 u72 72),(R Z4396 u87 87),Z7653,(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),(R Z5272 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2201,(R Z6094 u6 6),Z2201,Z2201⟩,⟨(R u64 Z3063 64),Z7083,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4698 u112 112),Z7784,(R Z616 u92 92)⟩,⟨Z1489,(R (R Z5420 u86 86) u87 87),Z1489,Z1489⟩,⟨(R u109 Z2326 109),Z6460,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,Z7245,Z3452,Z3452⟩⟩,⟨⟨Z986,(R Z5024 u112 112),Z986,Z986⟩,⟨(R u64 Z1643 64),(R (R Z5554 u87 87) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2628,(R Z6840 u92 92),Z2628,Z2628⟩,⟨Z3712,(R (R Z7354 u16 16) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4214,Z7531,(R u65 Z128 65)⟩,⟨Z1166,(R (R Z5169 u78 78) u102 102),Z1166,Z1166⟩,⟨Z2026,(R Z5789 u102 102),Z2026,Z2026⟩,⟨Z2869,(R Z6980 u6 6),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4498,Z7683,(R u65 Z440 65)⟩,⟨(R u26 Z1327 26),Z5300,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),(R Z6194 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),Z7140,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4918 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1515,(R (R Z5456 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z7285,Z3533,Z3533⟩⟩,⟨⟨Z1003,(R Z5064 u78 78),Z1003,Z1003⟩,⟨Z1731,Z5657,Z1731,Z1731⟩,⟨Z2672,(R Z6902 u6 6),Z2672,Z2672⟩,⟨Z3764,(R Z7392 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4276,Z7580,(R Z188 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5210 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2056 8),(R (R Z5829 u102 102) u112 112),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u113 Z2921 113),(R Z7003 u6 6),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4560 u102 102),Z7708,Z512⟩,⟨Z1400,(R (R Z5332 u87 87) u102 102),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z6306,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u63 Z3215 63) 64),(R Z7184 u16 16),(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨Z774,(R Z4956 u86 86),Z774,Z774⟩,⟨Z1572,(R (R Z5482 u86 86) u102 102),Z1572,Z1572⟩,⟨Z2522,(R Z6748 u16 16),Z2522,Z2522⟩,⟨Z3593,(R Z7307 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z1034,(R Z5085 u78 78),Z1034,Z1034⟩,⟨(R u107 Z1818 107),Z5687,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,Z7425,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4124 u78 78),(R Z7451 u92 92),(R u65 Z34 65)⟩,⟨Z1099,(R (R Z5111 u78 78) u87 87),Z1099,Z1099⟩,⟨Z1883,(R Z5729 u102 102),Z1883,Z1883⟩,⟨Z2819,(R Z6943 u6 6),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4357 u86 86),Z7638,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1261 26),(R Z5253 u112 112),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6052 u6 6),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3009 43),(R Z7032 u6 6),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4652,(R Z7757 u92 92),(R Z591 u16 16)⟩,⟨(R u26 Z1429 26),(R Z5385 u112 112),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2311 45),Z6408,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3393,Z7227,Z3393,Z3393⟩⟩,⟨⟨(R Z932 u86 86),Z4999,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1599,(R (R Z5534 u87 87) u102 102),Z1599,Z1599⟩,⟨(R u49 Z2579 49),Z6806,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3670,(R Z7339 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4168 u78 78),Z7489,(R u1 Z90 1)⟩,⟨Z1154,(R (R Z5149 u78 78) u102 102),Z1154,Z1154⟩,⟨(R Z1966 u6 6),(R Z5764 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2850,(R Z6967 u6 6),Z2850,Z2850⟩⟩,⟨⟨(R Z352 u87 87),(R Z4408 u87 87),Z7657,(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),Z5279,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2206,Z6124,Z2206,Z2206⟩,⟨Z3080,Z7098,Z3080,Z3080⟩⟩,⟨⟨(R u45 Z625 45),(R Z4904 u78 78),Z7813,(R u45 Z625 45)⟩,⟨Z1493,(R (R Z5427 u86 86) u87 87),Z1493,Z1493⟩,⟨(R u45 Z2330 45),Z6476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R Z7250 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z991,(R Z5033 u102 102),Z991,Z991⟩,⟨Z1659,(R (R Z5563 u87 87) u102 102),Z1659,Z1659⟩,⟨Z2653,Z6851,Z2653,Z2653⟩,⟨Z3721,(R (R Z7360 u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4228,Z7536,(R u8 Z152 8)⟩,⟨Z1172,(R Z5179 u78 78),Z1172,Z1172⟩,⟨Z2043,(R Z5797 u112 112),Z2043,Z2043⟩,⟨Z2876,(R Z6988 u6 6),Z2876,Z2876⟩⟩,⟨⟨(R u26 Z471 26),Z4514,(R Z7691 u92 92),(R u26 Z471 26)⟩,⟨Z1360,(R Z5315 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z6220,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3193 126),Z7150,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z724,(R Z4932 u112 112),Z724,Z724⟩,⟨Z1519,(R Z5461 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2510 113),Z6704,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,(R Z7293 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z1007,(R Z5069 u78 78),Z1007,Z1007⟩,⟨Z1755,(R Z5664 u102 102),Z1755,Z1755⟩,⟨Z2676,(R (R Z6907 u6 6) u92 92),Z2676,Z2676⟩,⟨Z3794,Z7405,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4300,(R Z7592 u92 92),(R Z192 u72 72)⟩,⟨(R u8 Z1217 8),(R (R Z5214 u86 86) u102 102),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2060,(R Z5854 u112 112),Z2060,Z2060⟩,⟨Z2942,(R Z7007 u6 6),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R Z4570 u112 112),Z7724,(R u107 Z542 107)⟩,⟨(R Z1409 u92 92),Z5357,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2248 43),Z6314,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7191,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R Z4960 u86 86),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1577,(R (R Z5489 u86 86) u112 112),Z1577,Z1577⟩,⟨(R u49 Z2526 49),(R Z6767 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,(R Z7311 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5092 u78 78) u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,Z5694,Z1833,Z1833⟩,⟨Z2731,(R (R Z6926 u6 6) u16 16),Z2731,Z2731⟩,⟨Z3883,Z7430,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32053 ok32053)
