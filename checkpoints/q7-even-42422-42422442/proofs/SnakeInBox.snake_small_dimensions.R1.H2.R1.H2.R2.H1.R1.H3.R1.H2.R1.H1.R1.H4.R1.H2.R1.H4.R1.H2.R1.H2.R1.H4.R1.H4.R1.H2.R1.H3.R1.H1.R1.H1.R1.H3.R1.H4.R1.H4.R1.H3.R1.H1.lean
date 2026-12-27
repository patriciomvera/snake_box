import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s30857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 113262583201856) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1071972722408276028) (lf 13893197963) (lf 13893197963)) (node (lf 16712081641) (lf 1062939682751217700) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731907717) (lf 3178869) (lf 9731907717) (lf 9731907717)) (node (lf 7717953587) (lf 8265096213702441074752) (lf 7717953587) (lf 7717953587)) (node (lf 16174948497) (lf 8560054936911655288840) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 6789203550022498926628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605734408) (lf 16644333688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8120705081) (lf 122606285078542) (lf 8120705081) (lf 8120705081)) (node (lf 1007709) (lf 8707628891700623392780) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1062947375842476080) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 9150666003643397701648) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 950373881590972452) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8560145012202737745934) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 8707908139066776682552) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 131955220676686) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611341) (lf 1071979320820219984) (lf 15906611341) (lf 15906611341)) (node (lf 16846250155) (lf 104464342564912) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 9150593983432754987092) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 7231970428395444469768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107241) (lf 130852890460196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 1135014321366990912) (lf 1812111379) (lf 1812111379)) (node (lf 16845889725) (lf 1071979316391034894) (lf 16845889725) (lf 16845889725)) (node (lf 1728667) (lf 8560090967907697573900) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 1062952873400696880) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 319523) (lf 1008900880973791260) (lf 319523) (lf 319523)) (node (lf 106115624272032) (lf 1062965521677123622) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693605) (lf 6272631656766815633428) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8560226102284798001212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 138555109113976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405532684431) (lf 1099009165123027054) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726061) (lf 1044938478381236284) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940491) (lf 109964249595932) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025331) (lf 122604673695752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 78074720927756) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 882798990016774186) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 1135043453861691459) (lf 14295408787) (lf 14295408787)) (node (lf 1126003272882405530) (lf 1071972719723921428) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 16980353237) (lf 107761535320076) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 1099005860212703280) (lf 17114833147) (lf 17114833147))) (node (node (lf 12148056197) (lf 1135020364117164060) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 116012436029488) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 882786895388868628) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 129755526299716) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 7449436175) (lf 8855446060660679245876) (lf 7449436175) (lf 7449436175)) (node (lf 12396716465226540187664) (lf 7010402333927667777544) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 91270471270436) (lf 8523735143) (lf 8523735143))) (node (node (lf 113259362508938) (lf 12886237248) (lf 113259362508938) (lf 113259362508938)) (node (lf 9002857885867424759972) (lf 950349690724188172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 1062937482385784844) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028069) (lf 104465013653546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805747849) (lf 131951059927056) (lf 10805747849) (lf 10805747849)) (node (lf 12953559213) (lf 129756533358700) (lf 12953559213) (lf 12953559213)) (node (lf 8302034753247350751392) (lf 765690005200125966) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088509751603462204) (lf 8707908135768241799218) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416491657) (lf 116559775957036) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 950362887816708152) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 104463537258516) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457327) (lf 134156391448686) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 136352327729216) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027415693) (lf 12617244732) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 11141382182) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 3408249) (lf 1187977) (lf 1187977)) (node (lf 16308920467) (lf 8855446067257749012544) (lf 16308920467) (lf 16308920467)) (node (lf 8855446076609906933904) (lf 846751500763267080) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 8707691955289546227748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520417992841) (lf 17046683683) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526453) (lf 1004396184921784334) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 801717702841729036) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 855785088431358000) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 12080021532) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568176) (lf 1071972720797663268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 9002947934765865107470) (lf 1990891) (lf 1990891)) (node (lf 1148555360443547838) (lf 130854232637496) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 123159530176596) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298791052) (lf 1062977069569114216) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727060930667) (lf 130852622024752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 9372026976508780085344) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 104462731952136) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 846767993437683750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10403094675) (lf 1135023665269669972) (lf 10403094675) (lf 10403094675)) (node (lf 12684976283) (lf 116009215361044) (lf 12684976283) (lf 12684976283)) (node (lf 9224371956932425629850) (lf 6936804511016068513804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 12751192112) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368227) (lf 1008905279020367900) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 14161330214) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 8707601874500905631764) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 127555966140476) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 3288686631) (lf 8855392013067104190508) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092016033906830) (lf 16376389748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 12751994942) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 131954482479132) (lf 11611021453) (lf 11611021453)) (node (lf 134702322573477) (lf 950373879711924232) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 6789068428839538032652) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 1098971775351783466) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295670933) (lf 864770297587531792) (lf 14295670933) (lf 14295670933)) (node (lf 35738221977629) (lf 116009483894820) (lf 35738221977629) (lf 35738221977629)) (node (lf 1040479) (lf 129751768203276) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 15838576688) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412526040113556504708) (lf 1135023662652096540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 129757338239024) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 9932505108) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 9003056057440805912656) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 9298239976024551850036) (lf 4362477613) (lf 4362477613)) (node (lf 14027448465) (lf 8707529810309797806088) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735783) (lf 6936741473815424745508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 116007872364556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901705) (lf 6567779557548658819084) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 107763548586026) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563844233) (lf 7600833256674315042832) (lf 14563844233) (lf 14563844233)) (node (lf 16980091053) (lf 134154579869812) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 846754799298150414) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 129754318340146) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101166211170440) (lf 138550008840236) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035209) (lf 1062965522885083192) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196226605860044872) (lf 9003056024455457079316) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 116561655005256) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832771269) (lf 14161526846) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 846770199171924010) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 9298276011418640646208) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 1044909887320358920) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 9002857874867945439268) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697043081) (lf 878307492533633076) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 1004400582968360974) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 936825693676109836) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 1062950674377408560) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606860) (lf 14227767324) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047669808) (lf 1004396186532397094) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 130851414065166) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 8707718990081450033212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 139652204838996) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 1099005866588143720) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144620) (lf 1098976176351641650) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299813) (lf 9372081028500401651824) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 130851011411976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506990739664) (lf 8560136018197622521894) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 16845889715) (lf 122605479002132) (lf 16845889715) (lf 16845889715)) (node (lf 6510321693) (lf 7231970430594467725324) (lf 6510321693) (lf 6510321693)) (node (lf 1121531562716496056) (lf 13153894448) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10773132750418740527108) (lf 1008911876090232860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 1004410480452206634) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 765693303735009300) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 134153036005436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 4228259879) (lf 7822284277342989189172) (lf 4228259879) (lf 4228259879)) (node (lf 44535523123217) (lf 630578717843881992) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 13959954512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973579) (lf 11543085091) (lf 1140973579) (lf 1140973579)) (node (lf 134702859493557) (lf 1071972718918615048) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827015) (lf 8707529812508821061644) (lf 1827015) (lf 1827015)) (node (lf 112434676557187077582389300) (lf 8707664936990316838954) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237139) (lf 1143993478645252112) (lf 1237139) (lf 1237139)) (node (lf 68723839311901) (lf 14161281072) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 765699907113009166) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 9002839868166017318962) (lf 2056427) (lf 2056427))) (node (node (lf 15503515783) (lf 1117024657037197340) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 1728560) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 97866467393556) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 130855843250256) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188989884648439812) (lf 3375473) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7583834161) (lf 7822320312737077985344) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353743) (lf 846764700003172360) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 801730896981262372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437260579666500304918) (lf 950363984375562252) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1777877) (lf 9002749775282748817420) (lf 1777877) (lf 1777877)) (node (lf 139104664330421) (lf 127554758180906) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139169) (lf 7379562399781945344016) (lf 14564139169) (lf 14564139169)) (node (lf 1135012671898681516) (lf 950350791846445092) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942187) (lf 8707664921597154050062) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 7231979461982978293816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127555698213000) (lf 113261777895476) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262138234951729288) (lf 14966784056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 130851816718356) (lf 136904835915977) (lf 136904835915977)) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 138551887888456) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513037) (lf 14161576004) (lf 15906513037) (lf 15906513037)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 9150666034429723279432) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 8560090965708674318344) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 114360215797796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936828446616682632) (lf 1135014320561684532) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2039993) (lf 950363984509779982) (lf 2039993) (lf 2039993)) (node (lf 2056415) (lf 1098955282677366796) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164312) (lf 855787287454646320) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813457) (lf 16912449564) (lf 15100813457) (lf 15100813457)) (node (lf 106115691389089) (lf 950362886608748582) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 801728704534691860) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 7674728343549600366652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 139653010145376) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 1099008065611399276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 936849888300892216) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652997286160605194) (lf 13087408144) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 93091568025198314593222676) (lf 122606285029384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729111) (lf 639588116121894924) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 134151559610406) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1144037463741677664) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295240175770) (lf 1004410478975811604) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 9002857861673805905932) (lf 15101305045) (lf 15101305045)) (node (lf 8389615731) (lf 1098992666072973360) (lf 8389615731) (lf 8389615731))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 116011093688368) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 93468420816916) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 129755123646526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 7449600049) (lf 9298086853637220974644) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192777) (lf 720654014831771656) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1071986464424575084) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460773) (lf 950337596096102412) (lf 134702859460773) (lf 134702859460773)) (node (lf 1630359) (lf 765699906978791436) (lf 1630359) (lf 1630359)) (node (lf 136905641320629) (lf 8560136020396645777450) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416376981) (lf 109960827043856) (lf 12416376981) (lf 12416376981)) (node (lf 68723570745373) (lf 116011094507580) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457348688) (lf 1071944681774759950) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 7674728338052042227762) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15637733541) (lf 98967589650476) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 1062965522482430002) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 7010609506107596963860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 130857453863016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 62125695672337) (lf 8265069192104676802624) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948553) (lf 6567806576947399835656) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374734) (lf 1062939679261065252) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44533509398541) (lf 16107044899) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544570589206) (lf 1098994316951322636) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 16711885001) (lf 6567806579146423091212) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618382004) (lf 134151828045866) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 972878685320429716) (lf 8855446040869469945872) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8523358271) (lf 950360687451242532) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 7674692289463813898254) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 107764488110136) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11611234443) (lf 136351522422836) (lf 11611234443) (lf 11611234443)) (node (lf 1695947) (lf 1044951124644003900) (lf 1695947) (lf 1695947)) (node (lf 16175145189) (lf 801730904363253796) (lf 16175145189) (lf 16175145189)) (lf 3522869))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 116561118134336) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 1098994320172548156) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 1098968479770247204) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 11289920812058490978322) (lf 8855392024062220468288) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085524113) (lf 8707628889501600137224) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 8707664933691781955620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 16644595832) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023605) (lf 950349690858405902) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 8781415867995595816972) (lf 761883) (lf 761883)) (node (lf 8523817079) (lf 1098976173398310960) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378259) (lf 9298239956233342550032) (lf 1946378259) (lf 1946378259)) (node (lf 35738356260913) (lf 1044951123033391140) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 104463134605326) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 8781713129760258621496) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 136353267253326) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472298791108) (lf 1098994321514725456) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15772246187) (lf 114359947362352) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 9298167936022699835476) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771141) (lf 7674692286165279014920) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 134151425392676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 1135017070347386952) (lf 3422724115) (lf 3422724115)) (node (lf 12685041835) (lf 1098994317085540366) (lf 12685041835) (lf 12685041835)) (node (lf 2056395) (lf 8707664920497642422284) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 1071960072789655600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 1080958476085461020) (lf 352291) (lf 352291)) (node (lf 106115490054304) (lf 1071972720931880998) (lf 106115490054304) (lf 106115490054304)) (node (lf 7852564549) (lf 738671705970737172) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8781587031169715273788) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 139654620758136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 15973638254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 1062952876890751036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 116559171977244) (lf 11610988683) (lf 11610988683)) (node (lf 103915996995749) (lf 1004400582565707784) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827033) (lf 6272559594774731063308) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 1044928579018031146) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 1135043458626453624) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372394033306) (lf 1098994317488193556) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2072797) (lf 114358605185036) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 15570108464) (lf 16980599027) (lf 16980599027))) (node (node (lf 15369412773) (lf 1144027563506122780) (lf 15369412773) (lf 15369412773)) (node (lf 5302198343) (lf 127557509644336) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 1044916484390125588) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 130855037943876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 7449600039) (lf 9150593965840568942644) (lf 7449600039) (lf 7449600039)) (node (lf 14027448521) (lf 78074452492296) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 765702099828031524) (lf 8523735119) (lf 8523735119))) (node (node (lf 113259362508934) (lf 13087801408) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857885867424759956) (lf 1004392886252634124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901717) (lf 10738565132) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028053) (lf 7674728333653995716650) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458901) (lf 136349106503696) (lf 12416458901) (lf 12416458901)) (node (lf 16980123837) (lf 129757338665068) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764448) (lf 6936741461720796839950) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245805) (lf 127555295051826) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15637880997) (lf 123156845821996) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 1004406083345154104) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860044900) (lf 8707745989688981749780) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 138551351017536) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906463941) (lf 14966816828) (lf 15906463941) (lf 15906463941)) (node (lf 7449976939) (lf 93469226172458) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490069641) (lf 3424633) (lf 13490069641) (lf 13490069641)) (node (lf 1089970077883973778) (lf 9150666030031676768320) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 855758700152225800) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 9002839860469435924516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184565) (lf 116008006582286) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007643) (lf 828739301008605196) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 882806686598234160) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478020865789331144716) (lf 12885426204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568176) (lf 1098994318561935396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315)) (node (lf 1148555359906676926) (lf 134152767569976) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 131955623329876) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970471896088716) (lf 1062977070374420584) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930661) (lf 1310768) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 9298276029010826690656) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 107761266884616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 11140464678) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 1135023667417153620) (lf 12013707411) (lf 12013707411)) (node (lf 16845873323) (lf 950349691261059092) (lf 16845873323) (lf 16845873323)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 936856480001851440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400995) (lf 1116991671687872540) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 14966636582) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 9003074060844199149628) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 4228259883) (lf 8855446056262632734764) (lf 4228259883) (lf 4228259883)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1062957274937262148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 136352529055772) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 1044951121154342920) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 6936642381429482881036) (lf 1728711) (lf 1728711)) (node (lf 66528305913909) (lf 11408900138) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283269) (lf 1008885487810871312) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723839311925) (lf 122606553661476) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 130851279847436) (lf 1843423) (lf 1843423)) (node (lf 17114816747) (lf 15972810800) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 1080987063388209180) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 130856044576816) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 6789203541226405904404) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 127557308317776) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133315338247) (lf 3309933) (lf 40133315338247) (lf 40133315338247)) (node (lf 3288702993) (lf 9372026952319524274228) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573321) (lf 81372987424776) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 8707628904894762926116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854093) (lf 13826023502) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228325427) (lf 122604942131212) (lf 4228325427) (lf 4228325427)) (node (lf 15101272277) (lf 6789140486433576091660) (lf 15101272277) (lf 15101272277)) (node (lf 136905641074869) (lf 8560226092389193351210) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14564139157) (lf 8855211853688846254096) (lf 14564139157) (lf 14564139157)) (node (lf 106115557138605) (lf 134155385176180) (lf 106115557138605) (lf 106115557138605)) (node (lf 876645) (lf 936826793187737614) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 130853829984306) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127555698213028) (lf 139649520484396) (lf 127555698213028) (lf 127555698213028)) (node (lf 8560262142083443769540) (lf 1071972722139840568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196226605860028488) (lf 127553281785876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 123158724870216) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906513093) (lf 14966833214) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 8855392028460266979400) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 1062924286098276360) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 103365099356196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114909770817677) (lf 954870335466537012) (lf 114909770817677) (lf 114909770817677)) (node (lf 1581241) (lf 950360685974847502) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 1044912086343614476) (lf 2056413) (lf 2056413)) (node (lf 1144050661371822310) (lf 1071957873766367280) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 85837127663780156267462668) (lf 15033171996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913452080) (lf 122606686961702) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 134149948997646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 8781505966376422457404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 131956428636256) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 15570985064) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 11946688562) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 80999653353768227677749252) (lf 9663963152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325524299797) (lf 1004379691844468744) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 134149546344456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 103365233573926) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 1135030264486920288) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819194011) (lf 950360686377500692) (lf 12819194011) (lf 12819194011)) (node (lf 8389369941) (lf 7674692288364302270476) (lf 8389369941) (lf 8389369941)) (node (lf 1121530463204868280) (lf 1044949469739221040) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10773348927599370608674) (lf 1080969471201902620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940565910645915652) (lf 1071979318270083114) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 7231889370199221420052) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 107764890763326) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 3288653839) (lf 9150449850652492824628) (lf 3288653839) (lf 3288653839)) (node (lf 62128917192783) (lf 6567671468958578475016) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 1062977066146562152) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973575) (lf 11544059948) (lf 1140973575) (lf 1140973575)) (node (lf 101716973625493) (lf 1071979315988381704) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023647) (lf 9002677717688710758412) (lf 2023647) (lf 2023647)) (node (lf 112434528969722038816768052) (lf 97867943788586) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237127) (lf 94567664025616) (lf 1237127) (lf 1237127)) (node (lf 33538661785629) (lf 14966587440) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517712) (lf 87970460073998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 101167015591986) (lf 2072701) (lf 2072701))) (node (node (lf 126455045701766) (lf 1135039055815114780) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 1826864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 134154378182736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885118226438) (lf 3408241) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7583703057) (lf 8265042170506912530496) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 1062937482117349384) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762366017742) (lf 828752495148138532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398543) (lf 15033720928) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512784544570687526) (lf 1004407179904008204) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 15101272265) (lf 90169349013516) (lf 15101272265) (lf 15101272265)) (node (lf 134705544077493) (lf 9003074050948594499626) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14564139145) (lf 8265006115321614434320) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 1004396186398179364) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 97866064740366) (lf 876611) (lf 876611)) (node (lf 1139548161054572732) (lf 7674701319752812838968) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127555698196616) (lf 116560312827956) (lf 127555698196616) (lf 127555698196616)) (node (lf 8560262142083443769480) (lf 950363987596787772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 134150351650836) (lf 16712016103) (lf 16712016103)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 139651399532616) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611397) (lf 14966882372) (lf 15906611397) (lf 15906611397)) (node (lf 16846282987) (lf 1098971778305130538) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 8855392031758801862734) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 8707664918298619166728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 127554355527716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936836693155233932) (lf 954870336271843392) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12819341491) (lf 1004407180038225934) (lf 12819341491) (lf 12819341491)) (node (lf 1826971) (lf 9395634188) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164280) (lf 882808885621522480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15101075617) (lf 17046683676) (lf 15101075617) (lf 15101075617)) (node (lf 106115557171361) (lf 950363986120392742) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 828750302298963988) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 8560172059089269456956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 136355548954736) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967755) (lf 1099008066416705644) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 12349341752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 1335324) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447603) (lf 950350789967396872) (lf 103916265447603) (lf 103916265447603)) (node (lf 974919) (lf 6936615359831718608908) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 801734195516145706) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931262867980292) (lf 1144046257687216240) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004373065187498) (lf 1044957719029415956) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 103363488743436) (lf 1843421) (lf 1843421)) (node (lf 8389615723) (lf 13959299120) (lf 8389615723) (lf 8389615723))) (node (node (lf 12148121765) (lf 1135017065582231580) (lf 12148121765) (lf 12148121765)) (node (lf 15369674949) (lf 122608163455024) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 801722100888240148) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 130854635290686) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 7449485327) (lf 8265096207105371308084) (lf 7449485327) (lf 7449485327)) (node (lf 53331750363153) (lf 6272532570977943535624) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 15839002732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79174434898054) (lf 12080930868) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702859460757) (lf 1004380791624548364) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 87970325856268) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 8707709972986590625834) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805764233) (lf 113259361976336) (lf 10805764233) (lf 10805764233)) (node (lf 11658630518499183001628) (lf 122608164274236) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1585320401457315920) (lf 10738581518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 8560172053591711318066) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416508041) (lf 105564659515436) (lf 12416508041) (lf 12416508041)) (node (lf 99135754527527676485877828) (lf 1062972119552196658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 8707709960891962720276) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260715) (lf 134155988795496) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (node (lf 62126769446929) (lf 8855365002464456196160) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027399313) (lf 7010528434717234380808) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788341966) (lf 1071946878650023972) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44533509398537) (lf 16107462768) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 14161117196) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 6789167508031340363788) (lf 1777865) (lf 1777865)) (node (lf 9150688575524852891828) (lf 828760191729549360) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878684649324680) (lf 9150593946049359642640) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1040447) (lf 950362886474530852) (lf 1040447) (lf 1040447)) (node (lf 1925349) (lf 8560136005003482988558) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 8560226100085774745656) (lf 2089087) (lf 2089087))) (node (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1062965523153518652) (lf 1925323) (lf 1925323)) (node (lf 16712016101) (lf 828752502127525924) (lf 16712016101) (lf 16712016101)) (lf 3359031))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 90119) (lf 90119)) (node (lf 33538393350187) (lf 123158187999296) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027415749) (lf 12617146428) (lf 14027415749) (lf 14027415749)) (node (lf 16712016073) (lf 11007164452) (lf 16712016073) (lf 16712016073))) (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 12148170899) (lf 9150539929242110165056) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 93467615510536) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 9002812838871671652388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417992845) (lf 16912769148) (lf 88520417992845) (lf 88520417992845)) (node (lf 1405189058732695604) (lf 950350790370050062) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 680011) (lf 9002776796880513089548) (lf 680011) (lf 680011)) (node (lf 991351) (lf 11945787440) (lf 991351) (lf 991351))) (node (node (lf 1269907) (lf 9372080975723843518480) (lf 1269907) (lf 1269907)) (node (lf 35738356228145) (lf 1062965521542905892) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 107761669537806) (lf 1990887) (lf 1990887)) (node (lf 140204310388927) (lf 9003074058645175894072) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 138552290541646) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280788394124) (lf 14161674320) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9224444023324234301610) (lf 127554087092272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 9150666041026793046100) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 8560136001704948105224) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 8707628905994274553894) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422740499) (lf 1008922877850550356) (lf 3422740499) (lf 3422740499)) (node (lf 12685041819) (lf 14161133582) (lf 12685041819) (lf 12685041819)) (node (lf 1663131) (lf 9002812825677532119052) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 1098981670956531760) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 417827) (lf 1116987273641295900) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1071979318001647654) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 114361826410556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 139654889193596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8191291231262545068174) (lf 15973736558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 12617777212) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743109) (lf 116561319460892) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460787) (lf 950360685572194312) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777863) (lf 666609713886167052) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 1062942977795948586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925125) (lf 9663905808) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 14161182740) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 127552744914956) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 1071986461069115440) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517413499013) (lf 1008922871206674460) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 127558314950704) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1062930883168043028) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 8707908152260916215888) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 7449600015) (lf 9298167918430513791028) (lf 7449600015) (lf 7449600015)) (node (lf 15101206735) (lf 6272559592575707807752) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735787) (lf 6567806592340562624548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113259295359110) (lf 13423108168) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002839869819446395028) (lf 950350790235832332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 6272631652368769122316) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028021) (lf 8560172049193664806954) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563942549) (lf 138548129792016) (lf 14563942549) (lf 14563942549)) (node (lf 12685058221) (lf 130856044986478) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714698912) (lf 8560054940210190172174) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245757) (lf 8781713126461723738162) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637717129) (lf 131952938975276) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 950363987328352312) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 8560226080294565445652) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 139650862661696) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 1071972722542493758) (lf 13624713357) (lf 13624713357)) (node (lf 8255283307) (lf 801734202898137130) (lf 8255283307) (lf 8255283307))) (node (node (lf 13490069641) (lf 3449251) (lf 13490069641) (lf 13490069641)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 882780298319101960) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 101166076067876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817679) (lf 17046683715) (lf 114909770817679) (lf 114909770817679)) (node (lf 1515701) (lf 122605076348942) (lf 1515701) (lf 1515701)) (node (lf 104576584825608356753915930) (lf 846753699786522636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 936849882931986480) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164980977407000588) (lf 13422362652) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047702584) (lf 14161313828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 127552879132686) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 7231979464182001549372) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298741900) (lf 1071984268823871592) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 68727060930605) (lf 828760198708920370) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559947) (lf 3473791) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864341) (lf 9372081019704308629600) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 114358336749576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124990160) (lf 97867675353126) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 950350790772703252) (lf 12819259563) (lf 12819259563)) (node (lf 6510321749) (lf 9002839847275296391180) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521802424) (lf 1044942872669356080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1466531) (lf 1135006070465789980) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 122606955397162) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 90169885884436) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 129754989428796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 3288686607) (lf 9150593961442522431532) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412361) (lf 5460866824533992112136) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 13154648132) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 138551552344092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447589) (lf 1062965519663857672) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635)) (node (lf 68727329300565) (lf 7231925411090868355114) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087049461892) (lf 1080943082922541072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221912093) (lf 122606687879206) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 134149814779916) (lf 1827023) (lf 1827023)) (node (lf 2089211) (lf 16375513136) (lf 2089211) (lf 2089211))) (node (node (lf 319495) (lf 1135030259721961500) (lf 319495) (lf 319495)) (node (lf 13893165191) (lf 130856849883184) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 8707664924895688933396) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3342701) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7583703085) (lf 9298276004821570879540) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595529) (lf 765699906710355976) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 9002776810074652622884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 14228414548) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623079) (lf 950362884863918092) (lf 3825623079) (lf 3825623079)) (node (lf 14564368585) (lf 6936714439023520940044) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 114360618450986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416458889) (lf 9150359758868735950864) (lf 12416458889) (lf 12416458889)) (node (lf 139101174472885) (lf 1728672) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 9529851918) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 134152364916786) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127554490237064) (lf 105565196386356) (lf 127554490237064) (lf 127554490237064)) (node (lf 7969930299079227113608) (lf 1098994319904112696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 9003074038853966594068) (lf 136905372803303) (lf 136905372803303)) (lf 3227955)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 131954818023496) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027366541) (lf 950373883738456132) (lf 14027366541) (lf 14027366541)) (node (lf 16846266603) (lf 936842191719497770) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 9298113886230101524552) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 9127198728) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 104464611000356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817673) (lf 1008913530995081268) (lf 114909770817673) (lf 114909770817673)) (node (lf 16711688377) (lf 1004403881503293454) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 1062926485121531916) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 1098979471933243440) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038557708) (lf 16107044892) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115691421881) (lf 950357389050527782) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315726437) (lf 738678309751390228) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 9002866895261339729980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 136354475212896) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 1071986467847127148) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314358828) (lf 846777895753318456) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987297813) (lf 1004380791356112904) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 720654015100207116) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 114360350015526) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1144037459110920227) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845889707) (lf 950362885400789012) (lf 16845889707) (lf 16845889707)) (node (lf 6241820701) (lf 8707709956493916209164) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 1062963868517138480) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923200854310916) (lf 1116998268757737500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295834821) (lf 14161362986) (lf 14295834821) (lf 14295834821)) (node (lf 15906676901) (lf 8560054943508725055508) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 8781587032269226901566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 7449485351) (lf 9298023803242437673012) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412305) (lf 6936606350433440595976) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484269) (lf 1071984265401319528) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301739535) (lf 11543273516) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025317) (lf 1098994316682887176) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826967) (lf 81373255860236) (lf 1826967) (lf 1826967)) (node (lf 139104933028083) (lf 8707691958588081111082) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805764245) (lf 98965710602256) (lf 10805764245) (lf 10805764245)) (node (lf 68723570810925) (lf 116010423418930) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600517712) (lf 846764700405825550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366077) (lf 103366038880306) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416508069) (lf 1144046255204073500) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 950362887414054962) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 8781713156148537688168) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989885118226436) (lf 3441009) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35737416605713) (lf 8855337980866691924032) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178595473) (lf 10738532360) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788374758) (lf 846766893926055972) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175837705) (lf 15033172035) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544570687510) (lf 1062965519932293132) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16711950553) (lf 91268860657676) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 129753781469226) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 828750302433935496) (lf 8855301925681393827856) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 532543) (lf 116009482977316) (lf 532543) (lf 532543)) (node (lf 942147) (lf 7010591488410552565774) (lf 942147) (lf 942147)) (node (lf 1139548160517701820) (lf 8707718987882426777656) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 950367286131720252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 765702107344224292) (lf 15638257865) (lf 15638257865)) (lf 3391797)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 116562057658446) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832672909) (lf 1044951125986181200) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 11409817642) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 9298113889528636407886) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 8781451894593591590920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 9003074047650059616292) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936836693155233928) (lf 1008913531800387648) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819341483) (lf 1062965520066510862) (lf 12819341483) (lf 12819341483)) (node (lf 1728715) (lf 6789203536828359393292) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466033208) (lf 936852081955274800) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123158188531856) (lf 900814488306286620) (lf 123158188531856) (lf 123158188531856)) (node (lf 869299194305118368) (lf 1004407181648838694) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 1098966279941685268) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 138554572243056) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 15839420524) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484331) (lf 882808891795603516) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997286160605188) (lf 1597468) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101716973740197) (lf 1004393985495842824) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 7231763265011608305676) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 828755793683021866) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 1144046259834699888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004373065187482) (lf 1062965520469164052) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16980386013) (lf 104463000387596) (lf 16980386013) (lf 16980386013)) (node (lf 8523833459) (lf 1062977062656868400) (lf 8523833459) (lf 8523833459))) (node (node (lf 11611185285) (lf 1008919572671741980) (lf 11611185285) (lf 11611185285)) (node (lf 14295801989) (lf 122608297689136) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 828743699055116308) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 134153170223166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 2886000655) (lf 8855392017465150701620) (lf 2886000655) (lf 2886000655)) (node (lf 62127843385361) (lf 639585917098639368) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 15973220462) (lf 8523751535) (lf 8523751535))) (node (node (lf 927820697673220230) (lf 12080144436) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322458773) (lf 116009215295500) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 846764700271607820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576181) (lf 103365502009386) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458903) (lf 116557896908816) (lf 12416458903) (lf 12416458903)) (node (lf 11658900734476825231388) (lf 122608298491966) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123709622460577) (lf 90169483231246) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050138345532) (lf 8707746006181656166450) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637880999) (lf 109962706092076) (lf 15637880999) (lf 15637880999)) (node (lf 99135754491495030974873608) (lf 14161428530) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66528037642341) (lf 9002857866071852417044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 130857722298476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13490004103) (lf 3539313) (lf 13490004103) (lf 13490004103)) (node (lf 11216124835161333661712) (lf 9298086860234290741312) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16175079633) (lf 7231889363602151653384) (lf 16175079633) (lf 16175079633)) (node (lf 1144045712696983758) (lf 1098968476816900132) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750796) (lf 16107044931) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362543157) (lf 14966423564) (lf 4362543157) (lf 4362543157)) (node (lf 2040025) (lf 6936741460621285212172) (lf 2040025) (lf 2040025)) (node (lf 9298262528114529304756) (lf 882803388063301680) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972878685320429704) (lf 9298167898639304491024) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 17114341567) (lf 1004406082002976804) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 8781496933888400261134) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 8707800052675719594040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15771984011) (lf 139650057355316) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 1062972120223285308) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 846766900637040676) (lf 15638241481) (lf 15638241481)) (lf 3277113))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513099) (lf 14161510460) (lf 15906513099) (lf 15906513099)) (node (lf 9150666052579048063176) (lf 765703206855852070) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 9298113881832055013440) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353681) (lf 801715503818473480) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 97867541135396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059469) (lf 16913031292) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 1004393985898496014) (lf 12953526453) (lf 12953526453)) (node (lf 1007691) (lf 93467883945996) (lf 1007691) (lf 1007691)) (node (lf 1040503) (lf 846777889042399280) (lf 1040503) (lf 1040503))) (node (node (lf 1269899) (lf 11543085084) (lf 1269899) (lf 1269899)) (node (lf 35738222010417) (lf 1062972118612672548) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 8781587005880947834894) (lf 1892547) (lf 1892547)) (node (lf 1148555360443678942) (lf 129754720993336) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 139651802185806) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963874826322060) (lf 14966980688) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1941613) (lf 129753110380592) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 64325524332597) (lf 9298239993616737894484) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 103363220307976) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 93469628776486) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 16845873331) (lf 14966439950) (lf 16845873331) (lf 16845873331)) (node (lf 2056347) (lf 97865930522636) (lf 2056347) (lf 2056347)) (node (lf 136905641238713) (lf 12616958000) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351843) (lf 864790088797028380) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1098994318696153126) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 6789140490831622602772) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 8781695117560772362300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 8264952087519248678956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8781650092566125297806) (lf 16376291444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 936853186835775550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940485) (lf 123158389325852) (lf 9731940485) (lf 9731940485)) (node (lf 99517816152213) (lf 950362884595482632) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 6567707499954620760076) (lf 2023641) (lf 2023641)) (node (lf 68727597867061) (lf 1071950177184907306) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408773) (lf 774698303697944592) (lf 14295408773) (lf 14295408773)) (node (lf 35738221977645) (lf 14966489108) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 9003074034455920082956) (lf 778319) (lf 778319)) (node (lf 2072827) (lf 1099008059235991600) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 1080980466318344220) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 129756532932656) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1098959680723877908) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 8781695128555888640080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567661928462) (lf 9150666023434607001652) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 16174948559) (lf 666607514862911496) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 6789167521225479897124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1004393985764278284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967257) (lf 738667307924226060) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205973) (lf 8707746001783609655338) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416360585) (lf 139647641436176) (lf 12416360585) (lf 12416360585)) (node (lf 16980091061) (lf 130856850292846) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976446263456) (lf 93468018163726) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067180221) (lf 9003074055346641010738) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15637880969) (lf 136350985551916) (lf 15637880969) (lf 15637880969)) (node (lf 128106595131529) (lf 950373882933149752) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 8707908119275567382548) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260721)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 113263120072776) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906463885) (lf 1071979319612260414) (lf 15906463885) (lf 15906463885)) (node (lf 7315742795) (lf 828755800662409258) (lf 7315742795) (lf 7315742795))) (node (node (lf 1646729) (lf 3473785) (lf 1646729) (lf 1646729)) (node (lf 33538930286643) (lf 9372026958916594040896) (lf 33538930286643) (lf 33538930286643)) (node (lf 1745107) (lf 936823494652854280) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 8707709969688055742500) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520417976457) (lf 17047249022) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622837) (lf 950357387439915022) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 882782497342357516) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 1044936275599491120) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606868) (lf 13825064988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 14966620196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 129751902421006) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 8560145037491505184828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 138552693194836) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 1071984269629177960) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 936846589766008882) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661720085) (lf 9298276037806919712880) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124957392) (lf 101166210285606) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7748434236364146507923) (lf 1080987068958376032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259547) (lf 116008409235476) (lf 12819259547) (lf 12819259547)) (node (lf 8389402717) (lf 101164465455116) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 1062957271447273520) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 927847081589604380) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1004406082405629994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 91269397528596) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 130854501072956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485355) (lf 9150666019036560490540) (lf 7449485355) (lf 7449485355)) (node (lf 62127843434569) (lf 720652915320127496) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484325) (lf 1062963872007028816) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1062972116733624328) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728663) (lf 8559955859918876213260) (lf 1728663) (lf 1728663)) (node (lf 68727329169461) (lf 8560090984400371990570) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 1116971880478375952) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 122606956314666) (lf 68723839311917) (lf 68723839311917)) (node (lf 2089183) (lf 81373390077966) (lf 2089183) (lf 2089183)) (node (lf 2056435) (lf 8707691962986127622194) (lf 2056435) (lf 2056435))) (node (node (lf 843815) (lf 1144037459110920220) (lf 843815) (lf 843815)) (node (lf 8486430125394151096454) (lf 134154579509296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 129756331606096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477585) (lf 7600959383852160712768) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 87970057420808) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 93469494558756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228325415) (lf 1004406080392364044) (lf 4228325415) (lf 4228325415)) (node (lf 16711885013) (lf 8707601870102859120652) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461493) (lf 8707908131370195288106) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563942537) (lf 9297969740255699828752) (lf 14563942537) (lf 14563942537)) (node (lf 139100905971885) (lf 1826976) (lf 139100905971885) (lf 139100905971885)) (node (lf 876647) (lf 8560090969007209201678) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 103366441533496) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936279761125512) (lf 109963242962996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560226109437932765320) (lf 14161477688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 129752305074196) (lf 16175145191) (lf 16175145191)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 136352864600136) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611409) (lf 1062972120760156228) (lf 15906611409) (lf 15906611409)) (node (lf 15906726091) (lf 1044928582776586282) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 9371900862525073948744) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 7231925392399170682888) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992432) (lf 107763145932836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 720655664502898824) (lf 1116999922052169780) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711688377) (lf 950362884998135822) (lf 16711688377) (lf 16711688377)) (node (lf 1827019) (lf 1071933684510490636) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 12348489776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329809) (lf 16643981340) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421857) (lf 950360687585460262) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852597349) (lf 765699907515662356) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 104466221613116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 1071986468652433516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 855785095008075832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652990688889487364) (lf 9664225296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337364) (lf 1004384089891045384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 974937) (lf 6272532573176966791180) (lf 974937) (lf 974937)) (node (lf 111830139851395719213236274) (lf 129753513033766) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190509573) (lf 1144037461594194016) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845791403) (lf 950363984912433172) (lf 16845791403) (lf 16845791403)) (node (lf 8389369885) (lf 8781496932788888633356) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 1071971067906097200) (lf 8523849851) (lf 8523849851))) (node (node (lf 10773348927598900822020) (lf 1135012667535654940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495621) (lf 14966669354) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 8707628896098669903892) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 114361960628286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 4228259855) (lf 9298059832039456702516) (lf 4228259855) (lf 4228259855)) (node (lf 62127843434513) (lf 76974940848136) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 15570567272) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113809185431691) (lf 13087637548) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996881045) (lf 14161084424) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023623) (lf 738678309214519308) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 101166478721066) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 105562780467216) (lf 10134659209) (lf 10134659209)) (node (lf 68723570810909) (lf 122607895838776) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348696) (lf 936836692953399310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 104465550524466) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532105) (lf 1135043453861691420) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 950363986925699122) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 129757942218856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446957) (lf 9298059838636526469184) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 765686706665242632) (lf 15101206729) (lf 15101206729)) (node (lf 1080995317913796814) (lf 936838887815643172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512781245633052694) (lf 1071979316256817164) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1843417) (lf 765688905688498188) (lf 1843417) (lf 1843417)) (node (lf 9298276040563618513076) (lf 130853293113386) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972865490509791368) (lf 9298023783451228373008) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8523358271) (lf 122606552743972) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 101164599672846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 104465953177656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10994736873683535806474) (lf 131953475846196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 950373883201585212) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 90170691289124) (lf 136905372803301) (lf 136905372803301)) (lf 3506485)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 59927477755949) (lf 123159127523406) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906414733) (lf 1062972121565462608) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 103364830920752) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 9371900865823608832078) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 7010591485112017682440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 129753378816036) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936836693155217544) (lf 1116999922857476160) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819341467) (lf 1071972719321268238) (lf 12819341467) (lf 12819341467)) (node (lf 2056403) (lf 7231925394598193938444) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 1044938474622779440) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 303139) (lf 954857684640038940) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1044951123167608870) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 10738630676) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 107764756545596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 139654083887216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405532717199) (lf 15839518828) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639725) (lf 936852087324147772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 107215269134364) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740181) (lf 1004396184519131144) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038938879508502) (lf 7674485122781442850828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 846770192460939306) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 1135043453861691427) (lf 12147925139) (lf 12147925139)) (node (lf 1126004373065121946) (lf 1062972117538930708) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810645) (lf 8707745985290935238668) (lf 1810645) (lf 1810645)) (node (lf 8523833451) (lf 1071984262045827120) (lf 8523833451) (lf 8523833451))) (node (node (lf 15369347237) (lf 1080977167783411740) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 116011630624816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 846758097833033748) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 114362363281476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 4228210703) (lf 9298113875234985246772) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192721) (lf 6936615357632695353352) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 16375873652) (lf 7584211023) (lf 7584211023))) (node (node (lf 927820697673220230) (lf 13087703092) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6936804533563976614036) (lf 122606285062156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 936836692819181580) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 8560145027595900534826) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416376969) (lf 123154966773776) (lf 12416376969) (lf 12416376969)) (node (lf 12953559221) (lf 116011631378500) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 91268994875406) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 114852565098911132447113276) (lf 8560226096787239862322) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637733513) (lf 113261241024556) (lf 15637733513) (lf 15637733513)) (node (lf 99135754527527676485877768) (lf 14966734898) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 103364025614356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13490004103) (lf 3424627) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 9371873836529263165504) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 7674611221371986198536) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 11006246948) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 16107724912) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8120639541) (lf 950340894765252622) (lf 8120639541) (lf 8120639541)) (node (lf 761931) (lf 7231889365801174908940) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 1044932977064558640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320413320) (lf 9371954874934276915216) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 17047224511) (lf 950363985986175012) (lf 17047224511) (lf 17047224511)) (node (lf 1876163) (lf 103363622961166) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 8781587028970692018232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1053936882281627786) (lf 109964048269376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 1071960072789844028) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 936838893184614436) (lf 136905372803273) (lf 136905372803273)) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p30857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee2738fe70d9641ea89bc303226b0d241c6485b8a8a14bc39b885a906b14cc41a5133827214d4365908ea2632274444512f8f8e213445148358e6e1c0c24584e30d8a20d288cc54f223144b624586c5093d44a62a59128a25710f4070512989ee158a893d077071d449627890eca247022c7fe4835893e20d441c889d109a222445488a30e321df43408756a24317ac444511f810201dc011508b8a8a139c297908a8ff7229c3fd47ff8e1e1c442c9435d8ffe0d7288ed0c90721204e40a8812a23722b4415c879105544663a08788a22f0dd41c6511589ce14c42ab509f8a96427a42dc77f2182155a092c5970aee216c40387f304aa0bcc17c8125050512be0a484aea22713a4888c5df0e3d154e27284590aa5443e2498528a21b027401150f78a86215e1b190f68ffb1ff42bb886f10ad442e31b87450edd4426272845b0aa9109e24584df0aa6127422583ad084d441e2a084aea20b229c45290b6a207197434e505f891e417a880c53b08fe158287fc5270ee543f638687090b2543ee44e889b0eb943e629e90f78e8e1dca858c377216242da83bd077114943d61bb8e48a1e719b422150f18e961d242c950ef89261d2436050ed891e14fc25750eb891e12ba255c3b5095543a623483f90849439e2d48656a1cb0fdc21550e381560642870c48f0955212e426884aa1bf0f0c272844d0a8e14bc2ab8eb51e76210c12988a7104a10e286ec53d0ee5436e137838ea11317dc84450d98cb21a7286bc47d0abd435636c86e90b25434e1388390a1a31c2c2a786d50dc21d04868508f8916423a868c787219f19943348592a19b13f40bc50998a92426285ac54b2169432e7f3838d2193212c4268810a18f0d2c83950c589f217fc3985097a12e20d2861c54b09ea427a860c843217f229c45250bd8e8e42ee2a186490ee942e639b90b78a921c1c1bb877ea16b13bc29c8562a1671dfc858c8a5114e20241c650af8cba1e0284cc52f20e6426444d84b7113a21142ab50ad8e0e0ddc84c50ab8e0e4262848c54b212142a61e283f2a14f20b43ad50a5913a226a851c89f106e127a850c8451fcd427e29d8562906f223441b509d8a6a426e24584df093e3fec7f350998a921cdc839877f1136425e44e88a8a12b1d3438590938a9e0df43c4509189ea4202847c49f106e22343e1818ea11b170c3c3508b8eb6155c416c82d11354226385854f0bda164c3a586650f0d421e30d8592a10b1b0c3ad50838daa1b842c947c1913a1f02840c53d0ac541fe26d872ca0fb01a407f507b8e3a41e6425884d112141de4538808a0eb153c3858788a0e71cdc3ad4403880614a280bc54b202d41c6277872c836b00e40da506f8a7e0ed425645d38136406a2e8c5d30ba21372836c61f0ce9416682c86bd0042164a835c09b019941a62db84a90dfd40b681687cca087172482148018b9e19d23e7c35b10021f3a810c5cf0c3e40840e950678b6e1bda832c05d09b9157626284c70ab9200e4378802a0c7170c33a506186fe19bc070505f8a7212ba82ec4f90c0a1cba82dc0a103fd0ece1d283b2a0b306b416086bd0515207e420881ea0af103c2108528a0ab1da41b85053883a14a2317c6810c5d21963408864a0a30f24011504f874a12641d8504d83124122825c19f0b4a0ac40d9462f8c1618ba824c09301d602ca441c4ed09b91e7602584a902991cce3ce88828e571cac263873290bf221442f50478c26195a822c187030a008a821c05f03a51ea644b87a8a083150c3b9503f8b1219d281ec05f03fe160c0e9503b8b6a195a400c885100140e634485e2a06f22144345035874a168c24c83b2a067069c02482d7039140c620d840b0a511fae44a87ea90cb182c2df862f0ef315dc432889510a11dc63b885130ef140be03084dc903b019426e4795824620743ca87b9027940b644b87e2a05700540a6486d8f3a21b280cc095203207da30bc6150c2e14a2814c6130ce9409e0d385b90d7a0724006828aa04b1af437b50238c3207fa3f7c7950fdd1eee1d3804d0b760efa3ccc7990f751f5e44a87d6a043004c0ff442d885a144421347af90821eba80fc885103540764348855910a1f3a3c9c79310aa15da80dc61f03fd406631887d7112a219280bc53909d61582071c5ad0c0d0386070801301c5405635e82c90df5322e7ed8fdf0d023f8263dc0a70a51318635e85ab0de9316e6458c5b18f609346304c5b84ae092c62d4c8b9916317412f8c768147028c29450138b9e184c33e50118722403e445888d101915762a5855d0f0e148c221500d8a9613cc2418560a01727bc4fc85df13ed40262a584f50ac5401e2a5846507f211127c0c61f0ced188631081fe9e1f3c3c34986911f013c3e787868d1e21401630d8672a0070d04800c7510e9e164a1fac3c70792074a1f7c3f5098a0fba30dc61d0c3614a27ffc4fb02f53ff627d817c9ff721142f5c89d106917a62f585690bd120b644e884488031004224479f8f3e20b27fcc30d029205ea7fbc54d078a0fe423184449feb1d343c54ff38a9611dc29d855e8cf71d1c3bb46798cf6160c33c433b89fa05f20bfc6230a5105d60bf84c902e90ce619d852706713fc62d586069fdf18f432785929fdb18fc32885929fd7023c1f84fe9861a05ea7f3c54509be14b42ab409d813202742944fe582560a2a7f1c19f0369) (ReplayFast.packedGroup 6 0xeb436190e0a4231804395520f8b8619da88dc43322361df2906c60122f5482e291842aa41302ac21552078e8e1dba8fcc7370e0647e2902c74d0f11480e3a28528a4031d1c29451698d8645a28ffc7370ef947f62eb83dea3f712f438e51f98cb61df28fbc423008e0efa8fac53d0abd47ce02180cca27f4564365913ea3e33fbc8f7c3fb084547b6283877ca3d7182c2ca85e50c6247a6420885ca3cf1cdc8f2c7030ef9478e1bd877ea3c3161437a51df8142406a44ec89d0a514776381877ea3b7198c3c151878d86461a8ecc3fd0849475e381885a886b0f0c21a51d58bc61e6e3cd885ca3a716c432b51d187f614a28e7c4f50abd473629686c51fce3fec24d51cb811a13e4302846ea39317ac4228556a38f12742f588450aa9471621986950f3f1e7c43d51c38e06470639b877ea37f45743ad51bd8bae1cba8ddc3f908851bfe32f84388df31bfc2be86f8a37313d42b3502d9fc640b413e51b78a5a1b148dac5551ff6122a8d9c5cf03a546c630d8676a3431d043c551158de220f2884c65d0f0543ce279855ea137426c38c506f8a7213ac2af44ed89da41ba872c04d0b76072284dc4bb07b542268d38786a0b31cbc1d685d707b540f626b8730a04319741bd8782a033101c2944ff98a76157a453c60507dd22761fe8022912f1f4c3d780bc912b0f141f5488d8a72158a445c03d008212b202dc05b09b922161dd90e08a8f1c1c3be45458a8e4392213c545084d21fe27891a090f3167c80c486f89fa42223cac2950f29219e296909a90c706b482c485988da43ca429c545221106d62d381b490a3151488a484d835640f2317c5950c5d20560d590208ab713c47fc449f8a8a156a141c1a5050507de0d181f6875f0e941d743b1874a0ec20d9c19f036506e60cf81b8886b151c21a448b8916127a24dc48b0935128624584a08ab315142ac477f8a921dfa3c0c5490f011df62a4877c8873151c21c44338a8e10ca21bc547086d06de0cf81b68363067c0d847f9902a1fe23e3c84d0f8d1e4644287908f4722143d1479b912e1e6a40cc89710311f3644b87cc9083225c43347b590f21ed235bc88d0d6d12fe44684be907f223444547f5913a1fd2286c8a70a191f7e45387de900f201c4314821900e2082418c84110611e9642087a48f7321bc3dc4577912a15da35bc87f0d6d15de4288576907b21642bb479b90a615da286c83f0a1912fe41e84be800f1e6c00347918f22001a2a9c5450aa515562a2855485830b04096c6bd025a0a2a255c4ed0a7e12aa3c1c5490f0542362a7908ca203152c88050818a9e420281ac0372069410e0d49042a0b706ac82d45d38356174a80ac5b92029409e164902687eb06a41fa51af8b9e3e02310c1ab0c413fd62a78ff48803153420041c9834e07221dfc3a7077d1b0624986c0825f125409741d38352074a2b2c54b0ac9158e2a585628ac3152c2b0455f8a96157a259c48f096512b624784ac8963123c25844458a9a11122b3c54b0acd0f3e1d483ce83ff06ac0ff44478a9a111a221c54d088511262a684488f1f153c3c747878a9e1e1a3c5c54f0f150a2e0d6828a9fcb06b47f247898a9e1e223c6c54f0f1940de2799036a35b1d0483a50ef8e1e43ba8d5c15102ed11be1e2846f07e546a61fc8428a11b1c4484651a78dda1b6c86751a58c6e1ffa8d1c54d078a13728d0c17902fa050488f519f87ee02ac214519d89322f3a8cdc3ad2333189c21650a38d9e428a81bc54b0a7611dc2b0481b8c6240dc40d508f8d9e423a851c48b0a6e0d5c85151979072228a851c75b0272428a844c70b06221cb439886d92111435e29d90d6a11f14dc1ab908e8aaf15142ab51958e0a1c728c9c3f90a76119421151318e061cdc29b83570d8e44c43ad519186f6216a8c7c7290ede175c34cc6270d314636807838aa317116434e51898dca1cb28c3c13121d5461683b838a8e8b1d143a18592904722344115183a2ea0e223e4c8150f91460638f8887114b229c2a488a50efd45fe2a590808fdb22143f650af8a9242ba8bec6e522f70c4439550e58d2a10cc31390e4895f13c42575179818e008a24ec48b093945de27b853d21af152c86b51758f82202a7f9c4f71fe521d634f888b111a21d2806c1992019441e2779106a2e71cc42e384dca11f04e484751718e161cb23cbc139031d1bc600388410f2d12be37884aea03706ac80d516f8b52164a8b6c3fd0a5145ae098818ea2d3122c098849ea1e70f14879516789b205da8a8cdc902c63c5a3d9c7c10f65223e38f865b22a2223a41cc84d10711ede40a87b6904b229c41251658e8e0d9c3728772a2c700ec06651618a921c0c8b050238356408a8b0c65d0d3a1e0c85f8870a2bf1fec404515d8a1614040c75107891e441a8adc4b9096e0be28acc48b09c604e43658535093d12ae24784aaa0df123c8375157909e45564098392a2a70dd41c451378a8a44548649136a2a31a7443bc87910ed41fe264907ea29f150c324876ea29b1c342f68728a297150c3b7511d8a8a44728a4c5430a51441e3719106a28f20241c844af891e150425751458a861dd288ed11d22291f8643c87e0a287123c25751318e3a226e898889aa2834294405513fa2421c72859c549216544f6361877282971cdc89e41438296050c011513d86ae1b1c845513b87f214a289cc6db0b25)) (q (ReplayFast.packedGroup 6 0x4a2626f9288a6c71c1c26f885aa6c3173c33e535f84a62e429aec03103614d6e2a684bd8142017c07242f389fa1cc2178c2f3097a0bc29acc02b1fc54d5e2d09149203b4074318514980623f8a053c5cf074e06ac80d8745014a029c8a445698ad215bc318535580de4d4e41087a6a6a313dc880c19922014d3e26d91b30f0d4d3635e828aa697367c70282a91c754d2627785410dc64382901c54324054d1e1f385ad00820efa9a2c5a90b621ca29a1c4e5089a155299ec129013e008a984c4e526294866272849e90cb1654432509b89d2177c84d44b588a6196c25a877d096e12ec2aa9219086512d645688af1056212c21984b50aa93dee2728459114939666868e75044e3c8272acf7d1e1a1a3c7bd4e299cb238a43478e54918323242ef88c090c70d8c43187412289218e2a1933d2612162c00f865503fe218a999c8771091218e99e930922321d041b187730b1615fc388933310c60e7a9a0c3d10c0d4cfe007801d01994cf60d58363035a0ce2984c74106c64ce4984533ba6763c9c73f82231a354cee99d8e93043234ea99dc217043a33ca99cc5430c9e1dd2984c36322321d043c587ff0c26187c9848774a66f0c1c1cf51b589be46d299ac7b7109d4cce1b18338a66311942af532f833645fa3fcc6cb0ff14cb666c820b19ad4cae04e91f2a6533c1478b829505260a447a68dc9259e39fa3fcd159027220ec3fc82b89cdb39b474e82091cf933c66788e9d044239f2993c29f1be54b6673f8cf304423a7a95dc2911c093d4695d871e9d0b01ec0114dcf9b9e3a1478082031d053a16104820f1ce1399600d814c9b9f3b4475d821b1cc9372e04e924f019936966e58dcf1d0a0ab46d24dcf85560aa46e74dcb9ea2372c15a8e80a267138c899523580860532281c5cf2469065696c8fe28317062c2818194a64b012c011532389ce155a990c5410c861bb43b752b18c064ac23cdc79b0bc94c7e0d481a703d94c7602484b2a6371c144fc53198092013425650898af619da3c7c1d30e22173c3c742f78eea42243b941a18342069417b531786b2064298ac52f0aa94c4e0d681ab06714c4629c84eb095a1054837530f8a0e10ca986c6bd261716c437b53098a26145419f5307890a180c1f95305826213b2981c5d103a5493e0218047095942263a0924f21114c062d481eca57f011495f50938e9a424a97fc52308454bf626484d907e14bee1e680d908894be62db83f0a5ef162437d52d7811a4b5a97ac70710b54bce3678866a39314b48e452f1a4e20eba44dc71d11361d82971c54325c5001e0578006a5df179403792ed8f4a218289fc4e3227d4bae3258774a5d3196c3c152e7830a0a2a972c74725c719543ba52e189e6120c1f952158a76485296fc5df1cad4b763258770a3c71cdc8f147f789161fdc15b52db9a9a3d3410c8ea2a5b321543d552d78c0612141f74a5b8d8e1b1452d52d18c96091a734ce6925ae4b4475f822319ed4b5e1018219042e33f2968c20b041a3432734ce691cea339c1088e629cd34b44672821d1cd14b56101821b042e3b6a969c20b041e3c82968c207040a33b2967c049259b16e40e452cb8a02155a964c783258f43042aa52c58b8e171426e52c38a5a122a94dc5ab25354b0610582171d9522964528554a57f16d411d81c8a32f465c83952bd8e3a4aee83c8554a5731afc7f252b788e2159295ac23520454ace0fd85928fef20e43fb4c59996a316407a8d52a5630f1423683f2a55f117c2ac52ad8dde1dc2452c8a510853fee7fd9158a557150c3248422a5531b1438e52a789f217fc1f552a58b92074a951c48102314a86852875a800f02b4003529f808a0332881c27322054a762f590f709152136050884ca53716a43b850f78d8643da003c00710420eba94cc737214540ee30c903aa52f13d486b52958e8e0d8c85d5293850e164a948c09b03fd4a3e2338446a51b0c1c0f8528b86e60e7a944c52d0aa94a1e3368442a3231c1c8c852858bae1a72941c5c321e11d263c4878d22e21cc43a587492503170c2d585928c47188c05381fea4ff16d493ec045039149ee381871ca4f317d42fe8592a4ef16c493ac6130b2520f641e881f075d49ce3028730a4e320843ea525d9e6212646e451218ce219bc2c944bf879e13721efd1210e31053e41f8823097e1c7c1ef814f05f64972937c53d22c949b62d58ff124d7161437b526989ee435a933c3fd0855499644892639096155a930c6bb0ded497e04b80cca4bb01a40be525b878a110a92ccfef24af1d143b7525580f6054c0bb519585fe46528dfc7c1214a46fa84dc83f1046426a929c84b0ab1494603d81532439493e32191a4a49b1c24360524b898e136c0bb52498c921204358524789fa0c64920817989b605e2922c525085145f6300917ca48716dc1df524189fa180491fc3190e6148f604481f2a477036401152398c020c6439551c9a392122a91bc3bf0b6610a291ac05f03a5481e2a18649240d48ce3a383670eed48c618c922f811205d23bcc627085518ce3bc8632a45b1d04915c70b0f0d48a6044817ca44f10e4077869ca44b131426c817aa44702240ce52218e0e470290fc5fb0b25436606780ef21b2112290ec4fd063205ea37fc3c30dfd318616f8c6105d1486e26d817ca43320ac42452178382008a90ac47d0ac92236275888ca427) (ReplayFast.packedGroup 6 0x30d2062c0bf018a008a736c4f1028246aa142c285025d05de26084cf02ed37667368dd90436080c7794dd99e8e083c7644d199a3212646624dbf9b7e08841038ee69b7f3cbc10a8ec0825f05440974179898e05e2033c15300cd231678d8f25093236fa461cdd91f1a12647ca488f898a459a03ac8c3118a008a039c703111d0006039800100e91c6e38d84b70e414d5e186922ea69f24144838022a66f13cc23585609e1f089c9ab4e559e1e3952888c4e52221308618a8c20a5a70c1c5be528786d64cda810c707204146d629691b4a39b080c96946b789be4732246c48d0d6d2c862a7928692330db448c45b78b6e2c82998c53b2661018e031934e90b313d48b841b58a9e21620cfc19f036920d62a48834a38f137c29691c6969f13ac5a7532f89ee4cba967c2dd259d473e29e91cea6d70a1c877536789c6423a9afc65b261e1e029adc55308b24ad642488770d3d4aae0cd888c8f171c4438790f1219e1e2a441c48f11054a9e22683c308654a4e17482df0d7a1bd2847d08f0a16428a943c491075213f438584dc92331b943b84913a50e244c3628918a50f1b2c363892aa4471c1c7bd521f915242943ab51b789d614e487050138756162c1d4858708e6404a826c3a7075614ec23f8422975f11ec5d7504b874e16342bf84f1095a43840a486f69f8f023c6174fc59f8a3ccc3428fc6a02719d42214dd59b4a37541488daa9a5719d42244cfb8a4e1dd261bc485175d30be1d383a909f60fc2610c60103e1307e2408bb2982f0ccc2944c138522303e5fe8ed504363af25fec203041e3c425e6c7470ee92ef62338bb29777112c5d9c3a707564aaa5d7c3a70752022c27d83ec975711d45d54bad9a1634ac1048cfa97570eac1d49286974b192c1b78770973b0e9c1d492a6970f13bc2564b7d837607ca5bbcd99053e36525b9c6e509fa0c448b84b6386ca2d6e0dd82e08ebf1f04852915d0ebd11b62368894969f14e42564b2189520efa58ac5f3243d1d2627a870b0e911d8613c8b148eb31d642808760962b18b434d4b1189ee4202571c4e7236d2af642190bf23b52ad611a8ab513b62af45718b1117762ddc1058225175a2cc45e44b11846a2ad44ed8abd15c62c445be8205043e2dcc5988b86962308d455a89db157a2b8c10b820316422cc45d74abd861a2d3c55e8b1516212d3e11a8ab513b62d4c5ad8b9d040a087c5a78b3116c52e765a98b5b043a2b7a5c9cbd3176e08146054b9180d204025b3c009001603925aec1ad03560d02598c09b25692c9e1c890770f052c865fe8bbb04362df2577cb8f176e080c5e94aeb8d6a0a0a571cb2115d62bbc10b8ae296432c845bb821d16f92c8610c822317752ad61c08b9318260e0455a4b09961206e258dcbd315fa081c5db4abd858e2af258ac54b24452c4626a84c302f52c362d281b902461ad4584c7cb0fd60a0a583c02f20992bde16383409583182c3184ab586f6153c1ba8a0c84c71f4c3d2806c846b098c1b282350156080414681bb048e0c1c11f8ab515ee2c9c560825b18892b060498b8f26ba1f4c3d787d1100600c45dd8b07158203a405b4b0787020d6c0c48b5302c22cc257bd35b0142307c0f44af381d22b9e029806c95b70c2c8c44acf90aa4d72131cacf03760d9411a80ab0a9a091c11f8263061a2b9c55a8019003e03941968ada84c72d4c1968b5d04c6094412b8b67169a140c5804ae78c3206b455f830d011207a40f985a90b924a4a56dc26315b52ad69b6936103d5098e55a825904c52ad655a8bbc95b72c84607825717992b4e8d781ec94e313945384acf86ca2af255fc54b03392af628d85190a9e0dfc19e4ab584b6095458d935b173908d61b2823495672b9c1288af2846b2f4c5c8823503762acc0348ab526c24d9c0f64ab987b2179255acb9118892ace120823f0a9a2ad404b80e501c2017c0828b4d04922d3a11acb9117a606ec2a68235048208fc55a80971566039455f805f04922af255ac54d0a9e2ad48098ab9161209245834ab9849a4d7a55acbb3049a2c82559c54d16190fa607380e0846b2e445e983e9046a2bdc559854d0a9e404c573825315b6028460b43e997222f4c9b581bb04020a342a6854b048e026c56787cd0fc62ad45698c37183e2c8412b8c0f15722c4433f868f0d2230bc61083e902221222588c253174a153413e80d503be1aa45104ab98a9e0e041bf4ab5813615349b08b11157a094c55a80e1020a2ae2588d361183e2eac129825116360cb4588854f05da0dfc1848b14983f153460bc05701c92b3e0d98acf0b422ff25d8c54d0a9e19e25c8cbd326d6305c5d88b90959f067c0da81b10366412c01a859b0b422b3a5d8c235051a2ec4100854d04aa096c12c9371164e03840738107183e09f29b8c54f07024dc41bf8b1aa6e31534070810526b62d3260fc68b0d0a307a5c8cbd31722305a9b7c689187716fc2f24b918a9a093c12a825b17222c2402f809701c92ec60cf82010fca21540da81b1036600ac01a859b0b4a16845678235049e107c5d84acf959e30aa60bcbd3037608fc12a825b15ce4d6c56d4b938a9e0dfa586c10301c1098e1318b9326b609945864acf959e2cfc61d8c1709524d1a9b6c54d0a9e1a8433c536b83762e3a9b4c6410b254d862a6854f0c3e4d829b3c54d0a9e187c2e1867ca6cb1cc439685ed21a9))) (q (q (ReplayFast.packedGroup 6 0x52a639b875c997f32fc07a8d6a91031254249828a8da3220436854a78f0612ec9af54a5879611129c7c3f9271d528e58a81f2a94318b43ae549f89de43b2929d253115d527600c801f0752036c22245f78bee1caaa4dc08f25f9221e2738886a8eb0c34a3a5499861a023c30192fca92f510c01152fd89f64bf40bd549598c207caa49c04d077d52461088ecaa91f09a41c7548d82c207c2a43c0ab172125c6a43897108be29d2a45c5df0d295226215842d07f21222a43c45b08b225d2a42c52f20e5520e24986faa6db06b49b6548180fa3ffaa3fc3f9088d51f632a8776905b20b43ae547b8a5a126aa3cc65f1e6d51de3168faca8eb023c7ff528f87f24a3a89dc54d22750ef61de84aca8e70c4c1cf54719f4a1d547e7546f8832103c221546d881214a2a35c81910b951a6316946784f21a7aa32c6c50e31518e1fc846324b5443e2c99001221d06d61fc81b4a8c3044c358545f8bbe4d6a1efc3df09154436267815322193fee7fd8fe6a34f1d0499091a721de433a90dc4c724355176055818aa8b71954064836f2259516622591baa7630dbc9d854578e824c843c551f18a8611ec04684ab076a1b6c1f785f523e249e23c5c78b0f1151561fc92faa8a713c492a84ad077a008aa28d0b328820e32a27c12b289b01240a652cba59638ea0d9c5a10365512e84693dd1fe21dbaa24c0c5022d16de02585b6a88f089c713449f88b2127a965ce2b070e3912443c88725962242932c5bb077d0d763f5835ca317177c8c55263a4c620428c0c70323021c7c2809264a3031c0c8c054078a86032432a9406850b04fc1425445861a503aa21c0d71fed013e27d8147009d45ae8b590eaa59742fc42592caa0f71c0c83d544190161f048ae543f8c921204356543da6661a72a1dc30122bd50e609b9114a86f0d9c85e53f788f64fda445c34d111550d61a3888aa8671d048a754318cf23972a17c18919c550b602f8022a85719341235429a5f64112a07c1bb281d4b8689184d925c1509e3c3936b219d50962d985b121c1508e3639194a843135c263860327a1507e2c18656a83b507444851c38112047a84bd1c3212e3e0aa0ec84b27f1506e3138bad042a088475e455d86aa1572832c06120c9506602b8022a553138c95454178902047aa0ac38f282745d40c8541186fe38da965d2cb23b90a160c28284a46f48dc212540f811205f4a06c1f303d2054c952540b8d86175c38d48818aee2202a04c077018a046a1ddc3bb0965466e8cd8758a80f0fe42348428a80b166c0dc5213a4262112243c4f7090d500e409838ea80309ec1c753ff861a38ea2b6c2830ada06e29fec0e11ab51e7e32f879ea7f702c40c8488b84ee0e4a2aec62d0eb10ee602f80da809f0ee4445924f2632013a238c55d0cda11c428885130886135c3c353f989ce4fba7c1c5331f0546368c6871aa7ef032408f516da08a45b29fac4650ac1120e2419016a7e7025c08f53f18df2148c2899261077616c421153ef8a5e155a95ec4e725791e7e34e879f087145568aa8892a7db204c41d51fb897247ea95bc3db04f64ada833c4ad20ce43aa9f5c87711410f6e2ef84e9107e0f6c25d9112890f121c2b353e9861a4ec2441c15311054ac668d8c9501d235b2551c08f2561296e5518a5b14c94be627d808f061a06ec912929305d2318497c51aba3560e2a44dc70511353d5e7ab8de1053a3a52551c28d14b61b2c55153e78dde1b742c953e589e611ac2af5011a0221c729e5c27b07254dce362921ea56f20341c9505f89d6417a534d3cb26e629a2828c3a920a1484e85287588e431ea43d043db907e208c390921307b507be2eb81ee8abb19b423892b70aba157a9f1d0cf0f0d4f861018e92a7bf1c14180871ca7bb16a430353db84e23ca29ecc27104d2292a9ebc2e90b624a4a9eac6c50eb54f4e37686430eed4bae3a092eaa7a302341f953cf8b02163c37b53cd823e10f408b526b8af249aa9e5d3730d962a9a9e4c1d30796173c22453c78b9e07c26f4cdc71bda1a3c6f453c5a58a181a9e1c1e9208607ca695c5870752162c1d58d2aa783025c9de53bf811e07c29dec05701b54eee5c78b47053a2f7a9dcc31307454ede3518786a76b01249ca53b382624ec60dd82e8a75f025c06d51618bbe45829d6cfab1e8e085c74e53aba17e40827bfc6851efd220e1e48882a753085c74f53a7834e06ac11f53a583e607a42e48ff0a6ef0df49bb8562a7470cb4120516184e64582896c1bb048d0afe09582bf05153e0e271912c9efb3c447c1868b1ef94e862bd85890ded487e39b921ea73f15ec2c486f4a73b07ac9b881f2a43f487c8e1539b898614a29ccc6bd26e94e5e1e483f2a72b16d40e4523b81ae48ea9c9c1f9067d4e4676e8ecb042e39ba9c7c3cd08914e361cc8e44a7171d043ba53898a9a0f1444153879f160e6c72f538586fa3fd29c1c1c5048d4e0631d8592a6ff3e9477682131f9d4df61028e1ca6f715e40e9537986fa0e7a9bbc4c724094dd62dc86f6a6e71b143638a5ca6e301640e952f78af64bda9b6c1a705bd473631386c30eed46ae43b880ea2cf0d2c363875aa2830e2c8a08758a2bf09c4381865d06f22c9a7cac4f308d642a243ac8750e3d0bd61c8915f05e93e3628590b2950f39e48e68ec494a32a1c36386c514a12a1e52a86cb150d3b065e38c290d12) (ReplayFast.packedGroup 6 0xb6496655a383ae05d2ad0d5a10442085470555a19c32081c713559f99b633841048cd8ab3b0224760559b860238ea807d00f27bd56661379010ab2f169c1d89271a4e2067aacac05f01bd4c76026931cab271c2c8b88741245a1b5439887750c262c52760c4fd1d8156460448116ab1f0f0c2288438ab1b456c245553f8cc654fc9444ec1863205f25e7cec1179e562e342868f18592f3e5dc8755179d55ae135956aa3db4d0c3318843104a42fc8f692a6ab130c041ba826f2239472636291c8ab0f0dccac2c70b2409560e375949eab0314ec2328424aacb1814ab24143828643aa92bc4f70a7a157c37193492aba53a4395870d0b5a104c92b557f8f7e1f0485f88450efe12dc2ab557d83324242abdc4fd062205eaabcc70129d155de2a186552a6955d606a84baaae706642b35571810a05eaab7c6eb228555b699a8558a5f30d9497c531781624c5a956c1bb255955ae0588100aad302240bd556782a24332ab2c4f907e5558e21e8678a9b71664a6d4cb199623f641eb8fc2aac31c0c3c14ee389ae1314188873098ff3b8c1eb8c7ea56b09ec957845f2569557e29f83b508455576446816320bd3ff60478ffc827f054409f9540a83f39a411f89da80e7115c03950f986ce43e2858c3012161454e17e915298df0a447b34917954a245a3cfc0d50f3d2606137898094d32a944fc491794d227ea489c913122d2a965528a410d9e28b2552c6c70d9628ba542ccdb01d231ba534c6c513e5016e0a9805a9287250c6fb4a53842a398a528c579283d250e705820d19b5249e5288a91150a1b3c5294917924e245c367894294cf29a45578a670d9e2a92886c1512219111e1fc91bb088e132c0c3913aaab7150c04e53939f621c5c7d4486386fa218a956d2d303d601643c7408780fa021c01190452725190e32192ac8f2f14d43cb55598a861954919527389fa0c64939415d82e2057426e55578e0653f2a4ac085028a0704a4a53f58a764fd2a50c53706b25282aaac1f90045554e9d58556aaa3150c8b249198dfa1cba374c7091fc9171648c86e50dd21712aa7c14d02f542be39b90aea26b0bf489a554d811e0fca9d5d3ab1085552e1a29116a3af139c8eb5263a4c60e3a88bc301222d55268e88592aa8f0c0486954518e0e0ddca2855458e165372aa1c84f1026434aaa0c311219954fe25d88428b8b1dcc395872d0b8a1d12a9ec15300fa3ff2a9dcfad1d26083c76e55398a7a54de32595358e8e0da43ba5533909621427f4c4cf09823fa2a98c6450b251ba6374952f8b521caaa96c0c30196008a41ec3a5107954ae385878c961315ac2b88b08aa53107c25955278b5a0efa701c3d5075d159e27b856688c31a0c21884608fdb0a741508e028adb1f6442a87ed0ad9549604a95238c2207daa90c64d0859547e0768cdaaa3b1a14560551b8d062b02a8cc6b90d7e0b9a0dbc59b036d44a60cc9128aa2f13ec828802300fa0fb2a8ac1312585544e0cd9128a3b3022c27d853f076a13b423d804f07da050482880c123b15446a8882a9053a3d4aa88cdd705223742a87c123027554366cf829d1c650a5ea8682971b5a0a647434297855e0a5c6e8550d9d26377c14e8f54aa17329c1eb8f9eaa130b2c7f246f78b561c8c37b550787fe1122a82c6890d1e3f72a81c1a703520c4c0f45501920e237c48182ff2a014fde0cb808b27ed3d462738f50aa03139c2978555108e20fc38f871b0d8e4c6aa7fc7c1108a156299ad33501f94216842905ea6a716641eb800126a60ebaa7ec4e70bbe154c83c8718a9f748bc044903303d153e624a848f029953de7a187171e994c869908f430d0e3cea990c68b0d123f2a89cc541264244e43b754f580a6009c074806ea9e71154a3d54f1a2b204e441d8e598f92062a676ce5919d9450e278914283fb07f42c954ef91022f7225dc825217e12eaa76c4f10a7e419a2fbc70d0e12164c84185f6a9d7186430a833e888f110c22383cd01b553a627e872ca9cf1bf45c386f69d1f024c05b4da79b4e0a847454e599d1e396410b82191a6939667478d1504463962747c225044e086c6864ced9d1e33b467382291cb133b610f8cec9d1f39e4677821d1d1d53963a090dc912b118c44a54e38a821d043b754e19be63e2c1548ea2a713123ca7051a3a3464e24a70c4930df9537e3028f95811e3e52869c37521a512ee21c8437097647b2593c66306f209bc59354dd8e9a1e1aa6dc3d7075d5366117939480c30174030816b09b9494e9299020a9af0c541d14a7381ce25c4539845d151153562a086e310ad534e1bb9127217153463859240a2af09ec8ab92aea99f186482d511ba08a44ea282d11b0a0a053aa19c2fd071143468689432a8f714bc2ac4017802e007406d48858dce13bc44252c389be4b0aa10c4df28f54d862429420829f13a40a7522788ae489a86cc0f121b1109e29684269b97123c6e5475f8a6e1d7a053d361014d4ca6146932890f3068c43c54cd8d5e104c35454cb87f61892a64c6e30955531e16494c58d7a1bf281ec4c52079530e2e7906c877302841dc521988b64862a60c64d08f210a2a5fc4530ab14a86950880aa97b16e437e54bb8e6e0d2ca5cc2fd216133b61108ceca96f1c3439854b590861562a59c5af296301240e454af8be21cc2a56d2cf276a1ddaa55c5b10df90eee96683bb0391)) (q (ReplayFast.packedGroup 6 0x12145d78c2f11d61154487892311fe196c29685592aea210a617d0950339248e49188e909ca115406a86632b1e2094421928927de4d3a60fc4e525e92ebe00c8485003e037447584550aa203546ab8baf09b630bc9208488975f23ac06a8019090a007c06e85870b162c8433e8d590cc6243a5cec37723b5151e32d8546924711e45ce44858aa214b449188eb121e1c1c86f88e3183e1cdc5d788ff090a23a4272844d114a0dccaf24baf8cb647fc457884b0aa62ebc4744c1f921e22f447583a70022162c0108587120e4d3c9a48543183e459433988ff11be053432d9343827237c286fc7070aa214b41bb8baf11d20f0c272844d2686216c4218907104a42fc60f935f11fd412e29f8b869247161c2c5874d245619dc2408c1f074e412c24280190cb2074c84a88eb21be248449189e904d23cea86fd0df11d157960cb83170741578e1d383ab08fe14ec21255e189f60e9c1d4808f07d9577e362819b1cbd24963628924abbb032432b55db9d3e35241068ef4abb3083c5db55219dba3c9c1048faca097120406495209bab14fc8254da7874e00441d5801f0a76435c7f9847d09d648dc211864d019936966ea8da5052a0a7c6d34c2f811e18146174e2d855238b29a7c3a70022008400f801911de4d249a74bbb91d21134452452d8a5a231c29b85352bb514b629785310a5a5762491c8eb089a112c5dd8b9d124512162428b9cabb70e9c4999349124957661d380110042007c00c8075269223325d9c47d1765575e3758e8aabab13c425651c989ce04c48e455d389ce4722ad8c53920950dae1b5912c9d1713c4ad84dd59b4a3754149829d1d154cd699a855499f7145467d4a7f8cbe29faae8c3290a51573e2a090e0a703191c9c040378b2e0f5c01b55cd89ea1ca2a63c5b9298d572e1d181092779572634880f904f9519627085df28c9313e0758c4eab8f430499155c5874e4d22ae1d3ef096e4702952c1e9254a07caadfc2710f01567e2408649294f18043584875901a434a039c9e92b7e570ca5384f700e6435c4f2407389ee01cc99889de80e7254c4ed827b08ba19fc1e8853d2b8a279cacf84e90e0a0c0438f887500e6224c31389eb10261d049e583450ee957164a989db04f614f4ae282fd22ca2762ae2c3191e2d529e99789e8a28f09ec1bb94a7228d570e7f989dcab7f06644f4917f89ee45faa25c74128954c3e1e1844f0cb64c3c8f2444788ca111a368c5a30da156f62928422ab6b0dd489a55b1829212c2ac1c1492b05544e27a93308c671a6c39e873f0c65529e85f88250cb6115ca5350b18e6e42c244dc4e30d8a226a76fc7070f051e0689387809b0314eca894d659aca093412b8ede9acb36041258d64ab4311ccab95319a6324b32acfc9e513ce177c4ee552b8352069c0f5417f82fe0d0a932c53324c9542635e95088bdb1c342f68730a0831c3438486b124ee1aba3a1c7432081536e0cb83a2928f065c4a353258116448ca9e817502a24c92914c19724514d563328624a50713bc398526589c2122a827c1970741386e23d84289c1f1c2ca9592830f1138367548d6904ba3afa703c47d20dd0bde2a0874105ed365e2d486a10cad0c8618f832120ad17862cc83d30d0e0ebca3585e098db014c016859f07aa380c07893548e6713c4870413d82f20bca014c029041238aa038d5bd29b500a60388e0f0052384c2cf95bf1bea07840f18c6d1c16385c3de95c680e356c4adf8df50052384c2cf813d07a201c431382012b42382cacf80452b4a386c93e85af1c2e1a3c38b85e910ba2064369808f18d900de01b904e80e31ccc16b80371b2d00a6adf8df5040216ec02681c900e2383c0148c6d03ae382c703821f24ca3842014c0711c1e56fc6fa804d040200a470d95a52b6101c6adf8df5009a08042dd81c9059a56c2014d5bf1bea013410085bb027a0f443138e0d1c0e0764ad08e0b1c2e567c10f868f0e2e38442f4903310c2365c3d2802900e13836adf8df5009a08042dd81c905da383416195b19c22087c705531d8a7e450a932c2c305da38323dec85d10321b4a399c2d705b2365c70d8733209d1e5629f931c8e670b6470d849905860b3470687951c1d04f610095bf1bea189cad0959f008a382c10f8e112b4a386c2ce95c318da04f481985af0b76385c70983d70d1e1b4c40f88612b8e56d42f446d3805a536a09ec2012b7e37d431395a12b3e0114705821f1c22569470d859d2b8631b46cb80292b8a384c932841d092e0eec14682c3059a383470781230d6a04f43de82ed0e66381c36981d92b61571601482012b7e37d431395a12b3e0114705821f1c22569470d859d0932571440f882110c21e9cae38e0f0f2a01c470683d70586385c2d7927cab8f07540f18e071c2e17041eb868f0bc9571610095bf1bea189cad0959f008a382c10f8e112b4a40d470d55c3ab7e37d43138201007e5684705959f03ae381c1298d510206497aae0c01301992bae0918aea80e301c4000805301ce497c6a855bf841e3872adec8210f4e01c2addc709051556e6adc8df504463842adcc211041a37f2adbc5890df956d638b8e0eab67397c72b87171c7556c638b8e16ab5f56bc66c820319ad56be10c82071be956b61038e10ab5733741028cd8ab53338c71582071c39569ea3585e8894740cc16c95a50dfa539c2519318ab4b) (ReplayFast.packedGroup 6 0xbec2b5856f0f964d743f5802f0246182457582830aea15c417681f70fb21e4402891b32c2118263f787db2a4607dc304824917522d9624984910352173c2c981c305ca16c45c247eb8fd615aa3f9c5cf0b251fae1768b2d0a06093457f456f8fae1fac0fb824d0ae20924141812315fe140c596456b849e081c04a828d16823004091856b17124d743e587d70fd607dc2b882828ad7081c04a84930922069c16c8c4115d61fcc3f788070fb6548c0fb8b65186a18242b5856f0492092c2da82390b262e8c60685c9072e30b44ed871704e2178ab08cb99174e0b645b8560f899e05eab06c4cf098205eab05c249172d58261278b40ac0f148428f8af6ac0b1f5ca91560385da2e82b00c81f10d621842b485e4abff51ac2f255fd8e2e2692aa7c48f092a133c260954eabf7132c26083f1082a0fcaa26c48f092a5132afcc3d10f7549d62e18493092216a493a55f78c2619daafac05301de01baaf9c5690bc557c602194f8abd71da4af554198076124424a809728314e6e260939aa837081469a4ebf8402087c1048cfd2066330a68acd151d7e33dc1098d0c9d7f08a410a8ebe9a2b345476282111e412eb6a0d8bad040e3b52788d41b1e2133be67782190442081c7354cef99ca33bc1018d0099cb082410d8ce4abdf08641108b8498df0aac63755ed838e0b823c0c65d0f0157ae2d89388abd315e42bd8674abcf006400f80daabc70c6417950a989f6023c854478589ae1e1422155df8632565439855dd97760672ad7c4f726615656385837e982f0cd460b51e9804e03dc037497984de09c44bc51e787a655a268ccd191a1d250ead78942a18343048f34bb384f22eca1d8c3d7076125ae23c847b12d5041e04b8107087a5652317c5950b7e18bc8f485e4a6a700b49a9518189ce4602ab4c0392ad12bce0138af2a77b02849de53558e964d52acbc0392b2d56460cb9590a1a32ef48684e038b3e380a8a4c21922914b962a192e490f3085443c43b38b4e0eca81dc22f2075573638595cc95d70a845754d978c26365a9e0c10327811bde35c86f6a93b0eaca4e4d2b9a561212809d0130909221629f888497572eac2424bbd977a1212a29c53f28a5509e3a69426800f0e9400343df89c60f7a1ddc53f07754b961b192e490f3184443c542b819250aaa4ed49d0909127e272849ea60f023498353d38a824f4a1d9c03907654cce0f5816d03d94a2634e933325114a0e2bc85850e1a17cc94186fcab6f204442592aea7f70d349fd55758076497aab4c5a725e2067a7f1c5a11fc5540610d822119ad52d614e82a11d450ef629f83bca4bb49747a6535fa13e1222993c57b2b6d334e9938dac998f33246698295198d38a62d093589c4b38a471286850d12394a712ce270d0238929a1cf3b1a8608847e74e2d853a38b21e7c3d1079d4b1e72e8e510d06396a914ca29146e1b1451a52019416280c3628a08a15f0de485751ff84ea476e1a6838ea2cb022490e44878332121a87cc4df214521fe0a6802302a621fa86fc1bb061a07a2826c30d2ad13f1e184835f29b5249649289329f8706ec6304f518b1615fc8264d77aaee276a5ddc4f723e92ece05880fc8df73f8437d8fc2905320a4455930e957b126466a48eb86f21e0a37dc4991be1121647586fb11ee2ecc5dd8abd121e12143828d77120e218c47188bd06020dd42989137223a4af446f82690d862e9446b4d7791d61bec47b8bb317762af4487848509ce14bc2aa8847107e508c46f8d771d16238a6bbd42311be1c141d3830127be4aa43618d769d170df461bc30906be0e7a5ddc455089a22e461b88e8957b12143828bb30df623dc27388eb157a4a54483852f0e6e0dec4528bbb08aa30dc45c4abd91ee1c144718377117a2af44284bb391d61bec47b88ff08a612142738bb31d16243c32d8f51120e14bc96391f89ea31c0c27388bd0a6215547a88843108e212485f883f10ee1e0c38c86950d3a0e14361862711c60d8c3b84e8b91fe2ecc2738705117a14c42aa8847107e3d44745830110c6238a5d9c5df176623a2745c90709ce1c541d395010e321b0c3628d779d1623ba617c31324512ece2eb8fc68df7121461788e30602437c4838bb30df6243c61788e3090a457c47f46fba1be241c29e8c2f11c6121447583a7003e006458891291172037437d8b4f02c6356606a8d768df7241c87c91651ab2060445e87150b1a15fc47786fb09c614d41b393df1112224c3e0881323b60d34abb8072a3b735fc0c880eb072543e66ac8181117a1d1c29e83a7236e1dcc87c88ef068a44cc46f5165874e1b0c8db90f911de1b2c46f50df890a1c543a995b1090a30bc4718301185e238c4778485117a0d4436284e30ea6163438a857f0dea007c2c3801927be224c40980e503a6364c1ba8eb904a60e2a617cc2f265e241a617cc2f11de121438a87532b6130be9978907090a125c2c687150afe1d4c37a95de890b12146c08903090a23ac2c58587252e30bc339890f117a4a5c47f865b074e0044010935121be241c9a7934924de237c0a69342a1bf238c45c827b0e6e0d441bb8780a09b4134aee95e2a1730d448564d598a960eac248853d240130be481858b0b0e1c2c5d7c67729b9121624288f692470ddc1a890b91162204c86d452d8052389a25dc4bb29691216481852d090a22e2296c9030aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x1334166872f01662ed4115803701561474247850f0c4e088417383ad0f7610a41e8847908ee0f94ac5896b1492293c52580f515a22b2c35b862e85cf189c055851d0a1e10aa162c1d92c0500165fd8ac718022fd411080f5004e167ca8e886910d61e8c3d780b7000a01b215dc1e51fd10a0e12d8b02834706ac24984910345071e3aa8c30838b1474247850f0f760f8c21441b98356124c24886190b6a164a0d1c61922dd00de5a280b3176a00dc0d191df06ca301a0d1c037031207142de80b3176a477c100828d171a06c43e781b10fa61ebc13780bc806f00dc0c4856b043a0d140e285bd01662ed430f81ab01560a342498491034641243d587ad10aa200c9ae8b710b9e20542c982470b620d6c1738383065a2dfa0d1c3450c3e06ac146849309222c0c58281b10b9e20543e88593048e200c2d8835b05ce0e0c1968b18806f15ac0e381c50b7a068c0598bb501560d94100861f03560a34249849117c22dec5cc82470b9e49d42c9828317f206e42d98c030fa62fd440f803703b62b1a0e3c1c50b7a068c0598bb5058a15bc146835d05760b4440a8ba7172a071c5b8435d902a2e5a162c1c50b7a068c5f7828d0f220aec168825316062c3c59181c784322c320e2c1a301662ed40e382bd05aa0b340ea82c517aa300c59a8b990f2200bc0d5861f0e2e2fe4248848f092a02848ef81c500462bac02880570fe215c440f87a501ea00dc03795f917e90b160598bb5058a0d742b5c25316490d760dd91de85cb06240178aeb0fe21e64a8742c5843a071c0ea80b3176a0b5415e828d174e2cb45ca8189058a477c1178ba115d61d541ae42c5831208740178ba7172a2c1457590490f5e1fc20e3c0b3176a068c0e38be10456477c40a8b1304a62e5a0e3c1a3058a2f9459980b3176a0d1410e81890706071c8ef89db16260e740758946838f06ac30f84930922071c2c985cf04a22e5a162c0b3176a068c0dd831d0c3e06ac249849123be2c4c196825305c62e5c2dc87f2834702cc5da82fb058a06bc1728201043a08848ef856b063a0cb45fd8b170346094c5cc456b81662ed4172820123be15cc2b54717892612442e185af0b2515be40a8b988ad720545d442e5858a02cc5da82e504560c8c40a80b3176a0c741af89db070a2e6c1768bd685cb0b140598bb50c3e06ac249849105ca173c2b542e5858a02cc5da861f0356124c24882e50ad7070c2c942e5858a02cc5da81ab051a124424a85c305ca2e645968b9f0ade0e1c0c4802f100a200c3d787e720922c1405091df045e07145d080230d1e015c13e80f515750b9616280b3176a0b948ef825104a60bb458c832d161d0b960598bb503560a342488495038a07e401182e500ae15aa2f3c7a300d915ae26082fb2c1d0b9638b87910ad620143d7825105ca0cb42f3479184a62c5a38bc25315fd179e1768253161d15ce128825316310b965f98b37160e2c62162c2fb01662ed40d580ab058a080417282e9048e0a0c2e782fb05be02cc5da828d065a15cc9ae8b7105de2dfa2b9c7d1100615bc1288bf30ad62cda2b7cb99165a15ae1c3818906b50b961b282c585f602cc5da861f03560b1419182e5102a0b0c17d81ea858b02cc5da861f03560ba440a81eb0587124c24892808167133c260856f01660bec2b9857502f5048e1b289da8167048c0598bef057a2e32059c0b305862fbc0d781f501560c4c138941e837350140dc85a518610b0e09182bb17dd02ce09180b304960b0a059c5e7035e02cc2b781f5015608fc38b8207134615bc124824d058a06242b547178d4630f22f3c031040e025414685a1037258143e542c59732140c58b42c385761faa059c123051a02cc16182c5171a081c9ae87cb0fae30f410395248b7b00c40178b2a858b048c05982bb058a0b0c0d6856f040e0254055828d0a3a124c248848f0a1e184c93a8b45005e1f6460e8b8117ce308c3c894050e2e1f4c3ea87af103e201c3ed80f5159240d460a85b30082164c91b85bd07a2179a3edc02f016d1f660d69275040e025407c87db17061f649ae47eb86362f923edc79104961f6c8a4831b16fd1f6e07c8207012a1f663e987af016d1e462cd8597171502ce0598b448de3165431840b38a1e02ac28e80b3085118260f581f30aeb01648d940b3984a048c2b780b30312301a059c095005e03e410380b30f5621540d6927501560a3426684c10aea1824a028b8d057a0b245f787312bfa311a304c1ad24ea30ca2bac1ad0c2607d42498491047e071c2c985cf0ae709245d4412382462f722b7c24f188515b62df87172071048e0fa85210a3e09fc0918345068115ae596824f049a2d042818afe8507124c24892768347189c3098b6482470a0c0d181230ad6582c1668249173115ae1248b7082470a0c1038095051a06bc018856d024615ac59941a38506081c04a828d034615bc5998b79005e048c2b6456f8346081c04a828d0ad600bc091856d049a2c0c281824f171115b6584856d03ed15ae1038095051a2cd459582d100622d0c2d281b90f9615bcb0441a38506068c59982cd1669068e1418207012a07d40d180ab005e048c2ba87f10fde1f6c12781f70ae61bc4028856b03aa2faa2bacaeb03aa06ec0e08be12b4a2fb22b8cac5059a2b1a2b5c1a90a42147424884950a0602a490b428384fe081c04a81a3051a) (ReplayFast.packedGroup 6 0xc5c2a1874706c6215c61a93390daa18f447688ef1fde43f42f982f29cd70c5ca6d4e67818245e2264c4db09920c3c300872e9ccb4c5c731c50b2941394e20a82469c730d94717c1bb2855386613b91da9c1b117c9294dff8162062a6d4c0b104d6346a6d1c2a9128d36861be92868a0b20a432d83c30a09345629d913a876749c41d94cf186963832674cdbd1e2a0a8477d47138d721c4a637ccf119d2086c6374cf185220a546784abb95763d4c74382ab1ed933a66748e7104423a0a5a1cb431b9d0d6e0cb8313245d0a3e68a828f06b534567aa82a51ba1341672f82b51b3d2aee55d8e8d053e3e2a5a1cb3705262d0a680d395259a1dc267ec0550b824bba67bd1b30d5d33bea7b8f1699cf1d1c1a04cc5985a3c9ca488d1a985b30b476e821d1a0d330e9c88cc327c23c9a661d2c1040a39fa221c3a90756110c2424a87aa762a1c6618205043e39aa661ce790426398a543d53b25aa08945434c438d5220540f546c18e8e0a1c36e95190d81310635685c30d6130d61b18bcc985b081c1028d3a984b34546128c2d040e506a616cc251db608746804c25843e08841048cfc98473874715824d1ab52d0e5998b4317432e846d14c1d9d96086c77a4ba39cde2f3c73f4b3797462cda2fbc4fd0bda420c2fb94e8982b0054004814c98233bec740821b1e9d2cde59b8e72981f13c45f64c01805230346008e26981b00a470c4c01840638025fecbfd2a02380410c8ce097fb37dca238cda94a733bc5294bf3807e0794966872a97db150487293192b9d2fae1108eba97cf36c41108cc297cb3b2468282211de52f765ee8207042a37125eeccc5041233425d6cbad1e212f5e98c90e0979f080c1048e9e9757080c10c8d06841b083473f4ba98c261a848314a53abb62ea41138a529753339c1078cf69747303c5d14ba784963a525d1ce6704123a225d0cb33041236a22ded5110b7a36b25cfc08f0c0a07ca006c01b001a0332106cecb041a346a5cdcf49044e346a5cbc0b11a352e560058e64971733cc73f82071cdd2d0e0fa820316852e2608780cc970708847444b81a9c22e0415582ad1b592e066eb82b51d192dfe1558e9496f316bc8194b718b7249f25b2d3291dae080c10482071d1a3e1c95f8d2e96872cdc1548db11683083c6e24b3797fa3af2599cdb71b62086c6d04b2d816253c2595c0fb01de32fa592d2d9043608646a44b239ca6392c1e98e4e964315e48f0496f93d209e44b74b1f88be1a7a58ec585207d2c663a38b178a8651f2589c8a30f8e062a587cdff1c720a447174081832e02040ba4b0d82a65202584c74d21192c1e29f84ef21c12c161bd91d6960714fc933478b8e9a1e2a575c197011253ec0f485af03e12b46423883f108a17ac272942107ae1c62566c36f27652b2e1c7880910222b2685f884b2b850bd6137837505e92b1ea098388958b460c9fd4ac19a4e3a1c1068ed295770a4414a8ea2949f07fc31181870a51292e0948367029929265248a4b1e060a4473e4a4b85560a547384a499e2a39cc14f8efa92d70c34ab8461b899a186c87e4315862a2c5439549478a6e46fa085c4fd0622462206fc057087a042c06f486b8d022b02402c59f00660eba401c68123d5037e05080de8fe70de450d47f18f4647a23f7c6d50d811fae2a184288fcf14fc89d47db8a7a4cda3ecc53f23511f5e22f8e508f9713e41f647ad8b6a08e481947998a6253fc0c5479187ae565a39acf270e2f35fc317c2531d6516f674682931d0d15be277856e8b2f0ea42428bab2bce19b4224456f8ade1b9c394457389ce1b1ca0e91948ae34e1c7d8456f8b5a16ac870456d874e2c840aa8b868ad714c442944918a620e0eadb90da86bb1c2c27a88590b561cc21adc2931bbd0b9e278906685cb00540e942cd87a2565a15ec05f26050a0e95093ca83fb140c75941c18a6e1cd428987c1214a063c8c3875a836316d498041a388ca0fe48fb91a8816704340ce403781ea02f2002c0b3006e0a3400285bd038207f428f84cd0f0e06c43e88803180e2d140c4835b07020e0c1bf8c10816700142de81c103fa00dc0598bb505062d140d182330c320a340d887d3103e0aec62383670cae16cc81a8c1885771da48e941a398862d1414681b10faa201c3e9881f034630cc35785bf0b3640e438a8493091e191420986490dea306481a8c46834717bc0d14283806e0a3400285bd038207f40d887d510da310c61e85a12a3907f60028b8c8383086400280b3176a57bc10080371712533c1414005859a0b9c2b581bb0382143c15d803701662ed40d5828d0a3e124424a81fd01422134011805703e20af416a877713d22f3c1ae80050ada2cf45ec82e5187100162b580ab0a3a123c2878005158e1eec07a896b085115b63aa8255174d0d766008c350eaa31020fec03703fa0d740ea856d1746094c58f456d84aa096c58241fd8382070c15d803701662ed40d584930922125426584cd099e130417d817b00f6075c01185d503f915ae10e83e384422fea1aecbeb04b62c4a173c2bb006e02cc5da84cb099a133c26081b90baa075c0ea817a859b0b9c16682d901662ed4191822b057600dc1ae8c29186a2f6461c8be90b2e15b443087a505da2e8442681d7163a2bcc566435d89820aec26682cd01662ed401b84cb099e06e42ea81d702f50b9e26082bb05b2)) (q (ReplayFast.packedGroup 6 0x117c13d8311109221dc3db87df09fa25e41a6835113d20dd40dd866f0ce21b0c433813103122e440ba46718e161e345b98907120a1d3418884fd26d61cbc5b185d7162a0cb495a8627299519be48389050e16196434e80ff0bae2894397866f0ce243524bcc4df0a6a447241ed13712c90a06405915284cf44840704261821625e41c0819d1c5507be7838f1905de3aa207fc0d508ae099c07f869d039601a40f7410b82160984140869789be14d434b91ad06e61de62ab884f102644d44fb469789be423a140cb730e16153c18884df09fa14d424b8557108a213c3e090a5102628f41a88375071e09a404489e521be06ec0f992a50c0a0024928815300ca549c09884dd22ba062c287851d0eba02ac3bc42619466042e14084df0a6a155c4248877109e204c27e870b0e9a4814a6e83730cb2042c3fa827107220e3c17d83450e62175c34b86272289042e26f85350aae213c409870b29ba19644248877108a17ac27e83110216098439886c30bae219ca10808902620eb4912827121c21a741a8844b08b20fb450c47f589be14d42ab884f1026418c870426189be14d42ab884f10261c2c27e83110e5e4dac2a7808904e243841a2834d06a227a45b1940f0376437c0d682e9254a410c0aa801900ca528c26e81fb16162ed412082610c262f2a140c281230e1fd41a683492aee291a3fad5850e9a13f44fa88f311ee0bf418c82b9a4561c2c2a7872d0e623dbc5f786d50dc242343b5831f210d0a06138870b240a0dcca6e810b05020ade1a88a36850319640858a37071e203c43b880b214a13f4188904f13c60d9479341cf8d9e0dd417e838b22822024405862b0c521fec3fa85eb056e0ae4245926509420a0401c915b039e20f28c3ca2d13ea28dc09c86cf128e202c870504f8c5a1d648278696a30704e417e86cf0726251c405517982724bca8b7d1cf089648b432c91ad06e614f43a084f50e1621648c782fb23551e5e3cb917528650b3e16d82cf10b145862c48676a26f0d44870512d86ca44b2897c4df223b155c87ac84f1026438613890d186ea0e3a862c4f5220142a632f92a6a11f28f484789f6a0c70d241a889fa945b0d241a88a6494231ffc0fd93548c8f191c2fc86b08bfb193435544b994560bd617a8a2c88d7197c1ffc0d52b1d0bd683382f5287628c217ad06720c64d444ae90c511de23b438283012a8e203441f9113142211ac85485d70bfa1c6c38f86c309720bd413f90ef24f244841ff925aa18b419c831935112ba09ec50e954720f314ec06a865f1012203c41287b510ee563c21b84771421418e83390631451419e2828a02a0c70c04aa188509cc714dc73193fa886f197c22b80d50d3610dc07e8627233d2a064378a808c4b0ffc312504f8d8646f2820c361073d40fe30081bb273940e604792a4a067054c0be4fe9a7e60472040c14501011716098835a86db0db42a185c49ea71cac38486fc8a0b3bec29d8f5326ee40dc90a935109ee4cbc4ae85611fd228ac5188a11145e117423285df0a921c0c39b850514393fa68618a2c9ea7066c77d4f1186fa51ca77dc86f14513b6e3438f1e9d9302c46714e39a9424fac3b047b383161ecc080474991da1d245184c358a6e52848979316954f177c3cfc3c304e61e7a54fc45d22c12a7629892ae953702c413a9414952f144c291842490df264461a886e952b09e4ab64a938c7254c252fc0cb2705222e1a48303072521be437888b14060dd45168301223a09c4515492ba0f24f7a494d0771c31222e437888b14060dd451683012b1244744ae82691c722782107c20f1e9123ae1b48b189117280c1ba89f3226e28b2437c88b10de23ac50189291256257452f958704de14c4248838f154e204442592190ab253cc549844b153618148544a5f86a228ba495c531145628bc1ba827106a20e3c408884b0aa62a742ac492994560dfc1ba93da91d75544445486f91d623b4477886e91d750dc50183110a621804475895d125224aa52ec479011e5592495c37521b6202440890bf109648642ac844b08aa2a549108a9692530a141a2834d06a224a449589e90c9a06ec0f9824100f60214aaa48eb8c020c440448a31145e07cc1ba835103762b2c13489e09117222c4758a03153e25747648a5f14ba0dd41a884909d930d244ae8375092228aa54fc53113e628ac517827106ea0d24a1988111096154ca3d8a9d9422114c8e58a1c952f2a5c8548a9e952b2a548548a9c9d7b202440887fb1096456c2ab48eba9a2222c5018a3113e652ec517488b8a62280c445895d11d627cc51582fd0692455a475cebd1116280c518855106fe067487a488b940655dc298959f11d61c2c4f98a2b13c20bf444588111096154c9398a1091d714c44f98a3113c23b2413482fd069223aa764c65d14553af647690d091d70e4c4048811217e212c2ab84b711d53aee2d785b90e5d3a7e1a6948e9d134cec738cb31198530de15282b324f530d661a8e711462218c517837d145a15cc61b89f29d07175c9694e818d3e1d5438c4e7386fa413a738ca2d09ce39c48c88a2e9ce328b494a8a2b2756214261ad095146239c461a8a2f14561cdc383853120420dec4548f7b214a2844a5089e124a6117c229895d143a065c04580c9279a518a738cc35062e28bc47688ef2322139450884790bfe4314820872a986b) (ReplayFast.packedGroup 6 0x3864aac89ea85d3073c07e893707020de4138837f05d2067471042e9926e0c44372893902624ec43728367062224dc49c813105d20e041bf865d06f2125c4f1834d1f2624a446195e92396524a49cc6e517220d34aac89e2926f24dc49c831109fa1fbe3f786e50a8648cc3278fef0c7a43f42f9872ea2d3150c92c507781064a92802d02120ee43822e6c5cd200945861bb8778a2a71d4cabb827b0a6a2a6a140d26f050245061a489fc850309ec937875313fa0a041b48f26850304e413d82811bfd44be4b3896d12a943a60a9807702f91fbe3a38709050e1fba494ca1f13c61c1c1bb892925d12d6e1b78b5a955b150c8744781a2ba42da0e7c781147a1e0407e8a45039e27ec831912e839f03f455681cf0f022594522831104f614d41c0837715360dfc0dd84970cba408445687b50fc221dc07f8a2529be286422e8fbb0d3657a431381a38a76068a88ec13922392d8e0dd8b63226f45a416f4ea988ca46ea3c0c78101fa2ab44b08923147d1e7e13794d28f031e0455680fd12ce1e7c1a88ea913f91e7e07e8aad12ce0e041bf835106ea4384405876f0f3e27aa897c139172144761a48b90a20b45743be4a9b86ee190c039838f1536202428591049bff190c6ff8072a10f04e484346d19fce21142f584df0da143d62eb82f28da3219c368849ca1a34eac7f34ea984f6460a0d4c1a9034e07a2731c80910161fec2f5958c972309c41bc8b9128820e3a558d19709152ab69a881ce92db04e449ac34912691e0639b83511721073e07e81cf06a2291451b8fe7108642fc8108ea8839f1e0409c81cf126b0bf4a2841cf827214d40e791791fce43d455841cf95522ab449a8271039d1e0629a878113fa27d44b689f68f0314d43c0496d89be398a3c0cea907020dfc86883771f2e0d944b68a3727b21cdc3c050d1a25e28e2754ca33147e3aa451e50cf8cba0de439b95be9d530ddc9b14e6384e20de49314bbb86ca27a25c8c65d06f256fa4b6c4df04e2498a07ecb9109ee435c4b680fd177628ea140c7c105012eee07e8b911d52258c5dd844b219e0d2409c84f72aee4cc44f38a230162398c0c5496d892e25b407e90cf069204e47548a69148228ec4b1894704f60a02754d351172303f47548b91219e04e4868886712d61b0c86dc36925b943468678349172203f47f390f51475433e4b680fd13f1429e1ba90daa11f3f9c42788132b69421e3678946a0c30dd41c1504f8d9e2aaa754c96d01fa27e451a91791481398e3e287b501aa2eca508c36f25c525b64b68a1101fa2c440cc8e632aee190a731c3671cc628eca9c87f51e4d398e1b389631c5f09ec7934a1181fa28446c5c35114812846508896d26a20d9407e896304de3c9a5e5c65326d128464b684f721ae25b407e8a3b0c864d444f38a4112c643843b7880a8c870d341a880728c3b2d741b7874105724bac32586430a2218748678a1129b92606413929292db26041a8896d01fa0e04520945b033a258c1378e2a972303f451a4acd861a06ec04490df254a07447f68247048202ac0fd818d27ce2b325aec6dd26d526064b6836501fa14d451a898109be155c427881306ea436c4b1498192da03f429a8a3509be155c427881321c238bc51d4979848e4b449eb496d81fa25ae4b5834d13cd25ae29a8a3509be279c134897890fb09c44c048278af217e49ce43859f2e0e147b747f584de09a44b64145828a25aa3cfc3651f2d1dbe3e090a51cc51b8623291a88cdf190c3b891a5284d187667d8b5c81fb534407e45e182da391225fc01502a212fa2cbc5bf0bc10ae61d585968217429c9f740fd82160ae438580fd0e9a1e1c32c958506e619bc27e89f7069209bca198809104a4cc47f98a2107fe285207ec70b09fa0c44398885906ba19bc47f88fb0db21b0c38585350e9a53748468659224243541378a210c26187406a853b1fe63fe450a844b01f919be9a8896085730ae408542cba68a19ba15cc2b904f61c2c165874d0f0e1964ac2837309fa1b8418c88590e62175c584876f0ea6473c29e86d508961a7443e881323fe0e3c03983492a6a236c46f8fec8edf1c2c3a687870e16125c42c87310dfa2c243cf46e18e161d343c384fd0af215ec34b466f8a7a1b843b742b98596125c18c82b8859f16148b042b9ab0a1d3433784fd059e55f445c8955116a0d2417e82b88f3f162434bd3310ced0b3e385874d0f0e13f442c87310dfa175c58485890cee5684167466f86320d72165c4fd16e60c441ae88590db21c2c39885d704c21d3484682cb0cdd03f6270958f104e20bc2f587b7093603f41d6920885971c2ca6e958506e60e041658905120e164c8909061144a035422b879f1b1611dc50c42cb84f619641a882ca8cdf1c2c13084fd06221cc42eb8b73059f1c2ca6e86592b0a0dcc4b2835104e20b2e1c7880f10ee1a742258ff884c31c2c27e83110e6221640cc9573225211cc28985150f0e42340448175059e0b2c7c083408217098433786970216098433787f4961743c491547f596e6137c29a87f512f20d4451e49798aae213c40990d08feb09bc4b047df863245c2337c26109be042c27e83810a6a155c4248877033a19bc3ef827b08be1fd48d6922d0cb21a742eb95de8fbf137c29a8557109e204c3fa91ad06e619c689a89548cdf137c29a85571086213c4098b73107a))) (q (q (ReplayFast.packedGroup 6 0xdd489a88111096214ca798a1b144e17fc1da846c8fbf27f41bb909925ea1b0c27284ab13dd0e0ea6887de809f03f4174893d1df6227402788e50a62418c3bc838322ae0ddc17e89fc8ef3259c4b294bb12a9013e44e853120c620f44a082fd22ae28f4298874d12820bf48ab88fb11fe1c2c2a7848f06ea44d43bc881109ca212c50a853f29e6220c027911b1441250683089f6907b1d34385854f113a14c44b08941109e204c41e49418a7e22d445c848f0ab2127c229895912b6220c027911a913b0e040ce89f505fa0c6471d42e9927a24ec17494d10fbe14c483184ef01120c6430081f1039622741bc894114220bf44fd4a118c024264361872f0e024d8442d84e512f30fd44f749419d7a0e3244ec601063202240f881cb0a6227f417e83751d7a44d23efc9f5146e52ec51c46e78cda5512174c93b127a1f7c174906311ca1b9c13882fd0726202440890bf1096127c44e90af07ea242c8ec48e593ee28fca5d8a3c913b401452246e7a00a27f21fad4bb14350ba617488fb0a620dd43bc84e523b22852174d0630a620ba4482827106ea498c27291d914310ef60a383bc85d3418c2988089063225ac36186d70dce0ba44a0958506e609c41c79263101620442728947109623a447281310ab24484912945885d30c64044889d0e16153c29884ef0c0a220c4bc837313020fd41f9844b05d215624c0c08903e125e63a6878f03e125b619c92e7067d250683195870a6225024b5c31909de45c24a0c271071e498c40884e5109652fc507493f8a7e532c5e59318913b418c29888db04e20dd493184e523b227ba3efc93d0fbe28b45198a37219e28e23efc93d127628cc5168a3721c2202c47b88f30e9a153c277848f01121f7c3618947026249441de921d0a7e41140a8889c90e71a548e288730a0e43ea49ed583127703f477d493786a2251a491d0d5241922c668d8bd128d921f61b28f6e8feb14dc85c414389de1bac0a1478186ee1e041c747ef8dc6481a3f0c48f110a14fc800954887ef1c3487e900123a10706247850907ee070429447819012202c85f87c10f011e7e28a818122d504be0a0812e839b073488a46d1888a1212174d0c92269073e26e806503d103fe30b865681fb1f843a980ff0da203f417481cf13f204e41bc87ef223a1e7a3f0c0ff0da203f40e7896d124629b23cfd539147512860398275153503fe0e782e90da21fd43cf826f10fa03f429a890312022904a9c8a3b0cba408445488ad116217ac3da87e110ee204c86982fb037603fc51187470a7a0d942a58497163219541fc846509421bbc3f581310346032c8869474925f04c40c5479f86a21b443cf80fc8feb1b4407380fd05d2073c29a87f51536073c36880e70fea0ba432194d301f921f61bc80fc8fdf01cc6ff917523fd128629e83f9162e195423286c308460eb425046d1839e258c9a882e981fa0ba40e7896d13f118de28a90fe85d303f417486370fde1b443a38a108fdf0d340e789e68da33f9c42190bf06a20d1414681cf0a6a125c140893f12821c1c1bb90b70f061cfc39e90210cc22abc368830d037604c44c04797a26e0b82360c6ef2bd918de0e782e906a22aac3a3834d14222932264c0ab25a10ba626482e901fa3f9c42287c1108642fc26f81cf0a6a125c1bb90b724c6432c285915d05f6064409880ab10fa1fd41b281bb12f1132617480fd1fce21143e08843217e137c0e7853506ee4bd485b890312022904285915d06ce04c44b581bb0d822b32174c1cf14690b9627d8aa281fb073c07e8a42839f073c94b82e901fa073c26483810632490490886c305ca06740bc8131213a27d41bb82fd28210b9618c924109b613f42f68601092e02240f981f102f60124172814c8993073c94b81cf05d245f4188838109920d4431b44c986f245f41888381099218de51b8fe7108a17ac49b44c9862214d426484df2132216c3619578899345f41c08377146e48841a890b91152534c36187c1214a132449794a90262189c0c580ab044244b44f142e9839e03f418c929714721e5c8be87471216243c4fe85f702720d2431b854305d2453c1fd844b0d8610a43f792c28f2f1e5c1889297147229148bc89fc927343f49b24937a482484426d86c32a2a24be27e904d033a55023cbca450f2e24bc4fe4797a2f21e5a497d29706a214d451c84df27de213c409860106ea498c853826912ce27ac0448b7c8f2f4a5c51c475f86ca2d8a174c4df0a6a15548da91c7108a1b0c1d687c105d1060e26b8a5c800f1b3c17e81390a6a0dd413794330f2e202c73181830f8217ac3af81cd03161284932859f000d24b613783770e0e449c5ce45e98bd24bb400042e98a8619248a787710a460d1417447ef907602ac72c42e9a8ba10aa140c34d06a227a20e7c0fd039e0ba4140926f147e25b44fb4281839e0ba407e926f0502454c3f74929868a4b8c32147efaafa44ba140d57d0502259a174c2e90a6a24b426f80fd039e24a48b08311039e13f417488fb11fe1fba496c0fd039e0ba44968a6112da24a2496c31109fa24b449787ee925324a4535908f155124a627e8311127624f43f742e981fa0ba449490d1126d230e1bc8271118524de88e89f4925309c429a8a3909be0dd48a092629187408417e918485d30ba47f38843217e073c07e90211fce213c40986e506ea) (ReplayFast.packedGroup 6 0x1b1c1a880fda7be224c4099116815b066429c804f015a04cc4b280fd22861b0c13d8705148a0c041bb91472022289427493e5143104ce056906f033214e409991430d8606842258477009e0c040e641a186a2013c8588966826714e4099804f06a241bc2258ff3060206844bc41cd86a214dc0d082830e6e286a0d0c04f0a7213ac95b41338a6e013c4aa896706061b1c89890c709d222644ac90bf27ca47e44ad40ad833202b407e8965029214e48a1804f026613b450c413386021c1413d86c309d20dd480840fd8332013c4b2827b13f61c14180888b101a20fc8898a1909da0ed4255847702c2502c1f740ad81fa02b40a4853922861b0c02784ed060209ec1a8804f0726202c406876f107e1c6c2ef89dd061a21f2056c74d009e1c54ad8853909d6152c24783bd015a13b41da84ab08ee05040b083ed279e0f248b69050815b03f413d804f0e2a02bc2b7813120be53b436186b3015902be180804e815b09ec1a88537009e1c541c9856f05062024405880d0a161cec3fd87c1214a20fc0c8875923f61c6c05680af0c5617642ef87050342402c47383750266073417c456f86a2013c38a83931016203449b883f0d8e4c6c88989ee81fb013c0cc84eb1fe64cc4180804f12b6256407e887487ff1c3c5d743dba2be013a07ec53909d6113c1ed404f87fe03f4017804f097713dc86b84b887ff0ffc25d804f0e8e1d4c073853909d6152cabb80731b9615b613a8b9687ff0ffc02784eb005e435c51d43ff805e362c01784bb04f6013c275853921c2202440788250f6a21dc9988a2301aa197c21b847707fd12ee027802f26a2258a248ce6702310ffe5118a170ada113c21c43dd890e12e21c7c5370f82429449790848713198c1ff426188f20e0caaf41b58cce07ec312417988aa198c25d404f836a098449d8179009e00bc1bb83890ade24d489a81311022212c276856b142d06d61ee82610702067449d84f1071e153c3a681b50a8254dc6e58ce3005e0e2405889e6836b09840bc838f009e14c4248802f071229041ba826f214e498c40884e51096285ca7981b514450e26017896287070ff427683b508f20504a8b4261809e24ec0bc802f13f20dd401789010a6244d4408884b0712155a0bcc02f070205e449d84af04c206741bb8a35005e29044b183511596391413a836513cd098649d802f0ce228d20bcc02f14860e0449d804f07060d94338819d071e0ae40a4830d037605e49b6882705be0a1c1304671870610d60a484f1061a10d21c1c149095e0a042768531005e19c413483750706498a338c02f13cd18a61268edc8adb288c1e18a1687bb00bc521438f805e28ec07e802f09720f74027856f0ada0d24298802f05fa455c1388375071d15be01789f8892300bc248456d805e2402248c34906a229b21eec02f009e28ec07e802f097212bc6c583dc886b41340dd83f5811250321eec531005e24041ba827109220e3e9318963071347641c1c4e5142d013e51a802f809e4a5c01742618e9a4f8a017c04f04c203f401741f7a08a1f82017c5392ade00bc4fb88fb11fe0bf40fb925711c907de29c956f13ee0d2447f88fb0e1656143a6838f0ade44a41b987870dae258432c9121144209bc06a8389101220947f9958f142900be01785392ade07dc9a7838321221b8c883925702c606b40d38abb11b50e0e29c956f148a418c80241f7805e14e4ab784f50ea60e0c36187f513fa0bf40fb91290ef107de29b83510a724f2c1418809101620342858507104a1f048528947104606443ac81310156189c5a784ed075a07dc50d43838a6e0d443a985390a96417c8db8131075a4d443bc827b0f0227f41da82fd07ea4f2c404880b101a20943e090a510461e7c0c5915d038202ac3ae862703ef02dc3708a26816f11741e18435086603a434083dc805f0e3c36b870b0a7255bc3a687870cb256141b9838320c644a42b790090ada00bc482896513f6448413d8a252866035440488251fe6563c50c402f871e1b0c29c956f0e9a56141b9838320c644a429b86710f8242944a387590eb618b4314850b032204c45a7906f0a72123c27a854b26621014294802f0a72123c2a58c17063e03846bf8edd012607dc3ee87af1c5e02da338c80b280219c21c7d55d10b10ba69e18118859702344534261809e098407e957d12ba28ac1658a310ea649bc4f9834929721404abb84a0859755f44ae827b11da23bc8e7844b09ea1c2c8d6922d0e822dcc165837313e60d24a19916f101e1b543da9121143a03545d9957713c1098602780fd145628bc1a88261200a28c2130ca2b06a209844f9958505fa0dcc1c684f504e24d4499882e912b909863bd8a2b06a223bc27a8261062225743a4827b06e60e3c99882e9a0f22872027c04f05d21fbc49d446da6921b8c1d384ef229a150488586490e8e44e2174c04f01fa0ba477d846d220e04c43ef883d126a27da41ec747220e04c43718541126a20f41a2834d0eee19544ec483da20e04c449a86e30f0209dc47589d88fbf0e0c37189fd147e0bf43ef88eb13d51f7ea1a88111096127ca648a1a88db0e0c883813113ea24d451c43838dc625aa174c4af10de12bc514404f85d203f449e804f070621bca68877920c614c4a68846d13f629141bb8935226a04c440884ed1096214c50c446d8a62534427e87df2976)) (q (ReplayFast.packedGroup 6 0xe041bf837911ee23cc47a88f104020da4325867b27a63e4478c86c30db609bc4b6895f03f6164c2f78f8f03a222ac41f927b09d2284c1e3930683a342dc43295608343013c1808007015a28dc29b8351215a3ddc363830d13e902be044830d0376437c0d481f3254a4f0c2e480191fda090412381fb0b260dbc2d6832d1ee238dc64f8d751eea31b40898f72800f02bc1a6834906a20d1400380ad009e23cc47b8a3912be28dc4fa89e3095e2d7451484e30a6a1c14180861d14660c3404481bb254a437c0f981d10bae0dd41388fed0e3e3c241208889065a1fda057c0af000e02b451c895f009e0c040d0830d06ce3dba0d0c0ad009e0c044fa81a104e209a451989e305e228a43fc81af0e360da426442f191ee23cc17b94570636469ca1f41a186ea013c18087050716203441f80ad009e27d489f8a2911ee23cc0d0854109e20bdca2b95371c56454418d8bed056f3c1414e8e7e834328cc88991f1142502be0578007034202b4027802f12be28dc29b82690e0a278c0dd830d011210d40f98a292452175c1ef813106ca31820d0c0af009e0c041868f16815f001c02780ad11e627d44af8a3726ce445c514880d107e508c27491d91425001e00380ad0702039c0ce830d2b36013a003c007069202b44fa4007800e02b41c080e7033a06841b3830d015e38d20d0c26f009e02b41808393101617ac00387470702039c0ce8a3913ea153c8ac8a2909e206844f188751d9106861b48e1e800f02b415b804f015a0e04073819d06024ffc0278301015a28dc47888f513ea14dc003826f06ea445c36386c91452202c8c685df015a28dc0d08a1284ff06ec5ad81eb04fe072e0e582f08cf70da4325867a90cb1cf443248838402080c1038dfd24fe337243ecf0b09323c5243ac53f1b9520260dd93328f37058ca46471b809e0d24a7846ef861a3dda364c80d107e202c85288090ff61b1c8b394230eb21c6c39d873909d2456c2ca85c10f35190e1bc8e9e87b71cdca5043c98cd2213c4099117009d0bd60649416850f0c041c642838d92445207ec28716b502b60278301015a0f6c1e440ada6a20f249348643142a02bc4b082f513ee0a1407e8367015a00bc25c853511f623fc3a3804f0a7a1d4c23b828309c62c5c32a86c324f622242f5849b075a108c21683fd0196545a321d26912c202bc056802f24d212e429a804f07920bd44fb80fd0ea61bbc141c0730c8602c414146ef87a20d9c3a38703162e195437781a3164e28821bbc44f0bbe0dda1e4c0fd0a7a44a407e83c910ea54e4137827112c121d63a9826900e50f261ba88750c8603f41e483671e4d0f2643a864301fa1d4c03983c90a6a013c3a3853d05ea152c1c089fd162257741808955158a02c40c088b090eb0dd41e480fd06d2013c27187470e0a0c0480886c3162d121ea04811c87bb138c3628ab081fb03f41ee83c9009e138c17a896513f6121c1808a3d2a8e1c140cc880d107e1c7c88985d71432022418692e081fb0d4407e47f78bd61d7a1eec3c907ba09bc17a89fb01ce013c27184f70e0a0c041ba8391101a20fc38f85d721ae28f48898a19061a3e540708d59144915b622b8aa68ac736246c38b21273e19da1eec3dd079112ee549842288fb1c14180847c81fb0f2407e804e88fb455438e40fd8d8a138c07e43dd809e138c362870506020dd4acc43c9805e02b425d42f5809e0c0c056802f07920bd4382913e87930f7429e84f7079244a48fa847d12c10f761e48349015a013c01783dd0a6a456489988370a16227c8b38965090e28f21eec3dd12b90f260278303069202b401783c905ea4f2c9f691588793013c1818349015a00bc25d84e30a6a04e4365915922661fdc41d88370302142c13f88130f92227c8b38dff07921d1c1b4833d06e644d21e4c4f721ae28f21bbc65b0d3a21c441290bf261d02b602780ad06020ddc01793510792158c8af89668ac719fc29c8ff32896256413885df1e850f26027830107910a0e141804e86ef3fcc1bb43c989d602b43a3853926a2152cabb8dcb095e2fb43a980731252158c2af848f04ea02c46868d0b02c655745a78769080a57445294377815a13ac86b93510ea615b41bb83c912c10dde2b68377015a13ac86b84af11d61b0c02789f7142a44d4274900e8adb02b425784eb21ae28fcabb8bed0a7200bca2590810ada058c0b081f28adb02b427590d726a21d4cabb931100e615b44b0433fa5660cfa435c2711e851b0611095c88c5718ac534436f86de1b02429c59510d520f61108ce4876316641d84811ab12013a040c3090101203e081957490070b249cc47f582124ef23f7c02d1c051f7e2cd9148877b13c41de466990a2013a017c715005d199633486650cda12142c947dd860e4ab2043d313010d1e0618694948ef306a4a51476f8142572a3a4c53311351ace1d393248ce3135488644a38b72128a315c715122d18962df8802815b02b4446456f98b22a140778c4e8a031af417344a189da0b6c25543c986ee013c18087030c86128428090b285f31f0498b42838e0609bc1bc8f8d158d061e0c383fd221d02b670380ac839b03ac63141339afe094c79340ad815a28f405681330a72450c3618149009e0d4407e84e909da2852099c04f015a04cc2748a1513ee1b1c0278351222e202c0d0d305126d04ce02780ad13ee) (q (ReplayFast.packedGroup 6 0x1a0461d46518492075c75946439dba18fe12481d91d65185e0cf8e92832b34ec0138f2701ea3a4c99d85a7032a02f22b0c24f1dba18641eb859926de217443087cd0f4a1f7ca7a8e931afe08bc82d4549820a39122a3c25b1f5d013e0278edc8a033ebc06f8d7e8993255c1398a06896f10f47c0449184aa3aca241d50b1f5111ce29e938a886b09cc1388948879319741e443f5849e3b721eec95701aa28021e4c9d50cbe270a027c249049a093c02743938afa162432b438b97422ccc1018b4086df4bfc21684230a3a4caa0fec5351f0620ec41b87c9113e064c28593d4833300a47214191843237f2092c4a70c2d03f61919328815f08645c14073871604940c88073015e0c5c27e819704020d6c0448c2f2436054c95280491d760722057c125032203f41c98073015e1d1c1b1819904020d6c2a194ac83330664282836f1469066618984f1079102be07e8393015e28da092c1fd0322049407e807304020e2ca6a85050272257c058836303310f1e2788504824b03f44af80fd13ea01cc1c980fd032207f40588201146a1c0c09282ff0a0a0d8c3a384f106262f8c43a8d28871703f44fa41fd81fa28dc1c5819101fa0e4c03989f5078e14140fe9299113212dc1ee43c78e0e0f1c44c83dda17e478a1e3c2010a7e0ddc18b81d10d86527c8388abb028256ea1c5c0fd146e03f44fa80fd072602be0578a3486ef13c4178d0e517ad0b9e23483f9285244ea0cccd3b078e377a0c8c1c101fb0e4c03980fd265e4aac0cd84f7040214ec8619351206e4fd42b0844b05ce0bc40c8819885e30b9c27b90d713ed0b9e0cd90372186141429a813905ce0ddc3158a4114321c0c178437782724a6441a84e1142d0b9e0cd84f7206e435c8618a3d027214d494c83dd09c22a620ccc96f14da295c1bb8a588323255439b94a1114221dc71c94690cb6288c2ef8a0e830304ac91a40fd872601cc00380fd030206448e7957d0896255c4f68a03016214d409c818b0f7e1f0c3e28825106e1ed443b9297140e09e4080847708ca27fc50084e10786196c24e83d7244d06460c0800713da282c5018737253207f425b84e1113227fc85f877d0cb24a5c503865b28c628020c0c007030223841c041818402001c1b88a0b0e6e42d4003819912ae001c5058539091e152c1009297110a281c3168c35030203fc7d640fd80e60e4c0c880fd22fe001c0cc89ed1412255c5968a02832303f400389ed1412282c9b38a0281fb223427b8201000e06645048957016203f4003895722ee3fcc9988a0713fe280413c837681fb001c50489ed0a720dc450585370e6e03f4363875b06e6228c3e3818b032204c40c0838b05ce417c35d833c87930fd46174261877a09821e3c00d24690e4e51c8d810723001c50641f7877a07da1c7cf6f071b4e347cb438b89e214048754381ab8a495a1b7c70302490d463828124869b1acc1f643498cba198c53d433fa0020cfa0a7c009037a41da05bd0bf0a8d01ce05b8073029e4b944f1414f816e001c6bb40738ea6001c2a580730a7a053c27a9091265e27b447188e124ae280c09c874706d254d43b98c071bbe194431f816302aa43f48b99082829f4cbc3a98073000e27b49978007141a28243819539140e19740a78a0302724564419883b217e1f24882414f800e4cbca9c8a0706d2283450484f70a7a0d342b0844b029e28043ed847313fe255c1bd8a9e829f2834503865d09ee10bc33c8bff029e27fc241834912ad053e38185490bbe20a41e1814e869b001c9978199141a281c4ab827306fe0dec78c4349885e035407086791af90bc62ef83de816f02dc4f180b704fd0a0600392ab13b509fe0038d8113b507f636781d18a6e41ca05bc1d1016e0d844fa8a37147214dc1bd92211152429483986c30d8e28d418b83a3032e3c9c4af8273247228ca0e8c0b70383001c502412585fe44fa05bc1d1024a152c0038a0b141a27b4504870709ee14dc1bd8737238222a445588ad0f824294843882310561d748398a030c4e1b0c29c838f0e661e7c91c80ab075a0704503935109561b844ab89ff016e2802092c12503a30d840cd8e44824b001c5058a0d015e27b207ec5370d8e42aa057c5370d8e0dec85540ad837e209a027cfaf03fa35fa017c3f908d24bec2484007815a0dd40038669109e204c0278e9f005e04941808367061a0e44137827112c2279407e80ae824b013c18080070cd2213c409838d07220d441388a3c815b013c13f80070cd2210c85f83792ac2477439e873f03a21c0c3bd802f051a213c4098847107e1fec27380ad0c86198414088d511a20c049ef9181024a0e42140c38106fe0d9c18680fd1c92067418080ae84ff0dd4017830d000e19a44278813108e20fc42187fb009e139c0e883670e0a0c049ef871f071a1b0c2eb834d2a5609fc4f588d70cdd0746017830d000e19a4423883f009e139c0e88351050206ec382830110221c7c4b282878bae48f20e8c0070cd2213c4098287009d068698685bc805f06841a68349000e19a44278813108e20fc02784e7005e0c04831931b13b21c7436190db2a8e27da0d0c3c9000d03f636e80fc800f001c3bd8381009e0c041bf83790dde001c05683790ef60e041bf81a1009e0c0438189f5069244fc51484f103a2278c1348f2883a315043a389f5118628cc3a983010ef6) (ReplayFast.packedGroup 6 0xc67938031012200d401b804f045e477c1c6404f8ca23b72018c0351d123a4c79380311f52013c7d28103006900c674980350122184c02785c30d4200c4100933b1986365c8ef840f084206ac3a386770ee63fdc2228ff10752420a018cf27006e077c75982590122013c7d28035006e3c9c5988d3b006203e405e87ab10aa02d46bf81df0c5d02d60d58c071816015c5d4874d033e3e7c1d38041208a40c2048c035006e3c9c7d780910f3e3a22048cf271f5e0fd40278faf016a024435780351f4a3c9c345822f134502d60278fa5006a3c9c74980b51f52040e0818d3b083e479c7cf40b59e4e3ebc0838490809f02d401b8f270276013a1c6cd7f03ae18ba09dc0b5071a00da05ac03508324cec69d84131f3e00cc01b8f270c2e1f4c3d79049017635fc04a875c806b00dc7938fad006a02d47d4868f08623e94358813b1a7603e40eb8eb304a635fc4a681091c8904ee7938035006e04ec1d78fae88633c9c01a8037075e013e7d781d7009e3aca1d7c037006a0e363cf8f268277075c75982491dba048611685d2816b00d4048c1e5006d00d67d68f271d26086c0488fa5016a3ea401a8d3b020703e401888970fbd00d679380b501221ac47d68fa50d2200dc01a8eb304a635fc081894d04de09440f5838d136500d674980b501223eb401b8059236600dc7938fa91f4a1a4410d85a11f5e546c31285bf10d20f441e9885510be3e7c0ed8fe30bc63dbc01a93930b6e377a05acf27020e3acc12c8f27006e029e05381e71edd029e1288f97065a0bb47aa40919f5a3c9c749821b014e34ec1238031016a3acc0838fa90d1e1f7c78787d30c1618443d78faf1dba02ec048901a816b00c4793821b0b4200dc7f187d30faa1ebc43682490169041e0ef8036816b4124a8e85011db9029e7d68f271d26086c2d08037180a302420a8f9f0072029c7d4868f1fc60ecc3e887d5092e1ee443688070ad218d431885e30ea614cc306860f0e2a1b149ea8fb11132228c37c850d10720a347c181210275029e74980391f5a3c9c10d85a103be3acc7f187d510da54747d7804f84b2037c37740379e4e329c01b804f014e08040838fa501f601bc69d8c2d0c320ebc7d483d90126416c6bf4093804e024ca7a872101690ebe6538f27006e013c0538201020e3e940378c2d03b23acc0cac2551f5e477c377406f81f6107c7cf83d500de4d4c7d4406f805a078c0ec8f6f1d66015403787a110320ebc2d18fb105da409c7aa41078402104c20c8f9f1a7630b401680f5020e3ebc8ef8d7f012602d43d5901f0da606547d44107883234ec2098f9f0ac2041c7d440a7809e00dc6538f27014e3e9407d85a51a76009c05e87ab0f4610c47d483d9000110c601b8f270c86013c01b8f27194e029c2d28431045e477c23044319e4e3ebc1fa8faf1e4e329c7d280fb045e533c6bf811928fe10c44b445a5994e029c7d2841f04763e7c1ea85a507de26722d2c1d91d6609542d28fae814f104c20c8f9f1a7600b407a80bd0f56407c3698fa903b23acc12a8faf0cde190a027c037194e3c9c7d680a71a76009c11080f5017a1eac3d8885f203e1e8c436863f1dba013c7d286910ad219ec7d48595157119ee69d8221004e03d405e87ab0f460764759805500d918fe11086110c7e3ea434786f0809f08840278faf180e302c3378fa90da63e7c20284110cf63acc1c2c251070919ee2818af31afd19be35285c3096e11866bf819583b218ba027c25510a6013a053cfad006e3c9c05382012a42174c65381951f4a03ec7d781071f5216541ec866910c220c412a84611d66167e4268d7e832b105433d8f9f0b3e329c0838fa92a161b4ca358668820f076424840a79f5a3c9c0538fa50d22041c4d186ad0d6200dc3378f26820f3c9c65380a71f4a03ec7d68691006e0324116894d1dba041c35840a79f5a00dc6538f27082a3e7c2cf8195014e3ea4347950b2c021b4a053cf271f5a029c7d7866f83b23acc2d2c5d304b3092476e4195882a3e7c2cf8037194e3c9c1168edd0c2206547d4868f10361b4a0cac037045a3b74083cf270c7e00da053c4151f3e167ca8e8869203e0954369804f9d6607647d44037994e3c9c749802b006e041c69d933b032a03d47cf80bd0836102c2d987ab10aa1f7c9ac935d1f5216947d8866f04b23ebc6cb804f180e477c053871684b3093c12c8edc8cdf0a34205841b074e3c9c0838e93274e08fc32a82591f5e170c5e586bd1eaa0a5c14890690e4e3dba12ccc07181609641c2cc171f2d041e7938e930056106420f8fa51f3e169c1ea9569075e080466188210f4e57d43374037994e3c9c749802b1f5a086c7f187d30f5e041c01b8d3a820f3c9c7d68e930b42086c653802b1fc61f54436951d1f5e1f4c40f8c071816041c7d2869101f61fbc318902d1f3e184420e840d1dba174c60b80c91f2e0e144a682510e361ac2083cf271f5a3a4c2d0821b194e00ac7f187d510da54747d787bf020e35fc12685d31db9041e79391df020e1b863708edc8f7f3c9c7d68e930b42086c0158fe30faa21b4a8e8faf0fa6207c20a8f9f0da63ea42e187bf0f4a090425b8d7f01de2b9a3dfc67f0d4a18c43058fae8f3f075c248475d9dba1fd4722471b83ba3aca377c2531afd1b861248eb28d9300b42cc95f525da4dba33dc5d31f5d19bea678d7e8cd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c1248edd045e3e040f48441087e2ea41288f970f0a057472240b3826600d405941339afe3c9c2a38f27194e35fc07780350062001c02781331d6606c47d285e7235e2cc408c89731fee25c20d8c04f1e4e301c2f394c3235e10ec12b8f97082e190a01acf27194e013c01a805581ea03ec69d84191f4900d602a8faf036200d433f8f27194e00c4003804f03ba166c7d440558362140c02a41b1806a3c9c02a8ca71afe151c6bf8f2701de06c47d4867f0062001c02786a31f4a0f641318edd166234eca7a87a50fd209f42bac2011029098e6bf824d1e4d06c602786a10ae900d6027805504c6140c7d78f27194e06c47d4863501ea00d469d46359e4e013c2818faf0d1200c4003859b849e3b7421ed4cf0cfa08040158e9284c73c9c6bf85471e4e35fc02a804f0c26173c12b843d0ce906c602a81b104c6077602a81d903ba4f0a131cfaf04c635fa2bac2631f5d06c602781dd073e0df45d440559d663c9c31a8eb3194e06c479386a51f5219fc02a8031000e013c3518fa501f60f641298d7f0aea09f412487e51dba1e8c598859a8d4b013c35086348aeb08048ef8cc30aea30b22cdd1e91a7506c639a8ca71d6601540188007009e3c9c0d88fa501f609547d7806f0b363ea40f6869307b215d413e8d3b0fe21f922cdcf27009e2ea4128843d86fa3e5a037cf27009e08048ef8cc300de30b20d8c04f03623c9c39a8eb30b364c7c0f882fb0c6a013c309843d090a558c3ff874d0f120dcc1c7459b9e4e013c31a8613087a483a286c50d0b3519f611794ce8cdf184c40043b1805a0ec2334ca8b000e2742321c54f182d166e7d08ca307ae3e62015c59b005640b231fc4ef0dae1ca2314c3a907561b422f0c61903561ffca6e459f8c32167a2d0cb7b17720864576459f8e8e293a1d7c3af177115d694692be8a93332c69884991a7112de1038d62820f041c6448d0d01ee3c72230c6d50e8509662d8952e814f56e466e404f814e00c47d6800708c2013c79381d903ae3ea4653868f04b2048469d822101ea09f43f187a90a0635fc0138f2701ea3eb41108e8e84b33eb402780a703b23ea42ca84611e4e1a3c0eb8ca703aa00c40038faf096e0e8c12d8d7f04b20ee469d80e7021a088413e8fa50fca0f6442f8668896f013c05381d91f523eb43548f270d1e00c4248c007140d098e12d8f26809f118405382630922173c0278f1120d9013e0278e928923098c79380a71f5e1244123825b1afe09649dc4491814e11847938faf04b6167a131ce931f5a3c9c10d80a7092246cc281805100b235fc65380ef04c5013e7d68f270436168401880070cfe140c6bf8575009d124601880071d263eb4793821b13b6091c0538faf04b635fc12c8e44809f329c015804e84b3041412c44619dba029c793824f1f5e179c2818d7e870b1ae49ba425980be4eba05ec0bd09223222081cc1524a1037e00495c0814f3eb475980a71e4e037c0818d3b08c23ea42ca868f04a635fc12c8717070911867d68f271a760884018800704a635fc12c81e503c6329c1cf825501ea3ebc2e1861f06fa41b433e867f0c061a9413e8fa508c21f947cf901f07aa201212ccf27048e0962081cf271d66040c1298d7f0a923c9c759864303d9040e7938fad020619fc34286911f5e3e942e184b70265065610081fe82073c9c1298d7f02063a4c3378ca703ce1dba081c6d303c6040a06fc6e11e4d029e01880071d663eb40538fa90b2a3c9c34781951a76088412989db1afe091c12283850c52037c044865081bf03e47d280df0c690e166058c07194e03d40138cfd07a2542c1ec87bb1f4a14fc2028384832b3c9c75981950bc21c6c116880f0ddd17860ca80a70bc207aa314c6b101be1aa20cac0a71e4e3acc0f6871b045a06522f3c6291e4d15261168259a3be18d2053c031000e3acc7d68f27014e34ec11089db048e09140f28ca701ea09547d785c304b21f94360827d1f4a19fc31f42598062001c7938eb31f5a029c69d822113b6091c0f28ca7004e03d402a85e6814f3c9c7598fad014e19fc34286911f5e3e942e182531afe12dc12c40a79e4e3acc1298d7f014e1c6c2a486d28e37096479340a79f5a3acc79382531afe00c40038e930436276c120866f014e329a337c5a1043600c4003802b04aa40b47d780fb1f4a1a9433740b38166391238bc1e10edd1bc61da80e28da7026c116929e8923124478e46c987ae569c369467b8e824b8a337c5c3096d098e01582631c5119464a6800712e9190e12993c11afd18fe25b86ee8c6b09547d746318dba1992317c2010199189628a95bc8c2f18343ba460f89de13e43dd460d8a26482a2f1c515248916965448007139515a620690528ac340f4ab2450d8a1a3e6c1ec8ca08a1b0f4c1ea8ca48a03187c907449181e235a221ac72509b9024621a809088c31f643dd438d8dae41c2083c1070719018e2a781e9254a018c40e4431a5061caa083c0fb01ea34ca05ec107194603cc62f40b9808a013421540038172000c05e41df81ba077c81743f5899a147c3c343af800a2bb21c6cc5501f232b20efc05d01b9067e6018bf509322cd20afc5a1203a38a209dc3d70d91041e07d80ef1af1040e08283a2816b06ac8004091929a09bc4d9404f81de40b201bc15f09b900d62df8ca70832107c7d28f9f2a161a1c2cc95ff0da5) (ReplayFast.packedGroup 6 0x31d471580f519c51e7e9088601273a16e40e48bf30012074c6104793837e164a3abc48f0fcd12362b989e885d721444248877109e1edc42190bf08be2ecc2ee403190a2211c41f8845214a139c29886b70d8a00c495487190eae1e7c17585bf0b32182c434848d0f251ebe27787ae8c6706c428245dda206197413985dd0bb218cc8f247b381620d640c547af8bda0e343f047a781aa115429880b104d655b23d1c1bb104e15823cfc35927f2211c41f8845214a139c29886c50eae214c38c42659e3209946b441ef86b209b40f746c18a5e1b0212ac67f04a9024e0748092886317cc218438387560e0a3cbc0b71f51179e11085e68f0b09dc82a478186322e7a3a8c27700e506d63a881b48edf09dc9f44761a8aa037a250c505094118fe384863e8ebb12bc607438d8e120e32171c27705c50b8613b82e085bf09dc16f437184ee0dc23a1c2772bd51cd613b95f08e3702dca72471784ee2ad2377c583127d10de139843687ef13341fb46e184022d920c3c01d030d1b5613b8fc287070ef41c146d184ee1e5a25fc495097d05fe3a8817e8c37134c30d45e79d7e20f2091c1230f01158609192928a8f0c4c575449ba50649aa1c8c537262d0de61398b1e86cb117c139836486cf033c83e93c286cb1a7434d85d70c4e07cca43824686bf18142b0427786ce048e09185e70936048e091835f04ed0a1e46380071239048e091828706be0b461c8899a850f0d941af828713b6001c4c34287868a0a1c1af8737068a0de450482d121150de61af958303621282143c379050d14ae5928b9b25b108361068bab17150c062e786ae85b7226456488a2850f09a45654277816e098e50280071325077650381c1800e26520d8c4df2321048e0918007050e0704a688123000e0d944cc852f000e0d144c3899504ee0dd493184df09ca06c40ee41c18246001c0e0830106ca2692091c35f04c6534409142d99b8a3cbc24c8f4685af137c5384263816e2814091870b06ca276c18680b705b2067416b82db0c124e743c68a5104c50b6e186870b05ae276c2a780b70c0a25c416d9585063a30044a18d970a550b5e27e82d70a8e05d2295c321099651ba16dc48907ba03846ab42d982461c2c18682db05b253a216dc12301121c2c18694e905b64944952410b8a5e042a271c4530cbe4a22091c1c1024511f62779059160d0c0623e80b709c6001c38a830106ca2682271c71506022eec9fc884f1026552c23ec71506be0c0409141c186be0704352830189c6070413486d109ce001c1a2830108fa0dd486586c324c6272429591428da307042718007016e2732271c1c109370d7c50541c1893607044cb449b89364fe4427881303820d7c1a291171315126e0e08287816e264a0e0c35f000e2824368835f03820a1c27142d18d864c7490042878e0a139c1a293f9108e20fc240849b029213c487686c305a20b64143871889374fe442290a50bd61f0429b800724021284845849b0a16438a271c1c1000e0d7c1a293f9108a1f0421f80b105f2062c285813121161b0c89292008937138c362919b09351b461af8537000e0d140e086d1140e18b4136945f0266001c47093f9108a42943ac91d924011b460e0835f000e1b420e0c0b706be0702368ca07087e14d629b853485f314dc9fc82f910891b0641693f88d3300a472d425f84ae097c765465b840e3bd229aca9d108a1f048528e64892334bc78b82211f0d10e679d824b1dd90e0636292da86bb387470482491c5507360e68c56816f14ec6c09129087e10e400384f72662360450080b70e9a0e0491586592b0a0c7c29d91290872001c6c084f726620f747f990d70922157c225854b0266563c41787b71766276cabb836506320d7442c9283271246c21c0cd810d8210e40038a08816f10e400386c10a7613dc2af844b2662435c6c091291fe615441a2843f026628244708a01140e283432d80b72aee1d1c1b3838113b627b425080b104f214d409c84e10f66062c3e187c5106e21dc245849d0d860f5c34c914a816f001c5068345141601cc05b812288731b0427b93310a76157c22590d71b0244a47f98345087e265c4c58995131e1b4438581330786262c13d958529ba0dcc32c80d50872500c41746d1931e24b44cd46c18d82001c27b90d70a7636045038ff302664cc450091290ada255a360c4f72662435c29d8d8122523fcc21f8133132a15b44c746a593ae001c54846a19382001c53e467d951a001c4e946359416179e00389988b370dfc1a1454785b2079439744a183ba280a21fc957000e2512099c9ff000e263205bc737026602dc438443d826220d21a4c7ed1c620ad46fc4263863a300212ac34914fd07760038990836312844c641338cb6115c3b040b385120d0a037c5331561015607980f91895013e07b8cb8806314cc9ea402b9e4e329c027805502663c9c6538031000e013c0598fa503623ea4349843d00de02cc7d28f2703623ea43498ca70062001c0ee81d51d26330c01541dd836202cc7d28f271f521a4c01a8031000e329c1ec8a7507de0eb4544804f0ac219a420f83b5185a12e44ed86b70caa2a32037c04f036202cc7d28f27006a00c40038ca702663acc0f682551f5e01bc4ed8249045e3b720d8c1332086013c0598fa502663c9c01a8ca70062001c6058c071d6609547d785c300de)) (q (ReplayFast.packedGroup 6 0x55ac3d189ea85c30c2427e85ed207e141426f8531005e155c42290a50f82064c1ac83910a161d6c30086c322f5064e8c889ea810f141426f8531005e064c84a8557109e1edc423883f0e9a0df418480871476574c36286b70e0a04c41d687190bae526c3ee8a1513ca116c568956a810f141426f8531005e064c84a8557109221dc423883f0e9a0df4184845f05c213ec1858273060a021c36286b70e0a0eb438c85d71129021e1e284fb050a09dc481808728c6118c32c928507e50c1684a874d06fa0a14184827709be1214043834d2ba61b1435b870502620eb41828718869b09cc5118e8309c50c2e29a84df0a62155c423883f13ce574c36286b70e0a04c41d687f085c300bc29a845f0a0a137c29890950aae212443b8847107e1d341be855106160d3417087db04e60de434e865906d90de62eb87dc86db0fe484a890308be09dc1be93130f1a135c388870f08922f2c067956d01560daa170ca172ba604c4170434d93ce1f6c4ee430b81ce0384244830b04e603546b5430b94461f6c50743058bae4bf20c9c5310a0a137c0178557108e20fc184819300ee383452195d30d8a1adc382813129fa0eb438c81ef8fde02020c9c02f0a0a137c2988557108a17ac03b8535061206b4424887704ee464448789eb06f21d7c94381bb274504fe1fc938f08924a949e483c100d247f40f540819436383450a4077a32228fa018ca3d1c1a2912017c505005e00c403b89551ff6258a03bc0310a0a00bc4aa917912ca0d8c3a390bb0a0a00bc0188955027242544b388b51172137c2988961253225941b184fd062e1c1c03b88670d861dc431b872d29d6096487e407789be0dcc884929d115100c6017850509be14c403b8081252a18ac09f8197006204e41ab90a30916142c41d85eb0f9221140c985550156112c8e14031a52a04fc01889fd062639ca018c9f911b22374018408180ee141404081ef06a214c426f8a3b10c6290c18987071202065c32e837b2592112c22984591446285ca2183c5011613ec1a641ef8a0a020409c802f00ee065c26f85310df218ac245883b0bd620dc3e48889108a227c2aa844b027e428c28581ef06ae064c1b08ddd01560e8c0b3811e83df465451d855d13cd04fe3fa8a40810314140178077032e137c29888df11b627e44fb931b0102218c1b189fd01120d6c1898b95182a0e7495283730cba0124964802308b2054489187e681034c6c4fc8505032e14c431587f529fa1f9c04593f713b20d6431687490eb20bec3f688a280ef00bc03b8e6b09fa0c5c1b085ed0f3d01de03b83631cd501de84a802f0a0a137c2988197062e01dc51f890b13fa291409c83570d9e428c245850b107617ac41b87c9108a227c0c985550aa6109c3ac80ab0896286c359919880ef0c5c27e853100ee27ec51e81390e0e137c32e837b20424b24454844b08a611642f58a251432127404583c5075a1f2a03bc19709be14c494c873713ee1c1c32e837b0f264b22017c2771e22141409f81ef005e09dc4b1896700ee42f44b24077916e22cc018402f83de04fc13b802f06124de2018d1d70e6e1c0c26f85310aae00c4860402fa52a09dc2828531060a0c240408197050a16041ce8373005e243c52286c50e0a02241ad813115c60f7c22585d71fd20474a1681f0805f137c298870323ae241c017802300ee02247f44077889611d49648663144900be48380772a7a28648f6802f14490c16521863314810b8636a87dc83df141409f8fc705c20c244b3837d0e9a218c85085eb12c2258c298870512ca1b14a7e895904ee3e0c0988b0d0f1e4be40f7895285c33f1c4b0850509be14c4aa9402fa47600ba09fc505027e0b8426f909512ce464494a896485c309dc735413f8a0a04fc170955112c90b8684a81b112cd04fe18590950a0a137c29884fd060a0b841ed813f121e0db452243db86160b8427e88ff06da28f2170c9050dca0b8209fc7070616065c27e90e9027e020432e837b2592112c22984590886008c1ed808b2886486c56d8a2487b70c2c1b68a18860b0c2c0cb84fd21d204fc0408277212a1c5414684df0a62154400383db147e24344858909121e008c2138845214a121c4f583590c5a52841368f6f0eb21ce439d86cd0b8a286c9ad83050bb61ff22e2c08b0055121e0cb9444884f154c2aa8a1b08a6510c51343db832e43a404084df0a621cdc38383db11f623fc011837b0efe229445488af089617ac852884b084e121c7f480d7011628848f68a14884f020447f88fb004614c44f283592952189c73383fd0b8a109a1edc7070e6e065c874808109be14c432e837b20424b247bd88a90896114c852844307b651143fb41ad835a069c36847f791a62774a4b89de8feb0d444fd47f18e321fbe2eb949a8fdb20e4a8a81748fcf0d444f747938896236c7bd845313de27c404583c528860d322add381036a1e4a0a2c4f10ab60514742467588be2a52221c5870b1619d422147df86f647723edc70528c9060e0c192728fb313948c847d588aa0354a9f417981aa05e21bcc62704b219041bc90fd21e912ee09a9438870711e429f83b509560e0c36b84ba8fa704c436a939c8fa309dc52f42e1835a069c17047cda57638ca3e2ce3b1c660bb470447c38012005443f47bf8d023cda2c7d42f1b3d16060d68581034e163c37a82e08f73) (ReplayFast.packedGroup 6 0x4de1528df2810f01fc9cb4081a0024114011833d05120cfa01ac31300b200d203bc07b2065016605b819b074500d609b831306c201640dd80350c02535c969939d02de17b201ac059037600d409b90952b061e04282831306c228e40dd895f073a488445588ad104620ac43b8a3314261974139845d09c20e2434e869b143e175c313860903d609041dc813e80b300d402c8137212a06b201ac13700b200bcac18059026e0d8403b8309062600bc27786010e621c0490881830d8641041b9803505b6216c0e884e506ae27ba01ac313005e13bc300873109a617b41b0838d212a0de4487803500f607da03bc13700b208d484a836101a606340d381bf04c2099401784ef212a0d8429b83130e6e0b6cabf830b06ae0e3ca5481d10c4e1b0c156818b015609140fd90fd20ba1cbc04085d709ca116c03b865d010d09961bc8a3f04e63c9a130c02f0a6e25541ab89670e6e0b6c0e886c3095609820c6d09506c20c4c3c08537031a1cdc1308c1f010109864b0922312b106360c68966846b0d84189928a831b14dc1858379143628fc2b58273108a3c1c73a82ab1b4504de0c6805904ca0cb451a8059031a09841328367065a0dcc0dd8277062604dc056823505bf05241b682de846b0f6c1774137831a06ec11a8313065e123c27881490ede04dc37993a500f6056c98193c510110cbe0c681bb06260d9417785790fa50cb60dd823504ee0c4c017848f02920b7c196832f0662090482b823e86cf063413b93b886cb15840988a3505df141484b82ee84cb4a1c0c642619b4206362138059035a09942138059031a0d84184802f0ae6240c521864d04c21f6450b426586c2109c02c853706260e8c0d6826506162552132c35700563dbc0b0828f1bbe0aa41568e9310063ec202cc31304ca0d940dd83670c024b4c0f580592366180432686a886cf109c4c9899b160a265a1b2c42704ca0d94189904106e649040c187011326266c42d84e513190d964c989970ae62622132c2651336264c4ca83c11289099684a831306c20df43a68993132a25144cb84e727f2117c13987050ae6211c4278849131220fc3db88770fba06ec2eb836506ce3a04132442786c23c421efc70d09f252ba0d6c1ad00e50f6e0988560878314bc706439d86f628e21c8c3450ea10de6522835713f90dae26284d902f90d3651b802f13310bbe5228a3905de266a175c4e705d64652184c1a703560d32182c5250a2a109411d842285d754cc44842bf996632ac24c8c6a8507104c72941ef8d7e0afa0d6c35713e906364fe8b0513f104d61ab807281a7579c69540d18b1e3912038c6df26d501ae6fc82931bf5014e272810a805f00c494a802f10c600c2017c50509be14c42ab88450bd6014c1bc802f147645644fb402f8a0a00bc02980310ea601ac26f85310aae21142f5915908be212443b87c1108642fc46e88d913fa0bac381865d04e6440c06980d10efa462c2ec850b0e7e1cf4182406b805e0de429883da80a714c428284df005e0de401888630aae21143e08843217e1d1c13b806b10ce1b0c0298a3b147e01c428587de80e314c40c680b1162e2792029c02f0a0a14c403588670d860de401888630e8e09dc1ed805311d614c4017837907b6141426f8557108a17ac24e83a500621d4c4f588d10739014e43386c30a62137c2ab88450bd6127429880b10cea137c2ab884f0f6e117c13c810100a600b44248877108e20fc2a187770e0a189c09a945f00e104de18481bb078104d638c91cd28cd01ae28281310a62137c01783790062218c2ab88450bd6211c41f875306120a140d6806b11d619543619421075a04d451d88ff0e0a1c642eb836b25a61f440618e84826b14c42ab8847107e0f6c382871929fa07ba035c135026e04c426f85310aae213c3db8843217e0e4451d88f911fa279451f870501621f54135837b144247743c1873f0e7a19643309463142a116cab5933500d62b440688282872314c42ab884910ee210c85f83db07be27ac46888d507210f7e22f85310aae212443b884f0f6e02c413c86750202033c03492251c1a1e9c51383f91fee43642ef808087b7383452143c1961a40e21cec45f0a62155c4248877108642fc2ee439188be17721bcc379252a00c21bcc0310a0a0de409c90f710cd0de6017803110c614c4aa8830b861627da043c273287a155a018c505010e0a3409c80310c56219a018c0310a0a021c09c88670d8648e2177c50522f2021a018c5050a62021c09c802f22f2219c55290950061021e04389fb0a0a137c2988557108e20fc043863313fa0df484a86f913f218ac98d90932ba64aa47de84c709b61c4409882fb05de05ec9b88eb8861738344fe40879d16021a182c69b0d3a16542bb84bb102e1274402818c810f141426f802f010e0b8418482770a62155c4218845148a05e485f85eb0e0e0dec3bf87830a161964182947306f2039c4f480b104d6048c1858d1a86f31d7c0dd836d865a0d3632682408617497c94743058a0a137c298802f0aae21143e0830909fa17b4182903f13d10c1618484fd0bda241448380e70a6202c4135818d0262180449192511dc6346c9d7950685c314c40184179948a05e45124087861209dc9bc8087061200bc28284df0a62155c42787b705c2464452195d30d8a1adc3828131075a526450d845b15a2))) (q (q (ReplayFast.packedGroup 6 0x884664435b809214540c282f102990ae65d682eb05260ae214dc29b06b63d3c1508f8486b70a6c15682931ecd0bae7808d23040e3b4207ec0350316085411080fd1d950ae65ee8db6853737b46e682951ba50a1e01a8a53031509066e78c131745089e1cd8bfc815f29246378c11015e34b414f8cea83ff02dc86e41fd9b7e33fa018c319006106c6325818a81a73814719829f1cbd003e00780d311c106a6abb818a81a7001c45d40cda96a334a03ac1ab034e4e9c734818a803b0904543818a801f0c4c01a81a900ea003c0d3818b03560d82007c00f003a2e2203ac1a7006a062c0d5820c806318040f540218af2422200fc51325fd006678b8ed704123e1a00bc197006a0c4c1ad80890032005c952937b2961006600880130f85005e0f894b303d1004645e801700ea15041d387330d8612bc069853108a2218c06680310022008400f8019121e23fc14d870305fe555c95e88e908965782069c01700ea12bc03a845110c64cbc01a818b122a0d4c03940cd977a01d61758dd5002d00c61758902802f005c0188455242a121c6d34017802e0ae40184017806201d47a88016806303341758075006216342bf86f503620dbc45f89211236034c7fd89111cbe574c13b819d090e3ec40c48d4c83630bac4658007123d034e066803100ea0bac003886f12421b1448f40cd850e00c601888c7006200d40c580cd01a606c431688c8836300d42c5857f00ea034c32b803503161634175857f00ea1bd42c5801f1fbe244c13b81ff07f9034e06680310b1a15fc2c880d30cca4e12069c5050362233a066c03100ea2332018c035031601d4018893306b20bac49889250a0a16342bf86f5002200840668277029a24540e49159027220dc6d581fd113e089c3ac40cd806a062c03a803112660d641758931124a16342bf86f51f6101d645e800711c601d40669295088611a424240cd806a00442c5801f019a0d9406942b9a026034a03ac3ab08c6231c01080190022007c03a8863117e3f9c427881305d6232c15c95471191005e242858d075215fc7548017200d0eae2bf8587090a11c417583ab0c0e218c23188c9119622fc460886a88c7218c23143ab8a7a4f921b2c1ff090a0eac1d48364890f044c082862888fb00d4295818a85d70dbc17585870032074c47180350a8e39aa224c2251cfd0d96a4e95e708921a8c01a818b002215fc1228a5304ee07220ccc365033111d6017807285d711d424286e705d511d6228909501a5118e00388e2848b3094122818a88ab12141d383ab2b010ff61fe95211d96084c7a4445191c60dbe00388bc85d71214069846729390b6e20c8ff8850300a47218e111106387a13fc0071311064e273892b27f1063ea868e048317063c0c98987000e276c18b8987000e276c0c9802f29aa27a484a827f06e6062c4f5870710b613941da89dc84ff261c00389db032600bca6a89e904fe27641ab909513d6062c872837b05b63ddc5bf948484ff261c00389db0326560c017418b8326261c00389db212a062c4c3800713b600bc0c7c27f13c5062e0c993490316575c140418b8326560c0c9934913d227ac39b8987000e276c1b7853705d627641ab88d311ae0c5c22a8451031e062c28480ab2462051c0a0887f2b3a564426d80d72482277c25a89e488ab261c00389db0e6e14dcabf837307411146098923086df261c00389db032e064caeb82eb83264d2414089e90a7e412c58386c3130e0bac1ab89d885d704c44c38947108a51ec22582eb0a9a0fe41b784250c4e02ac589875885d7251c422947b12a611544ef428193d209fc4c38135148d064e4f3898703260bac4ec83510502278a175c193130e001c4ed802f13ce276424685410e8e0d8c89e82ea8327279c13f8987032627a4257800708a2276a0c9c987000e276c13f8e8b13c6139c0c94451805e278a13fc27f130d0a062288281130d114628289db000e267a213c70522210d9e1b3836c87fb5484102821f1de90f6e22b845114e90f060d592b2877303041fe87ea873b4c847a58fd90d263f421c7c23125210e265a68b5304a62c021bcc3791e663cf43418f3e86f30de434686871e890de63df8f3486db3f1434586911fa90d9e34486931f990d96296820518190d867028e2b040638721a6c34d042e0894713434d9bee087c700433f84523d2219eccdb19ba085c66b432f8556397a196c0a10c461884294430b842a3b2a184cced20d62a1a053d5b9265a029a177c24b1df10b863d9896085bf12042fe42cb84923aba14dc8db11be008a01ac3610069099e29f873284cb1b0c23e4261876a11ec1654035806a0c4ca6d423588b2522a06ac0d5131d07364a7802f12f5072e1bd896682f32544017897e806b55dc01a4017802e579c13340efa562073407780f51981016652d8a63209e2a8201acd8100b24a1c1898261006a109c0bc834d04ee06ec16f4179846a28da02cc31300b2109c01a8313039610c451b826106260d8401a802f0a620e3411a860106124e7448389650ab605e2130c0351331072e01a8a37006a109c4cc831306c20e7c1b983a30a62291452089fb09ce0bfc44393231ede460461b91951086175c6eb829b0ff6072c3cd423585c225920fbc5850be61c3448c41ad935a00c4532419b8d1a3c7a0c6c5f3296d060e7a98730827f311c60c84991689) (ReplayFast.packedGroup 6 0x30e061818a837706ec0c545e78c76062a2f0c64d0315091e123818a8487090c0c545dd8ca6062a0dfc1bf031508fe11f818a8bb7080432b437184020dc205fc0bf031507e60fc818a8bb32c5c0c545c58caa062a2d3c9c7000e2a0a064c0c90315164e6c08a3289db47cc39a8b950a7e0272258c035031612c42c940538a7e43ac27686c300a628522d2ccdb043e33822c9c5050a9315242c9821d043e34fc6a3849919a1164e16c82291a31152646285490442376c7ce84991f550d361a68e431bfa086c70f43c18c3e0d52008c0110781020600880808b230044a964145802205121c1c0110705163e00887ae8b1b00442f040b5802202d2173c01105cd162e0088b0a8b0f004449c41878022061a2c0c011289115fe0088bca828700440a143f780220fda2b5c0110fc115760088a928ab700442fb454d802243f218ac0110629151e008861a8a8300443c54537802221fa299c01122d114be0088e0e85ef004417b452d8022564a289c01124751426008867089c7004489c44e180221de226fc011221d13560089452818b004406244c580222c5225dc011240512d6008933c893b0044822448d802249e2245c0112241121e0088744890b004488f44758022420a231c0110ffd115600890f08887004480043ff8022400a1c0c0111fdd0d5600885928047004401141978a664dca039c35900e5005e04495030626065c1d18277002d0d1e18e831b168505f626084cf02f909665988c80834305443ce4185806a4a420b4c03503160d6423a41259d223a7410f8e7c81470d541a389b680bb004426a84cf00ba41140518022807b04940b4803d00720dc411c827703410496092848f007a00e41b882390b7a0c94193904b20622fc45c782a9168d01ae0c28e2d00d506166cc8d9b052236520b4c03d00720dc411c8b80824b00f401c8371047209dc5c085bd00df16c4a62403d80720dc411c806f007a05a40f9403d824a01bc01c8371047209dc01e818504b2060a0c2c2770df24ae455d403d80720dc411c812504ee01bc39886f9157604ac0a6803d03e50496008818509de01bc01c8371047208cc13b800f0e5618fc12c873109a643f47f2861308860492197c32f17e1061601c8371047209dc0c2930b04333f9455d418580720dc43208239047a16143a7818507fe00e41b8823d047202dc320874f030a161429f806f0466189c339846307021b0c35e84a909160eac212852506860dcc10c8485264211541488f6a890b169433e86690a5e0c0c90f8a8e870300e41b886410472194c29f800f15760c941c0840b04cd0e06008874f0b0a443c1c08bf088c7161401c83710c8208f411c874f030a19cc29f8233080e104c133874f091e1af41d585290887122c18f8462830b14fc13b80b707f21d5c192818515761e74212846905af06742448e3a80df004403785c30c260b5c00785a9163a164a16bc01100de170c13b800f0b52184c2c990010e1e0b5c3c482cf063e0c6c3ab86f921dd0b5e008806f0b86003c2d486130b261c3ca74801100de170c13b800f0b52184c2c9870f0072400493a8371047202dc35e87250f120b3c18f913b082e018c0ab808902c2468c587848b0122001c4b88a7312e501be13b84870dee537413b803906e208e42218487016e1af4361858502620804007862700de3fc483486f907a212148ec848880df09dc05b8345071a181416b8073139a273c4e289b909c201ba16bc2d7091a219c4e4448d8eb2228c41c92c309410b5e003886f05ae282c94c82d0891739fc78b82911e09118e2318f7704963b5a231c46305223dac1278ed2891306743e644878886161401c8371047209dc55d86bf29d24f742558c152071121674695691ef1118e737824f1d41110e01c8371047209dc7f28abb002200e41b88277001e126c5e5412584ee1d0c09294aa87572fc45c7829117bd0e061978529188e0aac5c6432f971e0aac62442199dae093c7c441f59c760cbc70241ad89fa1cba02cc277016e016209fcbbf233a2cba01cc011006a0e4c0c58277001e00e43a185b126160aeca5584ef0c26185430c853f0dde083420f94e715de185401a83212bca4caa01cc03504ee0eac0fa81ad083204fc4fb80391b2e439c30c8ecb1dda1a2c77b413f95762e04192832706461cd45db9056807306b420f841903ea0eac01a8a5104ee27dc99080390c3204fc32b40399cde3ba477680391de104fe20f840f08420ca4195939b284a1414221813f0df614a489d854f0ce506b61d58035031609dc05b820d0c320ca4195832321ce195c55d872b0b6627dc10c853f0a0a06b41c08a63005e26aa10cc20308aa08645e88f311e8614a401c84071e75086610c8afb1a8a14a434984071a8511565c68e7f1d3614a434984071d31080e5c78afd04322f4a0fac3ab006a062c0fa820d083e10841018267088700d413b800f246a005c0064203806a062c0fa820d2a52141492e82031d463a5c24c8dac875700d41c9818b04ee439481d92bf0f5a0eac282925d0886081c228cd4d157a3502221cef91b72126477441b7976a2f441038afa8073169c01c83d325e206da1d5c53f20964c2c25943a98986134c39643a78fe627fa0fec3a717ca07f424c8be6874f082410a8d1886df0dbc1d382930bce36c21d3cbeb19f10dbe5ee8209042a0a4c68443659b7a)) (q (ReplayFast.packedGroup 6 0x17603b800f2b3a02240a88581029e0172031c0630d161a447ee40639f9e1a147e8405189fa0c64081824e804f00d405b819d0632053c013808902d209dc036806300a208ac19184e10b7a4a9436b902a80c701b413b8369006a02dc18c8431033a053c013808909fa02ec007874d0e1648ac39892730cee131416186d700c6490c11b8469085901b613b8369063210c4013800f0af616240fd86fd00a2153cac2831f0ad5014601a80b7033a022418c80bb00a60dfc028837513160e44036810d06be0e9c22c843880db097c6b3824b1ad901467dc8ee11e521a447db810d049a360a013c035016e0674044831907be014401381530c02074c2c982de80a313f418c8277001e11b42f684aa804f09dc01a80b706320674044860103e606f490e94f92a1208dc11583df29a219fc07384fd01760a743ce814d092e05c4354850306fe4c0c028829f006a0dfc05d8c5b004e01b43d087a50f5220643f482b707623cc413e800700050ade6b28f3d1e5a21e4761429f98b60a7c016806d0f4220641d88d651a250a7e65e8cff049a343a14ec2770632022430081f3243a16e41ef84fd002a0504127c1f703a508f618c81ac8473118ca6e423382ce07b20f7cf3107a63cea0b8c5190a36166a078c5bd02d103b607980ed18a103a607880e8809f32fc07d804e8177178405d40db82d21da406640bb81b608cc11c816901760adc0f781711b72093c124824d1be236bc2818d4e83df05a411c80db056e08cc737824f049209347508e610a0635720b8c1690472036c15b8233053a3b4c1278249049a3dac75685031ae502ee05d827702e21da42d88319204905c605d831902d208e406d823d006a07bc05d817104660da418d875905de43b43b8423d9cfe372415a8f4c83df036c11c875682d70d245bb8d9c82b338741258e2a81b702ec0b5816302b208cc06d8743184638745b78e2b057a092470440db8176058c0b38239047a09dc14f849906360c9419381ef240a2dbc3af80db023e03bc0e58e4881b7058c0b3875f2062018408f8267172a036a24cc2390ea10a7e0b4827729de2e3414f8c46817705a41b4803c806700cc01a9035093220843d880bb0ef3001c540477184ee299c13889268edf2e3c1d98c1a8ec32f7c5c7829f18911d7e20b90188ebb1af4a7342b7856e37223adc4430685034e0b180d28ea3034c0b440cd819a3a1c3a88f6c8eb33ef474a82b51bc11d5e0b48d051c091d4615a8dd081d7388c66f80eb1aad1d3e5a48b29053a2d523a4c18f02d11b064c58351141112ae08181d287bf180418c89808707050401142f98ca610aa0b4c2770e8a1d2413b80b713ea0d141b1801713f6255417c89fd0e6e05a427889890a6a02c44fb83830d8612ac87689ef0262116c3cc438384ee02dc4fa800f068a042c84584e513f227bc18b83df070505a613b836313f605a44c442f984ee02dc4fa82f90a1700bc4c442f98a9e09dc00b89550e920d8c4fd80b713ea0d14278853f05e242543a689890daa27e417c847d0a16189c360474984ee00d43a2c27f13d903a65958cbf01d2344239fc5b50bb51cf64d78271137d0de67a38f390d1a3d020bfc17f0ce90db62da835a861f0c3c262872a85b32bec10e8bd083fb07f416c436786f20d9c347836c8b33160c1fd84ba8b2717bc9e340b3845602ca276c653084512be2cc83d719f90ea66938cd505423532196cdc91e0a0a847a642e1811204620eecfe70d9e484a029c99503ba164c01a802f00a60d4c1ac89f7095e28f2029c2e113ee07742c9802f147e052402942e183ba164c1708a3f00a700bc01a801709e225840588053147a0d8c3a3832c80a71cdc02942e185c207742c9802f006a005c278896106c61d1c058832d98161b5469d42e183ba164c098828d001e00bc01a8a3f147a0b840a586c3147613bc18b814129d20e341d4828b0e1a2aec196856a85c3164c01a8a3f147a521445187c7002e0b82100c20109d90d6e1009046865b08041ad418b84020cb20a7c14f03150046008818a85bf0b7c0c542f184020bc2184c20106111ceea60818a810302040c540ad815a062a182c305031516462c8818a85070a0c0c54035806a062a39cc2010f3d1c66896818a8e07080452847018402458a37dc201267d037e10080de8b3f08042cf467b8cf6062a1c9c20107251bce10094b086ef08041bb46ef84021d72373c20123e51b561008874836b06d40c542f585ea062a2c0c5810315187630e818a8aff15fc0c540ff840203fa368c2012045191e323818a8d9b4b8c0c546c58402340235bc2010ec11ace1008c428d4708045bc469d84022dc233ec201253d19d61008a4e8ce30804407466984022fca332d40703150036100800c8577080415d46618402533a32cc2012b49128e10084a28caf08046cb465584021e12329c20121c91936100927c8c9754d40c546238402188a1ddc2010775190610092cc8c7f4be40c5463b84024e5231bc20127690316062818a8c672e940c5462b8402477a314c2012035188610093288c37080496746078402416a2e9c2010ba517f610090268bef19040c542398472062a11dc23b031506f60de818a839308040e4423d847a062a11bc23703150da61b4818a845b08b40c542318462062a065c0cb031508ce119818a845f08bc0c5422b8456062a0fdc1fb0315) (ReplayFast.packedGroup 6 0x8a471342ef84fe27b400b895485d70ff495f8cc480e726a40398a6485bf13cc99842bb90e221ec412884b215213fc2a942b98af61662016c02d095d00f601e816881470d4c05142b7889e1bfa14fc1e10cd10a7632a80ba81bb06ac06e41b58bce06d212fca53048509460ca8034848f003c29b423f89a60fda0fbc3c900a5071e662823e832333b412341838886100c1aa413b976a04ec1028213178d04ee5dc820917f504e6003835906a6295209ac28d026904b64dd800714ed03b62e4830081d703ac5ba8b85043e2dea075c0eb042e08945e340eb97f6086c5dc40b98a3e147414e81c717f101560758055196a03e46a9405581e6547a027c04f195a015405c40e989ee157a05cc0ed18b9013e074804e816702cc19e821d032102ce19e8e1f044637da049c3110b0d009624e83408013186c2dc82770cb21a74329803f025a055c10a9389004a0944a5e86bb001202cc05c8c69156e024c15b40b38e2a3714059867f0c02097a05cc61b04ee04b410a8251298e52f42c480b905f61964005869d02d204e415d81f68273055c300867f00121c5409682770ca6186c09c8de30d92379a09cc1570c0219fc004821504ee0944a5e86bb004a16e49c487150ca61a7430d81390d922ce46668207012636ca09cc009042a09dc12894bd0d7600942dc93890d3a186c14f8b3b0125002610a827704a252f42c494c7025a02e432c800b0d3a05a414980090576065417540098cb200fc05c82fb02ae180433f861b04ee194c096821504a2531ca5e8169052604e415c86bb0b12009438a800b0d3a16e4177820705be0ca43148607027600249cd818285731c547808efd016619fc30086c91dfd04e610a8251298e196401f8139190d09460ab82770ca6186c8254139804a09dc2dc8215271204b432c803f0d3a531ca5e8c9b1586314c35d820718f2024e19480090a51009610a81570e2a02e432c803f004a002c13b86530d3a05a430d85b90a221d745c382510166180420382b90526024c6568c871932325c6298597040e32743148c7881270a4c33f80931dfe1b2477e40938cfe0bbc10380f505be1984951895d02720bd47ad8f5f1ade0f5404942f58d9217a41ec8f5885df34843648d1e85bf3b3c3648ecc8573196401f81570c3609dc329825101661804203867f0e2a002c34e86af0c52097c14f82b70d9236cc1038ccc856f31941038c4c853f36d41038cce84bf370c63386c91b81015602a8b2b1959094610a85110b72186c13b86530eba04b405c82fb0d3a09440b4413b9ec2326c7ae8f011eca04ec6b84215825a02e417d82770d3a05a430d8769042a17f4128c623057108563b587650ed204b405c82770d3a186c2fe82fb02d20ae410a83290a522f6c1498b3e842b2f641498b3c82af09dc32c8157077a1be20fbc1950571055e05c816903ee0d8c17e8a08825b04b40ab41f781720bfc0b441578c4e02e413b869d02d2186c2dc85fd06dd04b619180b904ee1a7430d816902ae0884096415785f618840b4412d9a4e0a4c66a40b983ee0dc409682770d3a02e40ab81d50eca1dac1288f4904ee1a7409680b902ae07543b2876b04a2346c10a8ecb04ee1a7405c812d02ae07543b2876b04a22f4c5e886230a51094612f832304be0c7414f8fb904a23ada14fc29f02fe0884572825115e10a7e1108ab2853b30ac614852884fb2f0c5e2852884bf093c110865a849f341c1048d4883ef055c1cd82770d3a04b40b8cce31cb60884715415784ee1a740968490827b0d946e940098c3609dc32980b30cb200fc004813c80ab2cac02a412d8c3609dc32980b30cb200fc004813d025902ce3b4827701660e4c82594aa827b1da413b853f082e1be41b8860119ee3082096c2770ed202e430d83710cb2128c35d85b90ca61d7400581690da204b41a140b98a2a02e43b484a30726128c35c827706ee490437c412d872a1b8205cc6590a2a149405c40dd8b860f02059c2770ed24e8415d40a98c4610a2036c32902fd01763308118806303e4018827d000e000c3d587b110be21b4af940318fca1f8c42f88412be5009e01a81690ae6282200dc277004e006c18c806d269a5424ab3401b804e05a418c803102a24334095812700620c640138151219a05040948ec12b3a3ff400d94d109fa01dc02e80bb04ee16e40eb80a901ba02cca5e81f70d720e2425f40b3801e1dac92085470d5102a605d800f0152156c33386a8815309dc01a94bd0d760dfc05940318632009c27e8077001e164401384fd063201dc02e80bb001e00c40f98243010a01ae0fc8022806306f418c8277269a009c27e807704ee003c011803500da01ac0fc849d29a2017405d80ad06fe00c41a180970886090c38680a9079619ac2ea95a304ee1e7430640a9825a0382035c00f08da2e549234031815a13f403b8277001e05a49c4849d03f20d0c28c8523015208dc018806b03e6055c981412d81120bd2036c05d004e02ec03685b9037a13f403b813d025a3894aa28052825b13f413b800f06d212741798183094e151a036c027024e05a202ec02700ba09dca848727025a433202ec727004e01740b4817503ca16f202ec277001e17cc2fd84430c0218143938725004e05a42db805d094e01b4093c7cd1c7501b60de81e5029a049c760405d817605a405b803500ba38ec24482372911)))) (q (q (q (ReplayFast.packedGroup 6 0x9fe309846284331a941a7821884f7118c3c342198d4a0d644da409389fa024a0f8c22315f5077e7b482a11bdd072e7698db905423be20e2c14b12cd02e605b80b8837301141a9413b997232ec1028cb6812314ec048403383ca00ca048c1f109ea02dc2af813b012200740c8854f2b0a102460b409189ea1c2c91f81c50b7204ec27a855f03e2085c84a90c5037249a438580b70a9e14bc0e585f303b2162c22a8219048a027499881df04f6001c13f809119e218d213dc3dd099235b210cc5010876190a0e5c1c50e4e06e42dc86d9016e13d40f882dd03962c241aa41cb8b061d2c2c581e501ba0914022850902f504ee0f88217038a06e405b849307ea08642d582c301ba4e240e5813b0375086627a870b247d085e05b847283e3544c3a6831909ea1c2c398926924564234afb41d1842e168410e822316e9071642c95cd037202dc0f185f30bf6162c0e281cb8c3e184c00e41c5837257342f985fb0b1649a427a8696837306ac0d384f5016e01d40bec2db0039052e0a5843f06c625920a5c945087e06e40be81690296258a0dcc31702d2251439b817d21f225741c68277006a05a44a2873702fa43e44ae853f06ee0c5c3bd81b9113242fc0e59220837305a413b834503a21b0c10c949e82fb02dc3bd80b98722252a04ac31705d600d4ac1873880ff01ec011400580fe02540028277017207840f195fb03720cfa05cc1bb000b0254002804d0b7601fc1a982c50ea6123c28e84930996143c26086530dfa078c0f082ed2bf60fcc39d841308ee2f440e280b90d9e30e457c8ad5186203d4347865081731484287816913ee0bd405c868f02f907164ae85a704f62a0204ac005009a01fc247849505a6053203fc2d5000a069c04a82770ca608dc05d807f038a07c204ac3a7070e02521d3c387000a01340d381bb2a9e01fe28e84950a1e0f9403f859108510e1e16a81a7092606e42fb848d277d0b5600284cb098207640eb83f308260134b0694f904ee02540dd42c5800a0b1413b865306d2001416282770ca608dc28e850f017610a41f281c51c361cec1c342c5891e00142dd8493099e0b141d3934705aa0ebc37e86f505ba55ea16ac005091e4d1c16a861b2c190ebe28f86cc874f0e9c26584c12a990e9e16282d5091e00142dd8493099a13041d387310de90e9e00284130a3e451216ac0050b76147c26584c103c20b540f183f32712104c8a242c5858a078c00282c5074e0c3432943a7858a147c2ec81e10a3a143cafd873b000a132c26083f308f6104cafd8387986630f45e88ad715f61a3c07a8982867f0e9c1d7820a80fb2ed409d841f00f90b161628881058e133ca3a42ed8996130423d93d0858b148428f82c5067e2fbc002851f058a176401a8bd10a3a143c1768e1b08521cec1f2847700562b5c57d838701ea25da176c51f058a14841e042c597a2001402681a7092a13040dc813b074e0b1410f8be117aa2bb420a809b0046021c0ec82ed173106e600284cb0982107c209807d176a06e42fa954c858b001402681a7092a13045f48bd902760e9c57a84150136008c1628086878308b41a043bd874e2bb41d7caf5043e2ba21d3c3a707c62ee21d3c21d04522f1a19fc22f0681082e13b83ae82fb2bd45fd8189167900ce0f08730800b132c2608005041600cc32685af1fd500ce105800502fa11e40d3851d0926132c28784c1085618ec01f83f1091a18f4019420b800a1474265850f0982082c2158feb04ee01f45da85f50371082e13b800502fa11ec20c86d30275025661e8c07043e2f4203ec07d15da0814574407d8422081c5dc4033a07606da002c005289a1474287807d085617142478493000a52ac105822f176a05f423b848f15ba2d7c5b48b29012a00ca002c51d0a1e01f4215822f0176581c002420b82fa11ec01a8477033900165e8800515f501f60d384950996133c260859100fa0fc410581e31ffd082e11682370a42147c247849515ee48d20bec4cb09820fb40f283ea805b03d4136802c82ef05f40bb830d289900a601486d3077a2ed495f827716b208145a840299692082c0b4873506e21d3c5948323056a00a45b4876916c1082e19f83a704162d6219fc33f077b1b4c0148b60874f2cc45da4217842e16821cfc00924210e566818d17040a34da1c9cafb0b3d0e265c68b8f0a51085e574821715c10dbe1b7821d0d261a247d1436f86de1a1c79182231cf50dbe78e82231ced0d9699d816906bf0c8c55d4353806a0c1c0e4426984d209b44ba43498c7613b2177c1492ba90a061778280868702dc1c88992867f2d845a4822516b10be6311830905f1082e1058b48867b02dc29e8bcc863f002c0ca42f584fe269a128c61904a1004e934801285df0664177821d042e08146fa92bf19b10bbe70582110416336c95f8df685d713f42f6401382d2004c3a2803500e70bac66140138e8a0c4c3a2803500e6194c177816904d60c2418f8641039215e42bd85f9032a004c04d81d303e20cf40b082f4867b00d42a483c709610c7e3a2803500e60c240b482ef04d6011418043098da2002ca6c40738e8a05a419e833526f242ec3a2803500e61d1401a82ef01ce05a419f8309063d0cfe3a2803502d24cea19ec74502d20e7a184cb31077a0c2218fc50b0e890c462d8841f0eb90c06793833f1a350bd601a8e1f19b6) (ReplayFast.packedGroup 6 0x71413c852b02822f44aad870080c700cc18c816904ee48740a8801b269a00242de403d806a0034019831900120d8c01a8169007a07f41a383a0801b00cc18c816904ee490430084db0e124594031803506c6002404a94ab0d66097c59b838b001a0a4c1458dce80c700cc92084db22ca491c028c0b7033900ce0c6831904ee003c01984cd09a6014403381310e461b8c23a81f30092018a098c05100661c240c68319001e04c2033c05100661c240c68319001e021403381318e5617ec299406789a6133413b800f0dc611d4031c14d02520ae2028c0330e1209dc7f284d3099a063418c800f00a20584042807b093a018c391939d297a16e425381830541018e18c81690e56079455d405180661c2413b8fe50e1604c40c68319001e05a405b921b00a248e4395813d00a600f42fd803500222aec02481d9033a0bcc033810d00c619e41bf80d903b9019e01a83190e5617ec384818d0022003c26b80672b2a0772179c16922a23c1414a8f4c80a30c64019872303e6186c00d4033863213f4920872d061e0c54019831905e617ec27e872d04ee01dc00d86f3254900ce028831924820c3c01e84fd0e5a0584019825f063a0e841b8801a80a30c641879241007a13f4396805102c200cc18b809b1802006a18bc05109fa0c6439680890dce006a028c31905e617ec13b800f031a0c3c27e872d24820c5c1aa86d7246a054476081fd046e01440f4431780860c6417985fb04ee003c0c6830f088613f43969241264e129c2848ec1062b07f400d430fa4e613f418c872d0b6e49040c68277001e4d243b584750ed21d9418792350e6a010c2848129062a3b041b18317022647ba18bcabf05710c56044816122760fec9af8422861f13f418c872d0ed21dac93985b7248202dc187808929110c3e13b927309fa0c6439685b7269230541b4821525490bf631e84610dca0c3a0e6c2051905066e0e68691033507367d0868f1e39065e09d8d61042235a20bcc179032e08741088e0a832f56b470f4179ab56336a017c179039a00bc0cb897c858f2b745a8821d16b108a61148e431c4e08746704229858e08a42d242c79c3e088466e419f858e513a09fcbb5033e081409f4225843a2d4a092d3ad024a089410d8f2485e3099c5ca42a1828e13c403b429b807e18ea0eec49d0eb5052e08b856f087d02e60b483450172052c0ee898484af05a405b825704c6265c168907b0941095e0038376849f1ccc525418184ee1ccc0c042418cf23f420e7c48f290505060b483ab187e2e3c19195d8818b093c05d816904ee050455d8323018a060412140c5816e00d40b4814115760c8c197824f017609dc7f282410d7e123c095800f048602fc06284f1039d09060ce81f48283093c13b85ab20d24e2493086f90dee409425384a50281051e0a38382828305a41d58497049e02ec01a800f016e090412b81470282122401181cf890a054c0e742579d1a0ecc7bc424f82d22e042d580bb04ee03c4812876b0c95072602285af0391090604e83170485077e0b480b7033a2dac5a582ab16ad075617e82ff1369069630287ba832702dc003899704c6064c31a4139853604e411083af19d104e61508cc6805b2c94016824f1a9204e410f8d4b1a7618ac18e8cc104ae34f2016c221043a081c7d68ef502d200247ef802d00920c8c0ef402d844208747d682770ca63f040048fdf02d2081c77a81c90b5e0c8c7eb8f69052a3e1c0f081d5195e00b475b4139964a093c6a486850c16087c69d827702d200243298d4d1a8216741d28139039216bc1918d451a4e16fc0d282950d6a34bc8ea857703c21b2c40b83b118ad04e60b4804906460ea2051c13901460bd20fec37103fa03f41c88169073603c4120839101fa11f4146c09b002e1b9a0fec13d01fa0e44191837104ee097c00b800d269904f607e816906e20e6c1af8371073603f41c881691bb22cdc1558ba281fb0e440b482770012194c1b8839b062a0e9c178850501fa04f4146822106460a6a07ec39106e20c541d382f107360024351872b01f904f60b481fd06460ebc43e813c875f0ebc15682931e050ebe6e382951b7503f60b4805901fa3f7a178c315074e09dc329839106e218341cb839b001205a429f82f1085612cc26383f907f61bcc35187890af219cc02980fd1e9254147eb431586e209dc3298009001e19342bd857d062a0ebc1e0c26700b305a428280590d9e1b2c01789d685e314fc17843af84ee19341b880090b5e0e441e085d3075e3f7a1e0d3851916014a1d7c0091e9a082477c43a787220e9c1278d1a874f0dc41cd800902d20c8c6a68d2f052a349a150c2a11a4a0a4c69642a1855a0a8468e428d82d2081c110828c87230dc41cd8038870f14a41c482b516890dde0b480b7140a28244c58ffb09410a361468ef3070e36dc379857d0ca63b9c2d18377175a0a547f28ed086ef194c1bb8ee6870f0a343298ee70b460ab476a837783c2320c0f181d51dde3a9476283d70b821ef413685e486a70dc419fc74722950c5e0528c7a85db018c7a48f4b0d063cea175cc3f17a6086c5c742db822e15bc0e242cd8df2125c72682db1c0a0b3493642db9c0a393463a87911cad01b63a3831d064601b20c6c4fd0632063216ac1a703560072096c6a1089e04b2169c3db14f6117453742c58bda0d52161cff50f12)) (q (ReplayFast.packedGroup 6 0x10c01a839707360d8c1068131005a002401c86530c6e16d431385410f2a141402f80b88087014401fc03119c6006463a803f087e03d4715403f806656a401a403180de00c4021803f001a00640b48b6d16de01649258175111e063c17d82c1063613740e284f104ad0166702801918ea00cc70e827700b202ec1b48e5b20d218440af867f059901665b7803300b21a62037c03f006601bc18d81591c9101be0188043007e1d42021c277046e1a7495f8352807f0144018c00d006609dc007803501be00c41cb839b06c607f40378065007e108420f8645008603e4812926b03b901be01a800d04ee1a7495f86530782052a01fc16904ee01945c085bd08420c42018c035006609dc34c92bf028d00660668161003203f40b481f5003203f4018803f019a05840b480b702720b5a018c031019a05840378019007603f40b48277017e091c0958126819b05a400c80fd0b7a033407e8f1700663b5c18d824b1eed03360b4801901fa16f401980cd1cde39fc18d8ba6819b05a41548dc9006636e400c80fd0b7a0c6c1258de080df00640328019006201bc087814680df0064018803f01fa01bc1b880590ed2077a037c019007e03f40b4829d1701016613b83710ece080200cc03101fa00cc13b8237257e0064018823703ca00cc066806f00b20824778406f84ee00c495f82370d3a00fc07e816900de1882066c169006208dc13b92bf0d3a052c14a803f1ed201be1b88327229501660b48031046e09dc95f869d02960ab414a864d0af615e401f8033001e08243478db91da60dc4193819f29c6138c0294031806200cc68380591a3609240eb8cf480b300c407e8d2f02d233cc1548cd502c2338a01fc0fd006200cc13b800f02d200d402c8afd1a5e00fc679828705560a446a68ac10ed20c94986806f0b1e00e201fc059006a00fc0984059806a09dc01d80cd0d3a4afc14f86530296055c33e82f107760d8c02c4157819a00d413b92bf0066043c34c414b80663be47ef82091e99033606680650069033607e8421083e033407cc1691702060455d40cd883200d407e8277001e05a42d887430ed200e431c80cd01f20eac190814b04021b9c29393f10b1e2e520a5c10f074101960198ba300ca30720a3c03306c103f60b6803303b60d72062c033041a0312018c033015603f405d8031048504e60b49509269503f601880ab0066083207cc277261a055ca6240cd82d209dc0c185bd02ae4c32062c0bb048500c6055803f026202ec01a81e5006605a40f081d7018a03347788ef5176a3b2c7538bb70d1e16541298d671c3a04240b08db9055a0a4c77c8ed30d7a0c9409c80fd1dda1ac407c8031060625d209cc161001a05bc80a853f095903f613b83e5082210143dd8529001a1d94a7640cd8156075c01f813101fa3aac12e8d6d019a38aa098c2770c7600b207ec249040e075c1268d5f1c12033601a80b702120672062c0331e2e3b5c10380bb0486075c165406580662e8c5e7820e805b00cc0168f490616346a030c1cb0752081c196405fa4ba0afc07a8450806700cc1b4806504ee00cc01a800d019a1be493580fd0e26031402f813103ce0ca4191812f091e125c0fc822b0462003c0b1879d028e0b6c3b7806080cb0c74019800d01fa0c8c11581691eae00d41ba8343004e282a02fc277006600d400680cd0df213c493580fd0e2603142478323045608c40b481db03a6054c02f806505b613740b193ba826300cc062822b04664ccc09840c584ee00cc01a80cd001a49ac11580c5273903f613b8033006a033418e822b240a3fd437b80fd0c1104c6019832304561d2207ec277006600d4066831d001a1be4902870f045608c424784db0dee13c40a594ec81e31a4471540af82d231241c482b5168d01b60058130806702bc0198655015e0024036852a815f00cc066406d806603340368277001a4bdc1c7406d891e03c407e86ed0db61dac057924f098601b2057c09b015e18ba07ec03306e103c607880fd064607f4004874881fb123c00487690ed60bac03640f1891e0024195803306e20c8c2538769063a0ca4175817e815f50fc06e9248806700cc5988033027203f41898169068a0c8c0b580f1001202bc02c8df30ae20a4c7b640f1862603f419180f082d700cc01c832302d20e7c2de4157801e05aa07ec157001a03f20b5c38d09de0b120abc03302731db43b4885681fb00cc09c82770c6e080c07e4139806609dc31b83130df20d9207ec0330a7e123c19586190ce902be019827700121e54a6c4033801a00cc0ab852b006609dc1b193a1071d00ce019832302d203f411380ae81fb00cc1918169051a36941cd816a8067033418980cd006a0d8c191831d02d20e8407e803302721a8c35485750f3500ce01986d2819b0334115837104ee0334115832b0612452a0e2d24b2409059e2a182f8819b0c8c0b4801b803603320a5c54f02c6059c11982bd0295060e0b482770b7a53145c041419e3a3b6c791413d867a04f430c800f0282063423a41418e8e07fa09ec0b700e504c6993819481a718642ed4095805a0c02033c21d1a89018e798821d1a8100f67c582b31bad00ce13b92bf0392518200dc0d31575003627e8169063200cc006872b20fe05ec0f28b80801b00cc18c800d007a018c044801b02d209dc1b8829f0ed21d941a3907500a6) (ReplayFast.packedGroup 6 0xbe201ac15702ce01b4320401781f2150c598802e8017005c005402f80c202940d6400b805e002c02f803481271d1c121406180c203e2017c02f001602bc01a40618b3e02940cb402f966200ba02fc05f00c2056403f406182724ea202fc09d02723d22017c00b00c200d2005c035001600bc0a38307037215ec0c280fc805f002c369813b001610841138b31083e16d495f8399034e00d433e82ef01321414017805f047e063427e872d059207f202fc421083e4afc177840f0b6a024c31c81310cfa02640d3805f09be147c19885ef02ca2c8417140938e7e1854098805e805f00d411185fd10ad002e6c0822706fa0dcc0d38035001609dc0e18095005e09a40498da91331024e04980b106b205a2049c99b0506475c31c8093132d0a0e069822884d300bc01a8da9132500be04a86270016070c113827706fa0dcc0d3803504520cd4199903b0c32024c4a28269005e2572134c2290c46123c29f852904d22bf410e81ac8503084476340ff8a521d8c07f416582ca1e6c0aa85d084ef1d1c4318035012a192431e854300a608a4136826997a22f4c33a41418e9a0b0a004c0090281099e004850c84bb002430b425780120b1a0cdc0090335094600482fc849f0024965424b80120e52123c00905a903ae00480ea848b00241b740b3801202ca05ec009017900960048024848700248a2423780121b12119c009090501d6004807481030024040423180120a0a068c00901a1041e00481068457002433d422980123312113c00928e5088e0048ce68437002414742198012091210ac00919f5084e00482f6841f0024296420d80120a5a0c8c0090321082e00490bc84130024a38420780124c4a100c00926fd07fe004929a838f00240e341fd80120ffa0fac0091d61077e004877283bb00247cf41db80123c6a0ecc0091c79074e004877683a300243ba41cf80123e8a0e6c0091e45072e0048fa6838b00247d7401d801200720dbc00917ed06b60048c0a833300246ef41978012301a0c9c0091f41063e0048f1e830f0024792418380123c720c0c00918a905fe0048e1e82fb0024638417b801232220bcc0091af505be004834082db002476c416b801235520b4c0091a75058e0048fa482c300247d4415f80123ec2039c0091afd002e0048035012a18ec005825100e5056610d806482af0024039414b801239120a3c009074504fe09f81cd192504fe109821f18ed02560048095006904f600483bc827700241fe80348273087c224413180122e4a093c0090a86121c09386dd0ee5049e004848707024512092c3f92949048e0048e3e824300240e38419003903f600482808057002401540f980c206a206dc0091d1102960048e690da2029431185430e8e0e241118afd0725033606680db07aa32141028c9481bf033406d83d31e86081477840db9e62081477440cd9e76081477640c58012025409083fc814f0024653409d80123c9a03fc0091d2501f6142807e80df0f442db406580123eb2014c009000e1d342a78065005201bc05380c500fa06440e886190a7619d203ec009000e0194014806f014e031403e80db019a34d404e862d04d649a432840db8012001c6868f21016249a44bb862d0ca10336058926904d103163a68009038e091406280e107ba04ec25b8196818b11c41b6853b088d029e032800706b2282a04ec007141501f6934903a80df00242a7874d00ca00a404884f70daa14ec93484b900be01bc03e8b3101d501f6004854f0e9a0194014809100de026c31784f70daa14ec93484b900be001c598807d024a4e7c33a407d8246249a037c00909ee1b5429d9269097205f402fc0090df6037c369867d008a009404e819f100601f409f4029801201bc0ce802900be1b4c0cc402980de0674014874d0a9e108404e80c480df0674032806f001205e40048171207602ca037c009033a08a40ce95a9014e0284003874d00de4edc02a895680df0674037870f0e221572053c74d014e18a43c340a78e1e1c44004819d00de1574114406580ca1d342a780a7033a00a4aad80c58cfa017e02f8b31007d029e032819d0a9e150c00482c7001205e42cf822880df00240d381ab014d0196004874d09ee14f48fa938b083200240ff853d271601bc2d891f5000e01d4062849307ea0194105912b09160f7457f818915b10316004853d2716153c2cf8cc4817718a42e78186816f002419c9269016e120435780b98c560b8205bc00900de0674ad982191c8902be004933a80df002430d933b0012186c7384065827a073a030c0091985017e0ce836080b70024a3b405980123902028c15300b605ea021c00907f900fe004819d069900e62e986ac8067174c35540318dd206b2013c00906990066004837f0671003604a8009801a00241b48009006a00644cb8169131618d436381928033002401a80b7000e28140038009006a009c1b48634801300c41b8874702d209dc2a1801900664afc20787690012036c19280af20ae0e1c6234009803200cc20f803106e21da413b92bf0012031c2a1874702d21cd40c0824f0ec2415a019c01900620dc43a3827722961a74032402d84ce053200cc0c5001200c41b882770ca62ab43a38019006600b40db8b1b042a04c431b8039064a1d7c5b38118807300cc03081688063005c004c019006609dc0078031007e))) (q (q (ReplayFast.packedGroup 6 0x7942658005176a50642228133006a09d41028295036d00d6290851f177e2f041e9827c805f150c0a38035005e150c20c80e8806b00bc01a80bd006a017c01f402f805e00d602f80450da6082c01a40458452011411b81a70386010c20c841f0c7a049c0468585026612341f740638cc256a202fc0930c92017c01ac543006a1d1c0ef405f8126018c20f813300be043c08980cd96620236066805c80c7018c2fa809300c616a40be808d024e4afa046c0bd0125018e0498063083e023205bcc7f07a60f6463e40b39dd63b941ea8c80811b017c031810f00ba044c033820507de04cc049808d016602dc1ea8b311dd502de5988ee48167043c02e820504b10236087805d040a044c1f78133011a0f4c1ec8b3118f902360878113166231fa033c3ef0266019c04680f5191d02361e983d91919019e1f781cd0265018e031802f8a8600bc049406380c60234031847b016e024a031c1330dde02243dd805d00ce018c1eb80b2839b3ccc64883d51e59019e7a1806702c102ce64a821d18ad017e0e680b303a6017a0e6c6990167022405981cd0166076420f813300ba106406641d98166107c05981cd03b216a40598361034e4afc2fa812683b302cc20c83ee816702cc0b841d38dde150c3a381d30c364d5c918864125ee0c7a059c0b30a860764ad482570b3d01862a180610b3e08a20ecc243053601741128ade839b026c36841c99f960f5c7df41819fae32bc1eb8fc082fb069c0d580f882f7089c2298202827349a40294125a6a20a1a073c0e70339029604a805c80ff01fc0528124826f13ec0994081840e020205dc0bb195104b67158e510d26395a078ce5101e2396a042c28b06b207c203ec08500f9046e0be8064820f318c6c283d71b1903d679583d71e6502de08c86610451029e23d8132812f07dc003825480bb0174053841f016e025c01540e38412001c4de40bd966203e204bc0a700ba106405b801904ce025c2fa85c3026603d409b409784ce02dc053809709e613d49ee4097a202025a05bc097014e04e40834097814e017414380b7017a025c33e80da816f029c20c805c814f029c143826b013902c628b82430691029e032805d0162046c0bd8019055a066c2e180c70182029c2d69527083a038c09681c9016d04b6032819b055a170c316824702861bac35b8181025a09b40c140a7816205ec053813282f7046c0bd4181890e452a0bdcff30055046e0588033014e041e96b813281631204083405d801a08a4058805d0236041c058411b823602c40e681190c561aba08dc0b10cc20464353810788fe00aa07ac1630d160712058c28701ea041c0bd8181023609d413c80b100ca07f40e6c4130d4e11e4119813282fb0aa40e6868f039501660be805907ae07620c7c17b03b6063a08dc17b0442060202ac11b00aa0a1a157c513050d045e08b856f050d0ab615686910d060732156c1830d0a073a0edc3d703b50aae09181d907a6016209cc13904650aa63428681031d099e1f7826702650a86113844f08a604cc81b8202853f0f14099429d8bbe04ca13fc4f30265085e879813280af015c02080808373084c003898e836306c40dc86ac8383085c38d85b1223209fc8d040198382065a005c00b003100a60058028807f002c01f429780161de20eac00b03a90a5600582d2825b002c096429380160bd2131c00b04c50a46005873c851f002c360428d80160b42145c00b0c6909560058254850f002c21f42838016132213bc00b07b909a600592008487002c38b419d8016067211fc00b11c1089e00589ae8447002c53d421380162802104c00b14f1080e00589b083fb002c4d941f18016262a0e8c00b1409065e0058a0681db002c4f640c580160dfa05dcfb307aa3eda05cc50303d900e61048fd2806700e431c841f0066149c28d85210a2a19d411440398072003205bc5d3003900e605b801d082a00e205bc415018a1ab205ac247083e01d2019c1d1016a00cc005865303ba1c5c818403383a202d40198196816b074406d81d10b66104c01980b7017253342f780b5045102e605c8228816f194c0e8841b0b66104c01980b70f760c3430185190c721abc11480bb277d02de32981d10836102c2d984130066002c934830d034e02dc16486df0aba03b40ce87c4816f069c05b85ef088502de0058649061a484428c851f04520cdc1718c17016d0746019800c832f080c205852b083640c41c481f1032d03ae25486fc8067107c20a80eb0b7616b4019801c81d7107c07584150d6217bc05a804281d7074407581dd891e00143dd40eb883e03aa0e8c00b083e103420e85290e2e194c175408b811604ca0dcc6310c6506b61f78132833308a4006903b015d0616288852303a105a6047813282b30564003899682cf40dc099416588ee04ca0acc00b1411055e7f9813282a70fe492d8132828f1d1c0e84145801e084a09dc153028904ce005813282731a9c0534137830605ec1ea81da8263002c4d78457136504960928198814b029403f4125856a057a051c00b014503f67b182991bd503d604e80f502d1029e0ee80a707aa058a01ec03d054e04da052c2b1055e37ca03fcea300fe0acc6d640a3833a052a04ac00b014501b6092902928fd00d6057800b006a1c5c2dc8229001a034c30c85430ec619d4030c2d9032d00d60ab80350a7e) (ReplayFast.packedGroup 6 0x7fc5b78b6d258e061410a85c301d103c6078828b025a394471580550d1639742e1811d02823814ab48e4d083e01a409f41419c5601540f2823b027f1ee408a411d8cfe394422e93410b5216b408e8e5a8247007420f81c681b71f3c0d94063800e0a4a02ac06301b60154ad4813f011619c40a08205024603cc0b541419c2a03cc6a8413fa6fa017202acb310cc2015206dc06302e21a6404d8629258e04e4044801880c7018c091821f040a08747278e151662337a031c02700c605c434c809b01b600cc00c8629258d036e06d821f0556079402e40db9646392c0f283d518e5018e06d806300a9036e013841f01b60aac102813f1662384a09fc3d31662385a06dc1e518ea0f54726402781b6009a09dc285004504e61b386ab003104d60b2821682330fe408c411d8c4e18b408e413389ee3fe2093c10d055e00ba08fc0c902290476064842c80c3018414f80a282330a7c2224115823e0a1a089c11d050d029e05382868117022c14340c981920a1a063c0c7050d04462408286821f11fc143410d88d20a1a085c10d050d04260898286820b04141434101822a0a1a07fc111050d020e041828680f301e414340d981b20a1a060c0c1050d03e6087828681af035c14340f582120a1a076c4d10b9903a60be84ba81cb00140cc4085800a0212070c13f00b9034e103814081a3001406940cf800a0db205fc00506b5029600280a4812b001404a40bd800a1c0a058c0050cad02b600285c481570f441df40a387e604ca04cc3ed0265025e1da813281270edc099408f87c204ca044c603026501f62ff813280e717d409940718be204ca034c3e70265018627c813280a7003c1aa4051869e0172027c1c91959011600281a88053005ca1840158cf20712009c6050265001e0149269000e01a4022400780a2098c0228089009e00a4003823f02b201840298013061a06ec05682e9254a06c403980bf0029014602284810051005600a813a808b001c022842f04ee0142030c2630a620114043828d2b8e0182034c029000e098c11f8531008a082ca68828b010e0a34910870723da22bc099884b23b23f9c25040618cc63b7a028c19d27f900a60148018808b00a400c804502660b940dc4045808a00a400392692b5e088a022c04500520a3402884e909ca0564a688a3280a3001c02881d080bf022414340518a6201141468029000e155c42787b7032e06e4a68805300260144027806901120a1c22d956a80a301841868007047e53440dd80ad00e60524278848f061a02b40dd866d0a9e06d4231807100a20d5495283cb011201f402f93af080101ce1458159094247242b04061800a1872029c159000e0a3c2b984a1028a0a2a022c04500a606e202fc1bb00fa07e40e3405380521dec02980c504c60dec272805f000a119c3328287033a116c723405f84c64644145404580521dec09c4029808a4d44039805f008a024c0998061018a00a4115809680c3056433f84b906a2001c0768099051a023c02780a30a7a0182051c159051610f431f4099800e08fc0e0809788ee0b7c0038269050e19fc0dc80e104ee197c22b85628127011427b807302b20a1c2b68045266206e2039c05f008a02440628091010e0a3481088ad10561ed443b8073026614ec23b9351050e10dca6f81b880e74d441e88091051a197433f8007050e0a0c22e846b0d3606e43138465034657a47da405f808a017c9a884eb000e41bc9988413082a038413b8d8f198201cc0c48d4f09520cfc6c987550515017e02f80450a72001c8db82ef01da024c00285c50c95024e09985510cfe0a2c09a83570122056493685df0f2d021e1bd828c80c319fc80693e501c209dc12a86791b21017e7f9804584c601142738531000e017c2258555108e212441f887700c20224234847b009e06e409980c90cbe109c11a82ff0c4e1c64076406184c60a1c0308535000a0a2a030c0070cfe0a0c13184e70a62112c2aa88450bd61c140d48061033a098c003828b0ae6028c67180d101da06240a48f83052d018614384e70a6215544248877109e1edc423883f0cfe001c0559335020206a4067827700d20a2c0158ff7053a3a0202fc263008a017c143819d0fad017e38284e70e2a001c11f8089009e032408c8851108e20fc02f84270e3e1c7409985d723b213ec237808704d203942e283b880bf0bec17f93c3037603b2027c00501250116022805f009e0a2a02fc0050455013e02f804f02b2098c0228753019e001c11f83190112024c0a793c303761d3407691790942123c130853f0266127c421882505ce0adc0dc405f809e01140ac870b000e08fc131808900be0a2c04980c900c2046429f8417052e1c648bc80ec8127001c042805c80c3022418c8531000e032408c844b08d211ec2ac81b90266210c32f82bb07862094219850700c203b40dd8719082607cc2eb854480c314c42ac8847104613941ab917902160994250405f863213f42a1820e809f0674003867f050638aa022c28d000e098c81088af10962a7414385310aa604cc11f91d91fce0a5a01fc19b00c900ee34886831e2500d6027802f82320a1a00bc09700a50016049802f002e0a6c1218061166200bc01d805f050e150c0be864901f2193c20c841f081e079414d81e10162001431780992ab6094407f874102b2014c13c8cee800b)) (q (ReplayFast.packedGroup 6 0x81405940c3966218a435540b78192030404581ad083e04e43148042815f14ec04d409d813a0584349816281430aac0454099826e022c04c409b83a211640a9807280d701ac21640978002097a04ac44f08b209c4104408f83de3d0a03fc00d019e02ba009c54d0be61314009924d079e10d203dc0d1045101c61e680d9088901ae00081908007000c56787aa80c31abc04a40539f763ca43458fb6809b022c01740398b6616b409c40318cbe084a00fd2df02b100760008230803719fc0c8801d023603fc5694009803e0024349868b039500460e8844d0425002e6138bd30d163112000c04d034e01840008413082a002c008801b01ce029c02f806f0432494490e815100d5006e00881bb00160c64065833b034205d2008c00b0632000420a84130b761cac2f981a50432003e1c68010801700042258061037601141458063075a0564363800b0032003c0af834b03a2139c98a8845108e17ac84d9421012e419a007c00b0376011404786f880170004030811101ce000420a80cb0f71000603081bb008a018c03d80010016003c00d86b1037601ec022800b03c60a2c03181590d8e01c2007c1bb008a0a2c031800b02b21b1c000807b001e022400c8fd31fbe1a447a6400f837605a4000807b00c616ec02680fb008a028c26b86b1051601fc00c400b80f616ec02680fb001605a400980e909ae028a005c1bb06320004007807b0b76013402280ab0a7e4494029858901aa08b4064803929a21804018800a80730a2c00c845d0071014e2dd838d00a5000603d80610376018c2dd804d008a069c11d85e10bee0004055801b06321534838401b80320a2c0ac86c702be3f4c1a5845903a10006145816901360564363801b1966353400087210005026e2a680e880f716ec02680fb037601140ee81a700f608ec04d86f90156069408194bd063205a405186bb006a134491284b52061026e03d85f70bc216ec04786d7031a014a047c4a9012e006403081bb00c601140ac880324d61bc42ef808f01fa00aa03dc1bb008a01ec83486f9070a200c047853f00c216ec02680fb03ba026c92a80a120ca00d407380c88143145c07380c90851026e0d3809b0192030c073811c8137069c2f180a1016d023e030805f01ce032a03dc1bb00c201342dd81a7063201ec055806f0a7e1b5c92880d501921644073956680f706ec18c85bb009a03ec02281dd012e05a400994bd01461aec268836b244a053409485690f3604e4281803480c316ec02680fb037601140ee854b24d214ec092807b06320244075809702d2059c0b2801300c2028c079809b09ae05340478129297a03b435d9031027103ae29d85bb009a03ec075855e81ab003c06a842881d716ec02680ab0376011403d8413082a0c641c684310022086203dd2690032049429d854b0376011414580630b76013407d81dd02b21b1c0ab80ab0bbe03c420a840500f6449484f815501d63f6a03dc5bb009a01142a580fb03ba069c93083850a5212742a5807b20ca03ba078d2690032049422e85bb009a02ac07d804503ba03c4834880324d64d046f2819305323d7a078c56724d20064092845d0a9644947e4815501d74b149a040d587f6014a038c0711f15032e0dd806300be0114145802d069609bc0bf408f8e5e023c26e40b7825e008a050c219014200d2059c1ad016e02ca04ac39d0031001e00382a080e7001c0bd4071800e075201fc007052100ee00380d48007001c001402d800e07c200fc00903261a240e7401b9a9a32cc07b8fd2801f001c0228c4100320a2c149800f24d617cc01f834b03e1003e0038c410032011400d801f0c4a10b4007829300b6032c064803f012a08b40b7803b1caa0a9c1528de9025600b201dc1e104e6019a007c0070b0a003c2c184c500e6006c2168c4100320114149828b00b6056436380c908ba3f4a00dcc410032011400d85c30076016c0c880c904e601c201dc01b0b8616140078583098a310400c81e30076001c0ea8292803704e40038c4100320a4c022828b003603ac2e5807f8e5201fa075c28b0032183c03fc1590d8e00e47ed868d1fbd006e00380450526161403f8fe500350256003804500b60a2c1498191007e032413980eb06f1016e145809500b503ae3aa82b11cf101c600380eb008a0a2c1498c41003204e407880710b8e0d2c22e91bb28f2089a075c007008a0a2c1498c41003249ac0ac86c706f23ce40c385c70b860d2c096401b8b0a15e410680eb003500ee7be803b023d04b6003801908be04c47548202823f3dfc786411d9cda135207dc13709e202aa079c4d902b6028a078c2ad00c901061fc91a90bba109402080aa81d3004c11e409b81ce09fc91280a280fb16d4068822e80ab1a642e98170808f0154023809b01d2006403e80f081d3026c02380130259026e02391b91ca2026c00c8459000e080c1388e2a81b70d641a78202813701542f094a7008f0474074801900aa026c70280470bc2396a04dce2b1ca2079463a80fb023d011e3138247023a03a400c80890bde01543238e2b029639440d7801d0322011c72683d518ea079c71d824f0546001c06d404781362dbc5b68e51008e02ac29f80c9081a03ec0798c751ab6305c02b411d81d203c402ac0551c5503c600c85e10d6103a672880f101d2395c34680ad1cb503a607880ad01e2) (q (ReplayFast.packedGroup 6 0x64139803b07d235b2000c0010006001405685430192007412e4003800e0004088810d0052001c00180010222006408680a70012002c00d841300be0162005c0090002043414581210356153c0038003005a0d3c06481910e9a07e40058117097a07b2005c00100f2020c24e8023092a1d7a004c007000600040888019014e007c38581a70a9e001c0018001014e017c7608319047a05dc27e807702ea0544037861b00920b742c8814d00461d3408b8b03013e1d7a003c009000e000405381110032002c0df85df02b2042403a8003020200740dd8045001a17dc2a695e2801b0a2c031800f001a063a007c0190d1e0602005c0070012000400e810b0202000c088810d014e002c022828b0376018c006c34b0059002e0c78179001609340b6400b803208bc08d91af04a607d2003c001021e029c0888019000604040858009003a04840f9810d03da46bc0848191015a002c313844b0032001c083825b1961002e2ef831902b10026000810902220392001c001021a044400186270032175c087844b014e02b4145800700124c2442488770d2a197c01f400984e20742003c28b0d3e21ec425930904c5000e00180c9032206ec0008111021a000c06482190a020644003801d0c1a043c05380450012412c0c881e500c6086428081e3245600ac01e8017298e086c7c440098516018c2d7815926821b1c84681e30019001e0008003003a0324306810d0222029c022828b000e16bc0f182190a020024031800b02b24d04363908d001b126c00b8fe080170004001810d022201242f9944d0a02078c2d781a72456003c00b819f182a053462281fb02a2004a004c0030376001e00180c90321000e2eb80010222006408680a7021e112c002828b04da18b434f887110f62094425930901c6036c1e1865f086613fc4394001800e00440068015000614ec2b280090b66009433c80bf0cde2ea4036800101ea07b2001c0150022001c006801900ea000c01382ed0072002c01080610836102c03d947f00e246ec06b800109b2132c1e581c7182e015c9a0808100964872013c00d002200540038075000601fc33c8b1d176201ac000806d088215fc20d866f175207ac0f685cb008205cc2478036802b00440018015010e017c05d4025801a004400a8019010e014a010c019002e3d2c04a8fd0802b0314008c00d000e005403585dd0022034a00ac00d000e0392006c007002a08a4006805f0cc200ba00ac5e100d5004600380e500d6009400a807d0022018402f80b9005d0046003806b002a01f403a85dd0bee118c02f858d002249d42a7802f022a1104281815d03d10056003806b0bba17dc00a828b00ea000c0e38001152e09ec01385c3002207940de857f07f201c40108126804f000400c808f013a06ec031834b03a21164776804f0492075c75a4025800e039403585dd0bee006403a80031ff2024426081590bbe00940e38001060a2a5c68a802704f500960018019012205642ef8ff90982001c29d80e500d60094321840b07f2009e008808f1f96113c01f4025800e01d403585dd0bee08e2010c2890049005600280ad00d5002610c80a900d5000e003800900d6009c20d813500061d340018007001201ac01085dd0bee01d413d40038012009c000802102a6001c03585e1003202b41458017002a352c7e88ea100e60d2c00140278042054c004800700d6178400c85dd0bee01d454b815704f6005c013824104e201ca013c02102a60024003806b0bc2005c7a540218012001c03585e10bba01d4010811907f20a7c06c80d7026e022c04c80a30002048c049841b0b8649d45d486430101008600480070022022c0d6800115a6048a008c021059e170c06e95f7012e10b2004c009000e00cc21682290cc20132004c0050516001c00c826d0022009c01a800902a60d3c0188d171e7e0844122807d1d8d00d60038011004e02f4afb80cf0c2604640e380d70329009e0038219027218ac0264011803209b4002828b0c5a004421685e304324d0c09e8065179201a401a862b03160d3c0574011803209b4002828b0b5202c40688153038e079402e805100620a04125400781920014145805b000e022400880f900cd0046003805b0192001414580190c5a09b40138f350162054c00840278192001c0b38019004e016c04d80b100a9009e002828b01160142008c26d000a0a2c0c18f37069e00c2003c0071ca2001c02d80c9000a0a2c06080f9020a0144008801900660334356862904010046002828b0c5a09b479a80b128fe00c479b400780b60324002828b0182001c07c810500a2004400c844f042651fc31480b100850046002828b00a249a40198011251e18a4046400780b603240038085022607940134085a4d20324002828b0182031c33880a500a208fc00880d90275001e06480050516006422c80070ce201742b380da800f0064227845901920014145862d00b6044c003834f00ca02c4210947f0aca038a003c01908b2001c0e89017268d019e033805c800f006422c800703a251fc058919280cf0144042405b8192028400c826d000a0a2c31680b70182031c0598067083a02d420f812300b63cf479a85bb0bbe0f64055815901c201e40a140678192030403380b3966218a409c40a1819200cc06080c300cf019c07c80b701be0282033c05d00ce) (ReplayFast.packedGroup 1 0x800302650006001800101ce011a001c005000600041f4803b1ab500162338001003209cc71580038002039c93484650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30857 : (runProg 6 (evenMask 217) (s30857,get4 s30857 0) p30857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h23 h27 h64 h76 h78 h79 h84 h87 h88 h93 h102 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z5270 u15 15) u79 79),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z6590,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2672 84),(R Z7303 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u76 Z178 76),Z3842,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u27 Z1258 27),Z5774,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u102 Z2091 102),Z6813,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2841,Z7434,Z2841,Z2841⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4242 u15 15) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1420 27),(R Z6108 u16 16),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2300 45),Z6967,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z7639 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4898,Z618,Z618⟩,⟨Z1625,Z6326,Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z7147,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z7759,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R (R Z5294 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u102 Z1989 102),Z6664,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2725 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5854,Z1317,Z1317⟩,⟨Z2180,Z6849,Z2180,Z2180⟩,⟨Z2867,(R (R Z7487 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z411 1),Z4584,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1496 93),Z6160,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6987,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),(R Z7656 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1676 u88 88) u128 128),Z6386,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),Z7189,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z7782,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R (R Z5310 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6702,Z2041,Z2041⟩,⟨(R u102 Z2770 102),(R Z7365 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4156 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1337,(R Z5984 u88 88),Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7571 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z489 76),Z4723,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1517 93),Z6222,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2361 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R Z7680 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u84 Z923 84),(R Z5176 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1784,(R Z6470 u88 88),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7231 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,(R (R Z7829 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1164 23),Z5643,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2072 u38 38),Z6740,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u23 Z2805 23),(R (R Z7410 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4214 u15 15) u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1355,Z6042,Z1355,Z1355⟩,⟨(R u43 Z2244 43),(R Z6928 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2983,(R (R Z7611 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4780 u15 15) u79 79),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1547 93),(R Z6278 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2483,(R Z7095 u88 88),Z2483,Z2483⟩,⟨(R Z3184 u64 64),Z7723,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5216 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1866,Z6534,Z1866,Z1866⟩,⟨Z2649,(R (R Z7271 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3540,(R (R Z7852 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z5274 u15 15) u79 79),Z1099,Z1099⟩,⟨(R u102 Z1973 102),(R (R Z6599 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2681,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3859,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1299 93),Z5779,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2100,(R Z6820 u88 88),Z2100,Z2100⟩,⟨Z2847,Z7449,Z2847,Z2847⟩⟩,⟨⟨Z384,(R (R Z4249 u15 15) u79 79),Z384,Z384⟩,⟨(R u76 Z1451 76),Z6120,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2310 45),(R Z6971 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),(R Z7644 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z688,(R (R (R Z5060 u15 15) u78 78) u79 79),Z688,Z688⟩,⟨(R Z1646 u16 16),Z6338,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2515 113),Z7161,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3260 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R (R Z5298 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u102 Z1993 102),Z6674,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2736,(R (R Z7340 u16 16) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1321,Z5865,Z1321,Z1321⟩,⟨Z2201,(R (R Z6862 u64 64) u128 128),Z2201,Z2201⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7503 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1500 93),(R Z6170 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2328 109),Z6992,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6398 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z7198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R (R Z7790 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1149 23),Z5495,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2048,(R (R Z6712 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u102 Z2774 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4176 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1342,Z6006,Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z6907,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,(R Z7576 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u76 Z501 76),(R Z4758 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1531,(R Z6234 u16 16),Z1531,Z1531⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z934,(R Z5181 u78 78),Z934,Z934⟩,⟨(R u107 Z1819 107),(R Z6480 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7835,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u23 Z1203 23),Z5648,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2079 102),Z6760,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2818,Z7414,Z2818,Z2818⟩⟩,⟨⟨Z354,(R (R Z4220 u15 15) u79 79),Z354,Z354⟩,⟨Z1359,(R Z6054 u88 88),Z1359,Z1359⟩,⟨(R u43 Z2250 43),Z6935,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2987,(R (R Z7617 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z606 76),Z4806,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1554 93),(R Z6286 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2490 49),(R Z7109 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R (R Z7729 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5220 u15 15) u79 79),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1882,Z6554,Z1882,Z1882⟩,⟨(R Z2653 u20 20),Z7285,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5279 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u102 Z1980 102),(R (R Z6626 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R u49 Z2688 49),(R Z7323 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1309,Z5786,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6824 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,Z7459,Z2856,Z2856⟩⟩,⟨⟨Z392,Z4432,Z392,Z392⟩,⟨(R u76 Z1455 76),Z6128,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R Z6976 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7648 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5067 u15 15) u78 78) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6352,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3321,Z7772,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5302 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2006,Z6682,Z2006,Z2006⟩,⟨(R Z2757 u38 38),(R Z7351 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨Z1325,Z5871,Z1325,Z1325⟩,⟨Z2205,(R (R Z6882 u64 64) u128 128),Z2205,Z2205⟩,⟨(R (R Z2892 u88 88) u128 128),Z7534,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨(R u93 Z1505 93),(R Z6188 u88 88),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2333 45),Z7002,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3103 u128 128),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R Z5152 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1755,Z6424,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7215 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,(R (R Z7796 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u23 Z1153 23),Z5611,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2056,(R Z6719 u88 88),Z2056,Z2056⟩,⟨Z2778,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4193 u15 15) u79 79),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1346,Z6018,Z1346,Z1346⟩,⟨(R u107 Z2235 107),Z6913,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2968,Z7584,Z2968,Z2968⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4767 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1535,(R (R Z6246 u16 16) u88 88),Z1535,Z1535⟩,⟨Z2435,(R Z7055 u16 16),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7695,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z972 84),(R Z5187 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R (R Z7841 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3826,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u23 Z1210 23),Z5755,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2083,(R Z6770 u16 16),Z2083,Z2083⟩,⟨Z2830,(R Z7423 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z360,(R (R Z4233 u15 15) u79 79),Z360,Z360⟩,⟨(R u27 Z1381 27),Z6070,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6944,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2991,(R (R Z7626 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z610 76),Z4859,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1571 u78 78),Z6294,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2499 49),Z7124,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),Z7741,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5240 u15 15) u79 79),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1887,(R (R Z6568 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2662,(R (R Z7291 u64 64) u128 128),Z2662,Z2662⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R (R Z5283 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u102 Z1985 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1313,Z5811,Z1313,Z1313⟩,⟨Z2175,Z6834,Z2175,Z2175⟩,⟨Z2863,(R (R Z7478 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R Z402 u88 88),Z4464,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6138,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2320 109),(R Z6980 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3073 u64 64),(R Z7652 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z821 76),(R (R (R Z5071 u15 15) u78 78) u79 79),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1657,Z6366,Z1657,Z1657⟩,⟨(R u49 Z2525 49),(R Z7177 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3326,Z7776,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R (R Z5306 u15 15) u79 79),Z1139,Z1139⟩,⟨Z2021,Z6694,Z2021,Z2021⟩,⟨(R u102 Z2763 102),(R Z7356 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z3984 u15 15) u79 79),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1333,(R Z5968 u16 16),Z1333,Z1333⟩,⟨(R u43 Z2214 43),(R Z6889 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4708,Z478,Z478⟩,⟨(R u93 Z1513 93),Z6208,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2356 109),Z7007,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3111 45),(R Z7676 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z908,(R Z5160 u78 78),Z908,Z908⟩,⟨Z1772,(R Z6458 u88 88),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R (R Z7814 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1157 23),Z5636,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2066,(R Z6732 u16 16),Z2066,Z2066⟩,⟨Z2787,(R Z7392 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z333,(R (R Z4201 u15 15) u79 79),Z333,Z333⟩,⟨Z1351,Z6030,Z1351,Z1351⟩,⟨(R u107 Z2239 107),(R Z6919 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2976,Z7600,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4775 u15 15) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1539,(R Z6258 u16 16),Z1539,Z1539⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7065 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7712,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5209 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,Z6518,Z1856,Z1856⟩,⟨Z2633,Z7257,Z2633,Z2633⟩,⟨Z3521,(R (R Z7847 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3830,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1217,Z5769,Z1217,Z1217⟩,⟨(R u102 Z2087 102),Z6807,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2837 u87 87),(R Z7430 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z369,(R (R Z4237 u15 15) u79 79),Z369,Z369⟩,⟨(R u27 Z1385 27),Z6094,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2276 107),Z6960,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2995,(R (R Z7632 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z614 76),Z4894,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u23 Z1581 23),Z6310,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),Z7139,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5244 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6582,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u84 Z2667 84),(R Z7296 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R (R Z5271 u15 15) u79 79),Z1096,Z1096⟩,⟨(R u109 Z1936 109),Z6594,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2673 84),(R Z7305 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z179 84),Z3849,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1279 u29 29),Z5775,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2093,Z6814,Z2093,Z2093⟩,⟨Z2843,Z7440,Z2843,Z2843⟩⟩,⟨⟨Z380,(R (R Z4244 u15 15) u79 79),Z380,Z380⟩,⟨Z1426,Z6110,Z1426,Z1426⟩,⟨(R u45 Z2301 45),Z6968,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3005 43),(R Z7641 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4899,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1627,Z6330,Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),Z7763,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5295 u15 15) u79 79),Z1112,Z1112⟩,⟨(R u102 Z1990 102),Z6666,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2726 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,Z5855,Z1318,Z1318⟩,⟨Z2195,Z6850,Z2195,Z2195⟩,⟨Z2869,(R (R Z7488 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z414 1),Z4616,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),Z6162,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z7657 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1677 u88 88) u128 128),Z6390,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2530 49),(R Z7190 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z7784,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z5311 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,(R (R Z6706 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2771,(R Z7366 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z283 102),(R Z4166 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1338,Z5988,Z1338,Z1338⟩,⟨(R u107 Z2227 107),Z6904,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z7573 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z495,Z4724,Z495,Z495⟩,⟨(R u93 Z1518 93),Z6226,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u84 Z924 84),(R Z5177 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u43 Z1789 43),(R Z6474 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z7233 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z7831 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1166 23),Z5644,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u102 Z2076 102),(R (R Z6747 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u23 Z2807 23),(R Z7411 u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4216 u15 15) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1356,Z6044,Z1356,Z1356⟩,⟨(R u43 Z2245 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2984,Z7612,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4781 u15 15) u79 79),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1549 93),(R Z6280 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2484 u128 128),Z7098,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3189,(R (R Z7726 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z5217 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1875,Z6536,Z1875,Z1875⟩,⟨(R Z2650 u20 20),Z7274,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R (R Z5275 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u102 Z1975 102),(R (R Z6600 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2682 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3860,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1304 u91 91),Z5783,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6821 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,Z7451,Z2850,Z2850⟩⟩,⟨⟨Z386,(R (R Z4250 u15 15) u79 79),Z386,Z386⟩,⟨Z1452,(R Z6122 u88 88),Z1452,Z1452⟩,⟨(R u45 Z2311 45),(R Z6972 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R Z7645 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5063 u15 15) u78 78) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1647 u64 64),Z6342,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3261 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R (R Z5299 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u102 Z1994 102),Z6676,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2745,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨Z2202,(R (R Z6868 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z2889 u88 88),(R (R (R Z7511 u64 64) u88 88) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1501 93),Z6174,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2329,Z6997,Z2329,Z2329⟩,⟨(R Z3100 u128 128),(R Z7667 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6400 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1150 23),Z5499,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2049,Z6713,Z2049,Z2049⟩,⟨Z2775,(R Z7379 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u102 Z292 102),(R Z4180 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1343,Z6010,Z1343,Z1343⟩,⟨(R u107 Z2232 107),Z6908,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2962,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z505,(R Z4763 u78 78),Z505,Z505⟩,⟨Z1532,(R Z6236 u16 16),Z1532,Z1532⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z936,(R Z5183 u78 78),Z936,Z936⟩,⟨(R u107 Z1827 107),(R Z6482 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),Z7238,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R (R Z7836 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z148,Z3816,Z148,Z148⟩,⟨(R u23 Z1204 23),Z5649,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2080,(R (R Z6763 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2819,Z7419,Z2819,Z2819⟩⟩,⟨⟨Z356,(R (R Z4228 u15 15) u79 79),Z356,Z356⟩,⟨(R u27 Z1361 27),(R Z6056 u88 88),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2269 107),Z6936,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2988,Z7618,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z607 76),Z4809,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1556,(R Z6288 u16 16),Z1556,Z1556⟩,⟨(R u49 Z2491 49),(R Z7112 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3203,(R (R Z7731 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5221 u15 15) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1884,Z6558,Z1884,Z1884⟩,⟨(R Z2654 u20 20),(R (R Z7286 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,(R (R Z5280 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u102 Z1981 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,Z5803,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R (R Z7460 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z394,Z4448,Z394,Z394⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6130,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2316 109),(R Z6977 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u91 91),(R Z7649 u88 88),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z696,(R (R (R Z5068 u15 15) u78 78) u79 79),Z696,Z696⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6356 u88 88),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,Z7773,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,(R (R Z5303 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2017,(R (R Z6686 u64 64) u128 128),Z2017,Z2017⟩,⟨(R Z2759 u38 38),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z268,(R (R Z3981 u15 15) u79 79),Z268,Z268⟩,⟨Z1326,Z5956,Z1326,Z1326⟩,⟨Z2206,(R (R Z6883 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2893,(R (R Z7538 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z465,Z4704,Z465,Z465⟩,⟨(R u93 Z1506 93),Z6194,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2335 45),Z7003,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3104 u128 128),(R Z7673 u88 88),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R Z5153 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1756 u38 38),Z6440,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2554 113),Z7220,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3393,(R (R Z7802 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1154 23),Z5614,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2057,Z6720,Z2057,Z2057⟩,⟨(R u102 Z2779 102),(R Z7388 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u23 Z306 23),(R (R Z4194 u15 15) u79 79),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1347,Z6020,Z1347,Z1347⟩,⟨(R u107 Z2236 107),Z6915,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2970,(R (R Z7587 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4769 u15 15) u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1536,(R (R Z6248 u16 16) u88 88),Z1536,Z1536⟩,⟨(R Z2456 u64 64),(R (R Z7056 u16 16) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,(R (R Z7696 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5188 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1849,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z7253,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R (R Z7842 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3827,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u23 Z1211 23),Z5756,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2084,(R Z6775 u16 16),Z2084,Z2084⟩,⟨Z2834,(R Z7424 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z363,(R (R Z4234 u15 15) u79 79),Z363,Z363⟩,⟨(R u27 Z1382 27),Z6072,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2273 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2992,Z7628,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z611 76),Z4863,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1572,Z6300,Z1572,Z1572⟩,⟨(R u49 Z2500 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3207 u128 128),Z7742,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5241 u15 15) u79 79),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1888,Z6570,Z1888,Z1888⟩,⟨(R u84 Z2663 84),(R (R Z7292 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5284 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u102 Z1986 102),(R (R Z6652 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2718 113),(R Z7330 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1314,Z5839,Z1314,Z1314⟩,⟨Z2176,Z6835,Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z403 u88 88),Z4568,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u93 Z1493 93),Z6140,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3074 u64 64),(R Z7653 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z822 76),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1663,Z6370,Z1663,Z1663⟩,⟨(R u49 Z2526 49),(R Z7178 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3327,Z7777,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R (R Z5307 u15 15) u79 79),Z1140,Z1140⟩,⟨Z2025,Z6696,Z2025,Z2025⟩,⟨Z2764,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4122 u15 15) u78 78) u79 79),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1334,Z5974,Z1334,Z1334⟩,⟨(R u43 Z2222 43),Z6892,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7567 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4718,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1514 93),Z6216,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u84 Z920 84),(R Z5163 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1774 102),(R Z6460 u88 88),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2558 113),(R Z7227 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,(R (R Z7816 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1158 23),Z5638,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2067,Z6735,Z2067,Z2067⟩,⟨Z2795,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4202 u15 15) u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1352,Z6032,Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,Z7601,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4777 u15 15) u79 79),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1540 u29 29),(R Z6260 u16 16),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),Z7713,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5212 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1858,Z6520,Z1858,Z1858⟩,⟨Z2634,Z7261,Z2634,Z2634⟩,⟨Z3522,(R (R Z7848 u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3831,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1221,Z5770,Z1221,Z1221⟩,⟨(R u102 Z2088 102),Z6810,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2838 u87 87),(R Z7431 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z372,(R (R Z4238 u15 15) u79 79),Z372,Z372⟩,⟨Z1413,(R (R Z6098 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6961,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2996,(R Z7633 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z615 76),Z4895,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6314,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2507 113),Z7140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6586,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u84 Z2669 84),(R Z7297 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1097,(R (R Z5272 u15 15) u79 79),Z1097,Z1097⟩,⟨(R u102 Z1970 102),(R (R Z6597 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u84 Z2674 84),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3854,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1286 93),Z5776,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2094,(R (R Z6817 u64 64) u128 128),Z2094,Z2094⟩,⟨Z2844,Z7442,Z2844,Z2844⟩⟩,⟨⟨Z381,(R (R Z4246 u15 15) u79 79),Z381,Z381⟩,⟨(R (R Z1439 u12 12) u20 20),Z6114,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2306 45),Z6969,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4903,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1630,Z6334,Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3255,Z7764,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z1113,(R (R Z5296 u15 15) u79 79),Z1113,Z1113⟩,⟨(R u102 Z1991 102),(R (R Z6670 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2731,(R (R Z7338 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1319,Z5857,Z1319,Z1319⟩,⟨Z2197,Z6851,Z2197,Z2197⟩,⟨Z2872,Z7497,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z420 1),Z4676,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),(R (R Z6166 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6990,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3092,(R Z7658 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6392,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z7191,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R (R Z7786 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R (R Z5312 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,(R (R Z6708 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u102 Z2772 102),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z285,(R Z4168 u78 78),Z285,Z285⟩,⟨Z1340,Z5990,Z1340,Z1340⟩,⟨(R u107 Z2228 107),(R Z6905 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R Z7574 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4751 u15 15) u78 78) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1519,(R (R Z6230 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7682 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z926,(R Z5178 u78 78),Z926,Z926⟩,⟨(R u107 Z1815 107),(R Z6476 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7234 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7833,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1168 23),Z5645,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z2077 102),Z6751,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2815,Z7412,Z2815,Z2815⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4218 u15 15) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1357,Z6046,Z1357,Z1357⟩,⟨(R u43 Z2247 43),Z6933,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2985,Z7613,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4782 u15 15) u79 79),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u93 Z1550 93),(R Z6282 u16 16),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2485 u128 128),Z7102,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3191,Z7727,Z3191,Z3191⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z5218 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1876,Z6538,Z1876,Z1876⟩,⟨(R Z2651 u20 20),Z7278,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5276 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u102 Z1976 102),Z6618,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2686 49),(R Z7321 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6822 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R (R Z7452 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z388,(R (R Z4251 u15 15) u79 79),Z388,Z388⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z6124 u88 88),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2312 45),(R Z6973 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R Z7646 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5064 u15 15) u78 78) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),Z7769,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5300 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u102 Z1995 102),Z6678,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2749,(R Z7343 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨Z1323,Z5868,Z1323,Z1323⟩,⟨Z2203,(R (R Z6873 u64 64) u128 128),Z2203,Z2203⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1503 93),Z6178,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2330 45),Z6999,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3101 u128 128),(R Z7668 u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R Z6404 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3376,(R (R Z7793 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1151 23),Z5500,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2054,Z6714,Z2054,Z2054⟩,⟨(R u102 Z2776 102),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4184 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1344,Z6014,Z1344,Z1344⟩,⟨(R u107 Z2233 107),Z6910,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2963,Z7581,Z2963,Z2963⟩⟩,⟨⟨(R Z510 u78 78),(R Z4764 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1533,(R Z6240 u16 16),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R Z5185 u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u107 Z1828 107),(R Z6484 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z7244,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3817,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u23 Z1205 23),Z5650,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2081,(R Z6766 u16 16),Z2081,Z2081⟩,⟨Z2821,Z7421,Z2821,Z2821⟩⟩,⟨⟨Z357,(R (R Z4230 u15 15) u79 79),Z357,Z357⟩,⟨(R u27 Z1362 27),Z6066,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2270 107),Z6937,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R (R Z7622 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z608 76),Z4810,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1558,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1558,Z1558⟩,⟨(R u49 Z2492 49),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3204,(R (R Z7732 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5237 u15 15) u79 79),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1885,Z6562,Z1885,Z1885⟩,⟨Z2659,Z7288,Z2659,Z2659⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z5281 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u102 Z1982 102),Z6630,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2712 113),(R Z7326 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,Z5805,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z397,Z4452,Z397,Z397⟩,⟨(R u84 Z1457 84),Z6132,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2317 109),(R Z6978 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z7650 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5069 u15 15) u78 78) u79 79),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1652,Z6358,Z1652,Z1652⟩,⟨(R u49 Z2523 49),(R Z7173 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,Z7774,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R Z5304 u15 15) u79 79),Z1131,Z1131⟩,⟨Z2018,Z6690,Z2018,Z2018⟩,⟨(R Z2760 u38 38),(R Z7353 u16 16),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z3982 u15 15) u79 79),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1327,Z5960,Z1327,Z1327⟩,⟨(R u43 Z2212 43),(R Z6885 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z466,Z4705,Z466,Z466⟩,⟨(R u93 Z1507 93),Z6198,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2336 45),Z7005,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R Z7674 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z906 u20 20),(R Z5154 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u102 Z1768 102),(R (R Z6446 u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2555 113),Z7222,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,Z7805,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1155 23),Z5615,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2058,Z6722,Z2058,Z2058⟩,⟨(R u102 Z2780 102),(R Z7389 u16 16),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4195 u15 15) u79 79),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1348,Z6022,Z1348,Z1348⟩,⟨(R u107 Z2237 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2973,Z7593,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4771 u15 15) u79 79),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1537,(R Z6250 u16 16),Z1537,Z1537⟩,⟨(R Z2457 u16 16),(R Z7059 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3176,(R (R Z7704 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5189 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1850,Z6498,Z1850,Z1850⟩,⟨Z2626,Z7255,Z2626,Z2626⟩,⟨Z3496,Z7843,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3828,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1215,Z5757,Z1215,Z1215⟩,⟨Z2085,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2085,Z2085⟩,⟨(R Z2835 u87 87),(R Z7425 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z365,(R (R Z4235 u15 15) u79 79),Z365,Z365⟩,⟨(R u27 Z1383 27),Z6086,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2274 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,(R (R Z7629 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z612 76),Z4864,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6302 u88 88),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2502 49),Z7129,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3208 u128 128),Z7744,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1042,(R (R Z5242 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1889,Z6574,Z1889,Z1889⟩,⟨(R u84 Z2664 84),(R Z7294 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R (R Z5292 u15 15) u79 79),Z1109,Z1109⟩,⟨(R u102 Z1987 102),Z6654,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5841,Z1315,Z1315⟩,⟨Z2177,Z6836,Z2177,Z2177⟩,⟨(R Z2865 u64 64),Z7484,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4572,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1494 93),Z6154,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z6982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3075 u64 64),(R Z7654 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5093 u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R Z1672 u88 88),Z6372,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2527 49),(R Z7186 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R (R Z5308 u15 15) u79 79),Z1141,Z1141⟩,⟨Z2032,(R (R Z6698 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u102 Z2768 102),(R Z7363 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4124 u15 15) u78 78) u79 79),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1335,Z5976,Z1335,Z1335⟩,⟨(R u43 Z2224 43),Z6894,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7568 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4720,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1515 93),Z6218,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2358 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3117 45),(R Z7678 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u84 Z921 84),(R Z5173 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u102 Z1775 102),(R Z6464 u88 88),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2575,(R Z7228 u88 88),Z2575,Z2575⟩,⟨Z3420,(R (R Z7817 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1160 23),Z5639,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2068,(R Z6736 u88 88),Z2068,Z2068⟩,⟨(R u23 Z2796 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4203 u15 15) u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1353,(R Z6038 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R Z6923 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2979,(R (R Z7604 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4778 u15 15) u79 79),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1544 u29 29),(R Z6264 u16 16),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨Z2479,(R (R Z7081 u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3182 u64 64),Z7714,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z5213 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1860,(R (R Z6530 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2639,Z7263,Z2639,Z2639⟩,⟨Z3524,(R (R Z7850 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3832,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1227 u20 20),Z5772,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u102 Z2089 102),Z6811,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2839 u87 87),(R Z7432 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4239 u15 15) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1414 27),(R (R Z6100 u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6962,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2997,(R Z7636 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z616 76),Z4896,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u93 Z1602 93),Z6316,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2508 113),Z7142,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),Z7755,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6588,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u84 Z2670 84),(R Z7298 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R Z5273 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u102 Z1972 102),(R (R Z6598 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2675,(R Z7307 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z182 76),Z3858,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),Z5777,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2095,(R Z6818 u88 88),Z2095,Z2095⟩,⟨Z2846,(R (R Z7443 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z383,(R (R Z4248 u15 15) u79 79),Z383,Z383⟩,⟨(R u84 Z1450 84),Z6116,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2309 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7643 u88 88),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5058 u15 15) u78 78) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1636,Z6336,Z1636,Z1636⟩,⟨(R u113 Z2513 113),Z7160,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3258 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5297 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u102 Z1992 102),(R (R Z6672 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2734,(R (R Z7339 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1320,Z5858,Z1320,Z1320⟩,⟨Z2200,(R (R Z6855 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2878,(R (R Z7500 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2327 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3093,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6394,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7192,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,Z7788,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z5438,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2046,(R (R Z6710 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2773,(R Z7371 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u102 Z286 102),(R Z4172 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1341,Z5994,Z1341,Z1341⟩,⟨(R u107 Z2229 107),Z6906,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2959,(R Z7575 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z500 76),(R Z4753 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1530,(R (R Z6232 u64 64) u128 128),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7032,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7683 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,(R Z5179 u78 78),Z927,Z927⟩,⟨(R u107 Z1818 107),(R Z6478 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7236 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,Z7834,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨(R u23 Z1173 23),Z5647,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u102 Z2078 102),(R Z6752 u88 88),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2816,Z7413,Z2816,Z2816⟩⟩,⟨⟨Z353,(R (R Z4219 u15 15) u79 79),Z353,Z353⟩,⟨Z1358,Z6048,Z1358,Z1358⟩,⟨(R u43 Z2248 43),(R Z6934 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2986,Z7614,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4783 u15 15) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1552 93),(R Z6284 u16 16),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2486 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3193,Z7728,Z3193,Z3193⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z5219 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1879,Z6546,Z1879,Z1879⟩,⟨(R Z2652 u20 20),Z7283,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R (R Z5278 u15 15) u79 79),Z1102,Z1102⟩,⟨(R u102 Z1979 102),Z6620,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2687 49),(R Z7322 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3862,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1308,Z5785,Z1308,Z1308⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6823 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7457,Z2853,Z2853⟩⟩,⟨⟨Z390,(R (R Z4252 u15 15) u79 79),Z390,Z390⟩,⟨(R u84 Z1454 84),Z6126,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),(R Z6975 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7647 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5066 u15 15) u78 78) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z7771,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z5301 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1996,Z6680,Z1996,Z1996⟩,⟨Z2756,(R Z7347 u16 16),Z2756,Z2756⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1324,Z5869,Z1324,Z1324⟩,⟨Z2204,(R (R Z6880 u64 64) u128 128),Z2204,Z2204⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4696,Z455,Z455⟩,⟨(R u93 Z1504 93),(R Z6186 u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2332 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3102,(R Z7669 u88 88),Z3102,Z3102⟩⟩,⟨⟨Z883,(R Z5150 u78 78),Z883,Z883⟩,⟨(R Z1754 u38 38),Z6416,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R (R Z7795 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,⟨(R u23 Z1152 23),Z5503,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2055,(R Z6715 u16 16),Z2055,Z2055⟩,⟨(R u102 Z2777 102),(R Z7384 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨Z1345,Z6016,Z1345,Z1345⟩,⟨(R u107 Z2234 107),Z6912,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4765 u78 78),Z512,Z512⟩,⟨Z1534,(R Z6244 u16 16),Z1534,Z1534⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7693,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z5186 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1833,(R Z6486 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z7246,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R Z7839 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1209 23),Z5754,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2082,(R (R Z6767 u16 16) u88 88),Z2082,Z2082⟩,⟨Z2827,(R (R Z7422 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z359,(R (R Z4232 u15 15) u79 79),Z359,Z359⟩,⟨(R u27 Z1365 27),Z6068,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2271 107),Z6942,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2990,Z7623,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z609 76),Z4836,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1563,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1563,Z1563⟩,⟨(R u49 Z2495 49),Z7123,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3205 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z5238 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1886,(R (R Z6566 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u84 Z2661 84),(R (R Z7289 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z5282 u15 15) u79 79),Z1106,Z1106⟩,⟨(R u102 Z1983 102),Z6640,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2713 113),(R Z7327 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,Z5806,Z1312,Z1312⟩,⟨Z2155,Z6832,Z2155,Z2155⟩,⟨(R Z2862 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z400 u88 88),Z4460,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u76 Z1458 76),Z6134,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2319 109),(R Z6979 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z820 76),(R (R (R Z5070 u15 15) u78 78) u79 79),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1654,Z6362,Z1654,Z1654⟩,⟨(R u49 Z2524 49),(R Z7175 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7775 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R (R Z5305 u15 15) u79 79),Z1138,Z1138⟩,⟨Z2020,Z6692,Z2020,Z2020⟩,⟨Z2762,(R Z7354 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3983 u15 15) u79 79),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1330,Z5964,Z1330,Z1330⟩,⟨(R u43 Z2213 43),Z6888,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2916,(R (R Z7563 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z477,Z4706,Z477,Z477⟩,⟨(R u93 Z1510 93),Z6202,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2339 45),Z7006,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3108 45),(R Z7675 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z907 u20 20),(R Z5155 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1770 102),(R (R Z6448 u64 64) u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2556 113),Z7223,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R (R Z7807 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1156 23),Z5623,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2059,(R (R Z6730 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2782,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z330,(R (R Z4196 u15 15) u79 79),Z330,Z330⟩,⟨Z1350,(R (R Z6026 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u107 Z2238 107),(R Z6917 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,(R (R Z7596 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4774 u15 15) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1538,(R Z6256 u16 16),Z1538,Z1538⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5190 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1853,Z6502,Z1853,Z1853⟩,⟨Z2628,(R (R Z7256 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3517,(R (R Z7845 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1216,Z5759,Z1216,Z1216⟩,⟨(R u102 Z2086 102),(R Z6806 u88 88),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2836 u87 87),(R Z7428 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z366,(R (R Z4236 u15 15) u79 79),Z366,Z366⟩,⟨(R u27 Z1384 27),Z6092,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6959 u88 88),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2994,(R (R Z7631 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z613 76),Z4866,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u27 Z1579 27),(R Z6304 u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2505 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R (R Z7747 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z1067 u29 29),(R (R Z5243 u15 15) u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1890,Z6578,Z1890,Z1890⟩,⟨Z2665,(R (R Z7295 u16 16) u88 88),Z2665,Z2665⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R (R Z5293 u15 15) u79 79),Z1110,Z1110⟩,⟨(R u102 Z1988 102),Z6660,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2720 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z5842,Z1316,Z1316⟩,⟨Z2178,Z6840,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4580,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1495 93),Z6158,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z6985,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),(R Z7655 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6382,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2528 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,(R (R Z7781 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),(R (R Z5309 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R (R Z6700 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2769,(R Z7364 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z276,(R Z4152 u78 78),Z276,Z276⟩,⟨Z1336,Z5980,Z1336,Z1336⟩,⟨(R u43 Z2225 43),Z6895,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7569 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4721,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1516 93),Z6220,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7018,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3119 45),(R Z7679 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u84 Z922 84),(R Z5174 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1781,(R Z6466 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7229 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,(R (R Z7822 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1162 23),Z5641,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2069,Z6739,Z2069,Z2069⟩,⟨(R u23 Z2797 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4204 u15 15) u79 79),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1354,(R Z6040 u16 16),Z1354,Z1354⟩,⟨(R u43 Z2243 43),(R Z6926 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2982,Z7607,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4779 u15 15) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1546 93),(R Z6266 u16 16),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2482 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3183,Z7718,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5215 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1862,(R (R Z6532 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2645,(R (R Z7264 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3536,(R (R Z7851 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3837,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1254,Z5773,Z1254,Z1254⟩,⟨(R u102 Z2090 102),Z6812,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2840,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4240 u15 15) u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1417 27),Z6102,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2299 45),Z6964,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z7638 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z617 76),Z4897,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),Z6318,(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2509 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),Z7756,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5268 u15 15) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1930 109),Z6589,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,(R Z7301 u16 16),Z2671,Z2671⟩,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30857 ok30857)
