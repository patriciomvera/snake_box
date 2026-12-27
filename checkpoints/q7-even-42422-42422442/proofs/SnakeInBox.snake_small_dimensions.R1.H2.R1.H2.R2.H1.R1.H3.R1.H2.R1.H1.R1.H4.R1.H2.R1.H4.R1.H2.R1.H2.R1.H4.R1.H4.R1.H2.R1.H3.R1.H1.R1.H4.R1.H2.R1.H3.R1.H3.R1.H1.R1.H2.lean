import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 9002839868166017318962) (lf 57349)) (node (lf 31339370061861) (lf 927833891879370792) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960348811304) (lf 17180360716) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 84122371432581) (lf 3219847) (lf 1153049060707205182) (lf 84122371432581)) (node (lf 12819194023) (lf 7600815246673852039192) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412361) (lf 1044957720103157796) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 801722101559345172) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 639585917903945736) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 7674593222366639472676) (lf 8523800631) (lf 8523800631))) (node (node (lf 1310874) (lf 1008913531397734458) (lf 1310874) (lf 1310874)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 141302345375905) (lf 78068546912268) (lf 141302345375905) (lf 141302345375905)) (node (lf 9408965512754617893054) (lf 93462515286058) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3342661) (lf 936849882932019256) (lf 1597579)) (node (lf 128104447385737) (lf 918834389206007862) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 9371900864724097204300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 87970460073998) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 83572547936280) (lf 8781713156148537688168) (lf 2885787659)) (node (lf 7583703085) (lf 8264961083723387158552) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595473) (lf 140751649718314) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 747687708834709540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 1008913529518686238) (lf 10268893319) (lf 10268893319)) (node (lf 466985) (lf 8855337962174994251806) (lf 466985) (lf 466985)) (node (lf 5973286937) (lf 8781388844198808289288) (lf 5973286937) (lf 5973286937)) (node (lf 17248985305) (lf 6789203550022498926628) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805829777) (lf 1008918477656555596) (lf 10805829777) (lf 10805829777)) (node (lf 175926021652528) (lf 9371864818334892130348) (lf 175926021652528) (lf 175926021652528)) (node (lf 1990887) (lf 90163174998028) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1062942977796046890) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 9003074058645175894072) (lf 13221568645)) (node (lf 129205167038635) (lf 1008916277358231624) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 950373879711924232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 1062927584633257998) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1215988393071165446) (lf 109960827043907) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3825623061) (lf 7600977376260437671960) (lf 3825623061) (lf 3825623061)) (node (lf 696403) (lf 1071979319209607224) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 10737909808) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 837764099630121004) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 6715389554328785485864) (lf 34638576050203) (lf 34638576050203)) (node (lf 614427) (lf 882780298319101960) (lf 614427) (lf 614427)) (node (lf 8523833403) (lf 1098968476816998436) (lf 8523833403) (lf 8523833403))) (node (node (lf 3020234789) (lf 1080987068958376032) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115943859833552900) (lf 8265042165009354391606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 855777391849848844) (lf 7852564517) (lf 7852564517)) (node (lf 3293455) (lf 140749836845104) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 1062977062656868412) (lf 11208417415)) (node (lf 26941055082509) (lf 1144037460319125600) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 122607895838776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 738671705970737172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706439) (lf 878288798956634136) (lf 13892706439) (lf 13892706439)) (node (lf 7852236821) (lf 6862945487022662680606) (lf 7852236821) (lf 7852236821)) (node (lf 1098995421161226388) (lf 1099000918584492112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 104464342564924) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 927848737836482614) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 7379535391378320605224) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 140746615652360) (lf 794719) (lf 794719)) (node (lf 17181917420) (lf 882796790993518630) (lf 17181917420) (lf 17181917420))) (node (node (lf 15503532199) (lf 756691608480841758) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 9371846811632964010042) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 828760191729549324) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 1071964470836232240) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1098976173398392882) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1144006673993547816) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 9371873840927309676616) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 1098982770468175884) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001391241) (lf 3408255) (lf 8781587035567761784900) (lf 92919001391241)) (node (lf 16040583339) (lf 6715389545532692463640) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418185) (lf 1004403883113906214) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 828743699323617300) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876933) (lf 878296495940796446) (lf 10268876933) (lf 10268876933)) (node (lf 105015642841255) (lf 9371765731446508404766) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 1152999579059339272) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 765702100633337892) (lf 2023607) (lf 2023607))) (node (node (lf 10551960965571011592206) (lf 918844286085726280) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564843680) (lf 81367081844748) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249067249) (lf 1044928579018031146) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1089541) (lf 3490121) (lf 7674701319752812838968) (lf 1089541)) (node (lf 1044928033423917192) (lf 1080963975791640630) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 8855392031758801862734) (lf 15772262603) (lf 15772262603)) (node (lf 7181262891) (lf 7674584203072756809742) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 107212988088350) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 7527109335172172431384) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 122607894986800) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 90170691387428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 774711505823563816) (lf 10671546503) (lf 10671546503)) (node (lf 101717107875993) (lf 8855355976573503766558) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 747672308961034248) (lf 14564368537) (lf 14564368537)) (node (lf 16443449529) (lf 9002812838871671652388) (lf 16443449529) (lf 16443449529))) (node (node (lf 15100813465) (lf 1144026468625399884) (lf 15100813465) (lf 15100813465)) (node (lf 581699) (lf 8855392013067104190508) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 936838887815544844) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 828760191729549360) (lf 3211529) (lf 3211529)))) (node (node (node (lf 882795696851320965) (lf 3473761) (lf 1098982770468175932) (lf 882795696851320965)) (node (lf 1417261) (lf 954875280852942924) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 116009482878988) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 8781532962685419290638) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956875) (lf 113259361976387) (lf 9731956875) (lf 9731956875)) (node (lf 7852236851) (lf 9371864807339775852568) (lf 7852236851) (lf 7852236851)) (node (lf 1990867) (lf 129749620514876) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 129753110380592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520954912905) (lf 918828887084204067) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 7600833269868454576168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 1071931485487235080) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9002866882067200196644) (lf 2056427) (lf 2056427))) (node (node (lf 774711505958748292) (lf 711652313672171544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377215173) (lf 9371864823832450269238) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1098971775351734284) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 127550328635440) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852209157) (lf 3309933) (lf 1099008059235991612) (lf 40133852209157)) (node (lf 59926672416781) (lf 6715326495137909162008) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967755) (lf 116012436684880) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574827) (lf 9002749779680795328532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059465) (lf 774702703288090648) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 8855193846986918133790) (lf 34638441930791) (lf 34638441930791)) (node (lf 974931) (lf 738665108095467528) (lf 974931) (lf 974931)) (node (lf 7852564565) (lf 17181179964) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302683) (lf 1080963977066709046) (lf 1302683) (lf 1302683)) (node (lf 4228341791) (lf 8855274917277769089064) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 1153025967338799112) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 140748628820006) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282290311) (lf 900806796556959774) (lf 12282290311) (lf 12282290311)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 936849882931986444) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 1062963868517138480) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9002866889763781591090) (lf 1335429)) (node (lf 57727649128457) (lf 918828891647868972) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 8855446071655795523656) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 1062963868517138444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 1153051260133146692) (lf 6198790635083801870468)) (node (lf 16040386703) (lf 7600833261072361553944) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 122606955397162) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 855765297222090772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 900809546275553310) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7822257243650597011486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 6125057697579801018376) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 90163980402724) (lf 17114783927) (lf 17114783927))) (node (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 9371783753541599313964) (lf 4228358201) (lf 4228358201)) (node (lf 843843) (lf 1098959680723648524) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 6789203553321033809962) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8707746009480191049784) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 927843787484020794) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15772246155) (lf 9372026969911710318676) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 828740400520232974) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006482449645572) (lf 94568939913260) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 133603213598867) (lf 8855274908481676066840) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178546321) (lf 127558314950704) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992464) (lf 1071946882005975076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 878304193193394216) (lf 1253401) (lf 1253401)) (node (lf 101717040758936) (lf 8855364983772758523934) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777865) (lf 1153012773199069192) (lf 1777865) (lf 1777865)) (node (lf 1153056760913527000) (lf 8560118002699601379364) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 319523) (lf 1144027568137027662) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 9372026947921477763116) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1098968476816801804) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 140749434142768) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 1062957271447273532) (lf 2617368583)) (node (lf 59926672416811) (lf 954876380364570702) (lf 59926672416811) (lf 59926672416811)) (node (lf 129756131049668) (lf 14160363532) (lf 129756131049668) (lf 129756131049668)) (node (lf 130307900154029) (lf 8781695092272004923406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431687) (lf 123154966773827) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094107685) (lf 8265096191712208519192) (lf 4094107685) (lf 4094107685)) (node (lf 102762974726248130400632900) (lf 134155384815676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837136) (lf 855781796473192498) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715631349897) (lf 1008900885470511148) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 9371720700947792756776) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (node (lf 17114816699) (lf 8560226089090658467876) (lf 17114816699) (lf 17114816699))) (node (node (lf 1026915284114751620) (lf 837753103238774808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 8855446061760190873654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 104457765781516) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 17180360752) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083657170950) (lf 3375473) (lf 7674728344649111994430) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 7600770210677578252312) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 116009482977316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 6789167512429386874900) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114358941237384) (lf 878304192119652376) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 7379472335485979164702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 74770817318920) (lf 581655) (lf 581655)) (node (lf 16443662549) (lf 140750240350270) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 900822190994817082) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 7600977385056530694184) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 7674701309857208188966) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 1008893187614048286) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 140749836845068) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 1062977062656868400) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 9003074055346641010738) (lf 1335431)) (node (lf 128104447402149) (lf 1080958478233501740) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 8265069198701746569292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 140753058463756) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767399558) (lf 107213658325027) (lf 9003056057440805912656) (lf 7379454317793767399558)) (node (lf 130853293572238) (lf 9371720692151699734552) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178595529) (lf 122606955495466) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 1153025968144105492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563207) (lf 927848736225869854) (lf 2080563207) (lf 2080563207)) (node (lf 466999) (lf 7527172388865490616350) (lf 466999) (lf 466999)) (node (lf 5973385289) (lf 7010501413119470108680) (lf 5973385289) (lf 5973385289)) (node (lf 16577896633) (lf 1062939679261065252) (lf 16577896633) (lf 16577896633))) (node (node (lf 8191210140627843104918) (lf 1144024267454660680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441185969646010416) (lf 7600977387255553949740) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1925349) (lf 10737909772) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 855777391849996330) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 8707800052675719594040) (lf 4630683653)) (node (lf 12550774955) (lf 1144016569598197818) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 950352988990685192) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 936826793187737614) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006484530044932) (lf 102265521307706) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1089973376418857106) (lf 7822320290746845429784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855378520966094717072) (lf 1099000916571226162) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419363565) (lf 828753601639153702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988180) (lf 1080971124227833896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399003) (lf 9371900839435329765406) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007709) (lf 801715503818473480) (lf 1007709) (lf 1007709)) (node (lf 1153056760108089528) (lf 882795691481989156) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 8855274924974350483510) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 140748628738060) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1044936275599491120) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 1062963868517138492) (lf 13355786375)) (node (lf 33538124898317) (lf 1008922874427998292) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556239) (lf 116011227922444) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177901) (lf 801728704534691860) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124955787) (lf 139648916652158) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204069) (lf 9371954879332323426328) (lf 7852204069) (lf 7852204069)) (node (lf 1098997070630109380) (lf 17181696060) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577896691) (lf 855785095008075832) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576596) (lf 1144021519279570988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 7600878305864728363048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021966727823514) (lf 936823494652952584) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16846332141) (lf 1153035864822644772) (lf 16846332141) (lf 16846332141))) (node (node (lf 10847144904496058220550) (lf 954846693550620696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172895966150788) (lf 7600959380553625829434) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 129749620228108) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 140750239547440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499207) (lf 3195253) (lf 8781587032269226901566) (lf 110510650499207)) (node (lf 129753983303844) (lf 9371657641756916432920) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 116009483075620) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541540430) (lf 828743699055116308) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10134659219) (lf 927848735823216664) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 8264916051025648255006) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 140746615259144) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 140753058922600) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 8265069178910537269288) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 1153049057083326472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106334) (lf 1153035864956862502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31339370061863) (lf 819747500822282280) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 7600977402648716738632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 127550328635404) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178801) (lf 140753326932016) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 1153022671622438962) (lf 90117)) (node (lf 26940786647049) (lf 954855489643642920) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 7822347338732888768584) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 936853181466918924) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 92918464454789) (lf 3416479) (lf 1153051259730493502) (lf 92918464454789)) (node (lf 11476983951) (lf 8264898033328603856920) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434569) (lf 1099000915631702052) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 8707664924895688933396) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704458261) (lf 1144021517937393688) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091735) (lf 7527091324072197799966) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635)) (node (lf 2023667) (lf 8560036937906308562980) (lf 2023667) (lf 2023667))) (node (node (lf 1261716) (lf 1080966176089964602) (lf 1261716) (lf 1261716)) (node (lf 17114325179) (lf 6863008545114027376684) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909264) (lf 78069352218636) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105599) (lf 855777391849898026) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1335443) (lf 3408201) (lf 1062950674377441336) (lf 1335443)) (node (lf 128105521160329) (lf 927841588460765238) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 6125057700878335901710) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 107212585435160) (lf 1153051262549065832) (lf 2885804043)) (node (lf 7583703081) (lf 8855256894083166552088) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 116010422517808) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 90170691289124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 1080953531370700830) (lf 12282175639) (lf 12282175639)) (node (lf 466969) (lf 9371846796239801221150) (lf 466969) (lf 466969)) (node (lf 15101272277) (lf 1153011673687425032) (lf 15101272277) (lf 15101272277)) (node (lf 17248985273) (lf 801730897652367396) (lf 17248985273) (lf 17248985273))) (node (node (lf 15100813471) (lf 1008918479804039244) (lf 15100813471) (lf 15100813471)) (node (lf 175925887434800) (lf 8265069181109560524844) (lf 175925887434800) (lf 175925887434800)) (node (lf 1892547) (lf 828752495148040204) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1098971775351881770) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 1153051259327840312) (lf 11074183301)) (node (lf 12550758539) (lf 1080973871396290632) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 1004417075240370184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 140747018305550) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1216014781350232070) (lf 109964250185800) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 7852204083) (lf 7822338305145354944536) (lf 7852204083) (lf 7852204083)) (node (lf 680003) (lf 140752455139384) (lf 680003) (lf 680003)) (node (lf 141303419347177) (lf 104464342564912) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 837764093187670060) (lf 101715094462613) (lf 101715094462613)) (node (lf 94902964506261946789871642) (lf 6862963506918730334248) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007643) (lf 936823494652854280) (lf 1007643) (lf 1007643)) (node (lf 8255266875) (lf 140748494700580) (lf 8255266875) (lf 8255266875))) (node (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 9371846809433940754486) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 882798990016725004) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 104457765879856) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 1071984262045827132) (lf 13356032135)) (node (lf 59926672416805) (lf 1144046256412147824) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 116011228725310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 6567779561946705330196) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892837519) (lf 878294296514854936) (lf 13892837519) (lf 13892837519)) (node (lf 7852040213) (lf 7600815249972386922526) (lf 7852040213) (lf 7852040213)) (node (lf 729159) (lf 140751650029648) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 114359947362364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595987) (lf 954870335600754742) (lf 2080595987) (lf 2080595987)) (node (lf 499757) (lf 7600896320263237877800) (lf 499757) (lf 499757)) (node (lf 778319) (lf 7674701293364533772296) (lf 778319) (lf 778319)) (node (lf 16779215084) (lf 936839987327270950) (lf 16779215084) (lf 16779215084))) (node (node (lf 100616656707719) (lf 774706006990356510) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1098976173398310924) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1098986069003108400) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 140749434224690) (lf 1106053)) (node (lf 57727112224777) (lf 819749699845537836) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 8265096218100487585864) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 140750239547404) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187435657) (lf 3441023) (lf 1153035866970128452) (lf 110511187435657)) (node (lf 16040419471) (lf 6862963498122637312024) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 1004407181648838694) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 8707691946493453205524) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295441557) (lf 819744752982736926) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 666607514862911496) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 8707628904894762926116) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551833759) (lf 7822257251347178405932) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 801722100888010764) (lf 843877) (lf 843877)) (node (lf 141304358904033) (lf 1062942977795948586) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 872488965) (lf 3391821) (lf 9002866893062316474424) (lf 872488965)) (node (lf 1044936279962468488) (lf 1144014370574942262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 8855446074954330406990) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 92369916657704) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 7600896311467144855576) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579089) (lf 14160461872) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 855774099891798052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 878296496611885096) (lf 12282224791) (lf 12282224791)) (node (lf 12416639145) (lf 9371864810638310735902) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 7010510420318724866056) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 1153019372147982372) (lf 17248887001) (lf 17248887001))) (node (node (lf 15100813457) (lf 954876383787122766) (lf 15100813457) (lf 15100813457)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1044925280483049484) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 97860561813552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3490145) (lf 140750239547452) (lf 1105927)) (node (lf 26941055131685) (lf 1008918476381487180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 122606552645644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873069) (lf 1153029266276384782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113809185431691) (lf 113262785069134) (lf 113809185431691) (lf 113809185431691)) (node (lf 3422855189) (lf 8265069170114444247064) (lf 3422855189) (lf 3422855189)) (node (lf 1728659) (lf 129756532932668) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 17181179952) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715631349909) (lf 918828892922937388) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 7822194198753371848744) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 1098953083654111240) (lf 1826971) (lf 1826971)) (node (lf 2056379) (lf 1153025969217847332) (lf 2056379) (lf 2056379))) (node (node (lf 1026915284316102818) (lf 756688309945958424) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 140748897206284) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 129749620326448) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 140753326932028) (lf 40134926082057)) (node (lf 33538124849165) (lf 6862900447727854010392) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 122609506451536) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574823) (lf 1153011674492731412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114909770817679) (lf 878296495538143256) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638441930775) (lf 9371702681051725103134) (lf 34638441930775) (lf 34638441930775)) (node (lf 679959) (lf 765686706262343688) (lf 679959) (lf 679959)) (node (lf 1675403390463279188) (lf 936853186835775550) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269907) (lf 1080971125167358006) (lf 1269907) (lf 1269907)) (node (lf 8523341883) (lf 9371783751342576058408) (lf 8523341883) (lf 8523341883)) (node (lf 1827023) (lf 7674728314962298044424) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 1044926379994873894) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503646887) (lf 918821195066474526) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1062950674377408524) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 1071971067906097200) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1153025970157371442) (lf 1597573)) (node (lf 57728185999369) (lf 927836090902626348) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 9371954905720602493000) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1071971067906097164) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379382255801213173892) (lf 10939924547) (lf 1153052359644790852) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 7822194189957278826520) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595533) (lf 950357389318963242) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 1062930883168141332) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 8264979101420431556638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002143725928598) (lf 738665108900970504) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 882795691481890852) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282391) (lf 1008916278633300040) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358193) (lf 7527172396562072010796) (lf 4228358193) (lf 4228358193)) (node (lf 942187) (lf 90170691190796) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 8707664936990316838954) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 8781532985775163473976) (lf 1409392645)) (node (lf 10994736881380184383522) (lf 954865385248292922) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8634004080183119200394) (lf 9372026976508780085344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 78069352497166) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270128132100) (lf 107213927612460) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 837769598262853778) (lf 9371783742546483036184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353681) (lf 129756532932656) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 1098968479770247204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 765686706665242632) (lf 14564270233) (lf 14564270233)) (node (lf 1153056760913526968) (lf 9002839860469435924516) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7379535399074901999670) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 140748494503948) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 101159096746032) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 1071964470836232252) (lf 9597689991)) (node (lf 33538124898341) (lf 1008919575893114958) (lf 33538124898341) (lf 33538124898341)) (node (lf 129756332400836) (lf 14965669900) (lf 129756332400836) (lf 129756332400836)) (node (lf 16175177957) (lf 1153049057485979662) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671497359) (lf 123158389719136) (lf 10671497359) (lf 10671497359)) (node (lf 4094107669) (lf 8855392002071987912728) (lf 4094107669) (lf 4094107669)) (node (lf 102762089264516544363790356) (lf 17180549180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731804368) (lf 1098976176351641650) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 119309428072601) (lf 1008913530458210348) (lf 119309428072601) (lf 119309428072601)) (node (lf 855786745484361882) (lf 6863008542915004121128) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056395) (lf 8560117987306438590472) (lf 2056395) (lf 2056395)) (node (lf 16846315707) (lf 8707800041680603316260) (lf 16846315707) (lf 16846315707))) (node (node (lf 1368103) (lf 900803498022076440) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9371954895824997842998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 107756703318028) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 936853181466918960) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083657170948) (lf 3457393) (lf 1153029269497610302) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 7822131139562495524888) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 122606552743972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584177088541573222) (lf 765693304540315668) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114359947894926) (lf 900827138058944536) (lf 114359947894926) (lf 114359947894926)) (node (lf 93696104730989123407855654) (lf 7527046288075924013086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 882780298318807048) (lf 974871) (lf 974871)) (node (lf 2007269) (lf 140750643003460) (lf 2007269) (lf 2007269))) (node (node (lf 10671579275) (lf 900822184887869498) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 7822338313941447966760) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 8781587002582412951560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 8560145025396877279270) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 31338833174565) (lf 1080950781652107294) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 8855446063959214129210) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 104457765879820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244331) (lf 1071984262045827120) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1153055656971763762) (lf 1597575)) (node (lf 128104447402121) (lf 1144008873016803372) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 8855365009061525962828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 140753326931980) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399556) (lf 107214597963811) (lf 1153049061915164752) (lf 7379454317793767399556)) (node (lf 130854635782286) (lf 6863008534118911098904) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858284177) (lf 950367284923760682) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 8781587009179482718228) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 954852741804097566) (lf 3691241495) (lf 3691241495)) (node (lf 3825655833) (lf 7600959365160463040542) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 7231862342004387381256) (lf 5973385241) (lf 5973385241)) (node (lf 17249001657) (lf 1071946878650023972) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140627843104910) (lf 1144024269602144328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441185969646010416) (lf 7822338316140471222316) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1990885) (lf 129753110380556) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 882798990016872490) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 8781587028970692018232) (lf 4630814725)) (node (lf 11611234443) (lf 918844284810657864) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 122604673695752) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1044913185855242254) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 102264245608506) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8265042148516679974936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966672) (lf 122607895019576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107217) (lf 93469226172458) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988168) (lf 1144021519011135528) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 67624193466427) (lf 8855446048566051340318) (lf 67624193466427) (lf 67624193466427)) (node (lf 761883) (lf 828737101985349640) (lf 761883) (lf 761883)) (node (lf 1153055660596461752) (lf 936838887815741476) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1400995) (lf 1080987063388209187) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 9371783759039157452854) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 93461709930508) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 1062950674377408560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 1071971067906097212) (lf 10134610055)) (node (lf 59927477723179) (lf 1080980468466057300) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197523471) (lf 122608297689100) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 828750302298963988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706443) (lf 139647641436227) (lf 13892706443) (lf 13892706443)) (node (lf 7852204053) (lf 9372026936926361485336) (lf 7852204053) (lf 7852204053)) (node (lf 972894631594852500) (lf 1004417078864248894) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332147) (lf 936849888300892216) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822186296669536392) (lf 878304194132918326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126002723126591642) (lf 7822239234749645635624) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1044909887320457224) (lf 6510321749) (lf 6510321749)) (node (lf 17248985325) (lf 1153055656032239652) (lf 17248985325) (lf 17248985325))) (node (node (lf 88859811120682653817520134) (lf 1008889889079164952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 7822320309438543102010) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 130849266073612) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 936856480001851440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 9002947961154144174142) (lf 92919001325703)) (node (lf 15839109290) (lf 6346436649659320827928) (lf 15839109290) (lf 15839109290)) (node (lf 44535523156041) (lf 122606552842276) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 81367887380500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 954870333587488792) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855211861385427648542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 6051171642093026263048) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 747687701318516772) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 954865386523361338) (lf 10805797013) (lf 10805797013)) (node (lf 12819325111) (lf 8855364989270316662824) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 1153051256106614792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099733975230) (lf 1153049059096592422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663433) (lf 837761899331797032) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 7822338331533634011208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040712) (lf 129749620326412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211569) (lf 140753461166128) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 855781789896507442) (lf 90119)) (node (lf 57727649128485) (lf 1008898685172187176) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 8265069196502723313736) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 1044939574134423564) (lf 16175145191) (lf 16175145191))) (node (node (lf 110510650499205) (lf 3359103) (lf 1153052359242137662) (lf 110510650499205)) (node (lf 16040419495) (lf 8855193843688383250456) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192783) (lf 950352991003951142) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 9002812830075578630164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 878294296917508126) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 8781289765007005958152) (lf 1728663) (lf 1728663)) (node (lf 2089207) (lf 1153012775078117412) (lf 2089207) (lf 2089207))) (node (node (lf 1310868) (lf 1080971125435793466) (lf 1310868) (lf 1310868)) (node (lf 140200551866527) (lf 7822239236948668891180) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976446263456) (lf 1071934784021839884) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17249067249) (lf 882798990016774186) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1098979471933276216) (lf 1597587)) (node (lf 828755251310133384) (lf 954863186225037366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 738668407435853838) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 89620802043934) (lf 1153052362060709992) (lf 11476787339)) (node (lf 1369155862660481064) (lf 9371765728147973521432) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 114912724066449) (lf 122607492284464) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913457) (lf 801730904363253796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 7822338308443889827870) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 747672308155727880) (lf 14564368585) (lf 14564368585)) (node (lf 16443580633) (lf 7010564478907416199204) (lf 16443580633) (lf 16443580633))) (node (node (lf 123705863954585) (lf 1080976073842098252) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 9371873825534146887724) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 90163980304396) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 140748897353770) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 936853181466918972) (lf 13221666949)) (node (lf 15772115115) (lf 1144024266179592264) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323595) (lf 1044951121154342920) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429734148749316948012) (lf 8707718964792682594318) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1216014782356905994) (lf 112159850332227) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 4094058533) (lf 8265060162915189489688) (lf 4094058533) (lf 4094058533)) (node (lf 1745107) (lf 122608297689148) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 107762877497392) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349911) (lf 878304193461829676) (lf 101715631349911) (lf 101715631349911)) (node (lf 94905178124558541550665770) (lf 7379472340983537303592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608356753915930) (lf 1044909887320358920) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 7674701308757696561188) (lf 2089211) (lf 2089211))) (node (node (lf 95119098552453) (lf 1144046257687216240) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 7822338321638029361206) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1044928579017981964) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 107756703416368) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 140753058463804) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 6198817661073102192664) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 122608298491966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 6789140490831622602772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600770206283894702214) (lf 774702701744513048) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 140752455336016) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 129753110380604) (lf 2007157) (lf 2007157))) (node (node (lf 2080595979) (lf 1008906383028650038) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 7822257249148155150376) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8560145008904202862600) (lf 1040479) (lf 1040479)) (node (lf 17181868268) (lf 1044926379994775590) (lf 17181868268) (lf 17181868268))) (node (node (lf 127005875314855) (lf 819742003264143390) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 8265060181606887161914) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 101159096745996) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 140750642249776) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7674701316454277955634) (lf 1138821)) (node (lf 31339370061833) (lf 837764098355052588) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 8855392028460266979400) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 1062957271447273484) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261177481) (lf 3473791) (lf 8781695121958818873412) (lf 110512261177481)) (node (lf 12819161231) (lf 7379472332187444281368) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192777) (lf 1044957720237375526) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 9002839851673342902292) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408773) (lf 878301993499017246) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7527109338470707314718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 1153014974101405732) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 927851485340483656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 8264979109117012951084) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 828743699054886924) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 1098971775351783466) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1153025970560024632) (lf 1409359877)) (node (lf 1044936279962452104) (lf 900822189719748666) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772278987) (lf 8855446078252865290324) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 7010510423617259749390) (lf 16846266603) (lf 16846266603))) (node (node (lf 909820593553129611) (lf 92368640958504) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133603213631667) (lf 7822257240352062128152) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353737) (lf 14965768240) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 882795697656070180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 7822347315643144585246) (lf 12416639129) (lf 12416639129)) (node (lf 1843417) (lf 7674593206973476683784) (lf 1843417) (lf 1843417)) (node (lf 17248886969) (lf 828752495416639524) (lf 17248886969) (lf 17248886969))) (node (node (lf 1008894837821472912) (lf 1008919579315667022) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1062939679260966924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 855781789896425520) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 936856480001851452) (lf 1006706695)) (node (lf 33538393350187) (lf 1080976070419546188) (lf 33538393350187) (lf 33538393350187)) (node (lf 114362968260804) (lf 116009885581324) (lf 114362968260804) (lf 114362968260804)) (node (lf 15906726093) (lf 9002947934765865107470) (lf 15906726093) (lf 15906726093))) (node (node (lf 87420906365063) (lf 116559172468820) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852154917) (lf 8855364980474223640600) (lf 7852154917) (lf 7852154917)) (node (lf 1744981) (lf 129749620613180) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 828760198708920370) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 8264916056523206393896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 140746615554056) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 7674728330355460833316) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412490009117514285188) (lf 774702708455473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 8855392018564662329398) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 101158828245004) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 130849266171952) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 140753461166140) (lf 9740061028098481635332)) (node (lf 59927477723173) (lf 7379409281792660979736) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 1004393987374891044) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 765693303735009300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114909770817673) (lf 878301993096364056) (lf 114909770817673) (lf 114909770817673)) (node (lf 65425170178103) (lf 6715389548831227346974) (lf 65425170178103) (lf 65425170178103)) (node (lf 778263) (lf 74770012012552) (lf 778263) (lf 778263)) (node (lf 2007283) (lf 1071961175657136190) (lf 2007283) (lf 2007283))) (node (node (lf 1269899) (lf 1144021519950659638) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 7527172394363048755240) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 1153029265873731592) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 1062940778772791334) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322021408760414342) (lf 927828394321231902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1071957873766367244) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 1098992666072973360) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 9002947954557074407474) (lf 1138823)) (node (lf 101716168335525) (lf 954857688666898476) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 9372026963314640552008) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 140751447654412) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454313395251101828) (lf 107212584542232) (lf 8707908152260916215888) (lf 7379454313395251101828)) (node (lf 104465014505614) (lf 8264916047727113371672) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 950360687853895722) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 1098959680723976212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910023) (lf 918823944785068062) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 8855274911780210950174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 6789140484234552836104) (lf 1777753) (lf 1777753)) (node (lf 17249001717) (lf 936838887815643172) (lf 17249001717) (lf 17249001717))) (node (node (lf 105014166282383) (lf 1008916280780783688) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 7600959372857044434988) (lf 4228325425) (lf 4228325425)) (node (lf 106994141370981130044981282) (lf 93469226123276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 9002812842170206535722) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1153029269094957112) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 1008908580776837178) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 950349690455752712) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 855761998687109134) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006484530044938) (lf 100065222352950) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1089973376620322978) (lf 7527172385566955733016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8855446076609906966728) (lf 17181597744) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 140748495519780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330428896601853558792) (lf 918841537642201128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638710399027) (lf 8265096195010743402526) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777817) (lf 765686707470549000) (lf 1777817) (lf 1777817)) (node (lf 1153056760913395896) (lf 1153022670682914852) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 417827) (lf 1080980469741125716) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 7822257256844736544822) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 91263491948556) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 882806686598234160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 140750642249788) (lf 10134560903)) (node (lf 24741897609229) (lf 1080977169931173966) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 14160461836) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1153051256509267982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892722831) (lf 131951059927107) (lf 13892722831) (lf 13892722831)) (node (lf 7852236857) (lf 9371900836136794882072) (lf 7852236857) (lf 7852236857)) (node (lf 102762974726248130400632852) (lf 17181597756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586640) (lf 140749435043890) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6789122479188201341064) (lf 1080971124496269356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078634) (lf 7379517376979811090472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663131) (lf 1153022668803866632) (lf 1663131) (lf 1663131)) (node (lf 16846250171) (lf 8781587017975575740452) (lf 16846250171) (lf 16846250171))) (node (node (lf 10846928731713944436742) (lf 918817896531591192) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412634141899923931268) (lf 9372026953419035902006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 114354578391052) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 1062953972912341040) (lf 3473695) (lf 3473695)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 8560226103384309628990) (lf 84122371432583)) (node (lf 11611226276) (lf 8264852997332330070040) (lf 11611226276) (lf 11611226276)) (node (lf 8781650092566125265038) (lf 1004400584444756004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 9002776801278559600660) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114359947894920) (lf 918823944382414872) (lf 114359947894920) (lf 114359947894920)) (node (lf 93696104730989123407855638) (lf 7600833264370896437278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 936823494652559368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007253) (lf 1098992669026058320) (lf 2007253) (lf 2007253))) (node (node (lf 12550660251) (lf 900827140340645946) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 8265060171711282511912) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 9002947931467330224136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985967) (lf 8707718977986822127654) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 22542605918217) (lf 1144001176435408926) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9371954898024021098554) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 107756703416332) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 140753058463792) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 855785088431390776) (lf 1204363)) (node (lf 101716168319113) (lf 837769595913191478) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 8265096220299510841420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 140753461166092) (lf 15638012073) (lf 15638012073))) (node (node (lf 1138699) (lf 107214866432035) (lf 8781713142954398154832) (lf 1138699)) (node (lf 130854635749518) (lf 7379517368183718068248) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353743) (lf 1044951123436044330) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 1153035863748902932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 3825655849) (lf 7822320294045380313118) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 7674584199774221926408) (lf 6510288969) (lf 6510288969)) (node (lf 16577798329) (lf 1098968476816900132) (lf 16577798329) (lf 16577798329))) (node (node (lf 8191210140077751713934) (lf 927853686511222860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926021685304) (lf 8265060173910305767468) (lf 175926021685304) (lf 175926021685304)) (node (lf 1876163) (lf 747687700647411724) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 936842186350624810) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 1153035866164822072) (lf 10000343173)) (node (lf 15772000427) (lf 927851484065415240) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1004403881100640264) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 140747018207246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794827) (lf 107214867136570) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094107699) (lf 8855337958876459368472) (lf 4094107699) (lf 4094107699)) (node (lf 8855446076609906933904) (lf 1004407182856798264) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363561) (lf 93469226270762) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560971784) (lf 819749701120606252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33539064487979) (lf 9371954882630858309662) (lf 33539064487979) (lf 33539064487979)) (node (lf 679963) (lf 74770817613832) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 1044925280483246116) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 828755793682972684) (lf 7315693605) (lf 7315693605)) (node (lf 3211535) (lf 1071957873766367280) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 1098992666072973372) (lf 11208351879)) (node (lf 59926403964941) (lf 1144030863249358932) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 129756532932620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 87970862825492) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671480967) (lf 139651064135806) (lf 10671480967) (lf 10671480967)) (node (lf 4093943829) (lf 6346436652957855711262) (lf 4093943829) (lf 4093943829)) (node (lf 1098997070630109332) (lf 1044951124778221630) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662515) (lf 1098979474886524984) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161576584) (lf 900827140072210486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227823600260169882) (lf 8264961092519480180776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 1062924286098374664) (lf 6510321741) (lf 6510321741)) (node (lf 140754267570412) (lf 91263492030502) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 12282306727) (lf 1080947483117223960) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 8265042167208377647162) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 134148203610124) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 1044942872669356080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 1153035866567475262) (lf 110511187370119)) (node (lf 129753983303844) (lf 6862945483724127797272) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412365) (lf 1004417077119418404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 1098959680723877908) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9371720695450234617886) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 6124958618387998687240) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 747687702123823140) (lf 8523800691) (lf 8523800691))) (node (node (lf 10738679956) (lf 954870335869190202) (lf 10738679956) (lf 10738679956)) (node (lf 105015911309471) (lf 8855392010868080934952) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622460577) (lf 738668406630367244) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099197104318) (lf 1153051258119880742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727649128487) (lf 900812294115098664) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 130849266171916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244337) (lf 828760191998033970) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548871) (lf 3506487) (lf 1062947375842558002) (lf 548871)) (node (lf 31338833158153) (lf 1080956279210246184) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 1062953972912341004) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187370117) (lf 3383707) (lf 8560226106682844512324) (lf 110511187370117)) (node (lf 12819193999) (lf 9371702677753190219800) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 122606686961702) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 1153019371074240532) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 774708756708950046) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 9002650693891923230728) (lf 1827015) (lf 1827015)) (node (lf 2023655) (lf 765702099828031524) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909216) (lf 765693303332175884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249067233) (lf 936842186350526506) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 140749836877880) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1008906381753581622) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893214411) (lf 9372026965513663807564) (lf 13893214411) (lf 13893214411)) (node (lf 8255266859) (lf 7231862345302922264590) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624270987) (lf 86871082819614) (lf 1153052362329145452) (lf 13624270987)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 116010825220144) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 828752502127525924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 8265060166213724373022) (lf 3825541145) (lf 3825541145)) (node (lf 1777877) (lf 6789149491433807593480) (lf 1777877) (lf 1777877)) (node (lf 16443580601) (lf 7674647265562168016932) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805780625) (lf 1144026466477916236) (lf 10805780625) (lf 10805780625)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 882795691481792524) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8707718980185845383210) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 1062953972912341052) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 927853683088670796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 1044957718224109576) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148748914294828) (lf 1153025967741452302) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 87420906365067) (lf 112163273441356) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094058517) (lf 8855355973274968883224) (lf 4094058517) (lf 4094058517)) (node (lf 1728707) (lf 122609505796156) (lf 1728707) (lf 1728707)) (node (lf 141303419347153) (lf 114359947362352) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094462601) (lf 900827139401121836) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 7527046293573482151976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827019) (lf 1062924286098276360) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8560145024297365651492) (lf 2056435) (lf 2056435))) (node (node (lf 125905692598437) (lf 1144046259834699888) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 8265060179407863906358) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1062942977795899404) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 114354578489392) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1071986461069115452) (lf 1122313)) (node (lf 59927477755949) (lf 6346391613663047041048) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858300615) (lf 122608701145156) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 738671706776043540) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 774708756306296856) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339772796967) (lf 8264898036627138740254) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 639585914816921608) (lf 729111) (lf 729111)) (node (lf 7852679253) (lf 134151156957244) (lf 7852679253) (lf 7852679253))) (node (node (lf 3959676955) (lf 1008913531129298998) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 8264979106917989695528) (lf 4228341815) (lf 4228341815)) (node (lf 778271) (lf 8707718961494147710984) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 1098969576328527910) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 837756401773658142) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503777927) (lf 8855355991966666555450) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 882806686598234124) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1044949469739221040) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8707718984583891894322) (lf 1204357)) (node (lf 57728186064937) (lf 900814493138354220) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 9371900862525073948744) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 140750642249740) (lf 16175145189) (lf 16175145189))) (node (node (lf 110512261243017) (lf 3506559) (lf 1153049061109858372) (lf 110512261243017)) (node (lf 16040583335) (lf 7527046284777389129752) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 116009885630506) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943823) (lf 1153022669609173012) (lf 16040943823) (lf 16040943823))) (node (node (lf 954846693886673028) (lf 878304192522305566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 7600896314765679738910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 87970057420808) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 828752495148138532) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 927851487487967304) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 8855274919476792344620) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876647) (lf 81367887151116) (lf 876647) (lf 876647)) (node (lf 2105569) (lf 140748897255466) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 7674728341350577111096) (lf 2483101701)) (node (lf 1400875) (lf 918836588229263418) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9371954912317672259668) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 7231871352502177021966) (lf 15906726091) (lf 15906726091))) (node (node (lf 1206988890263601156) (lf 107213659177000) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 133602945163411) (lf 8264979098121896673304) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085524113) (lf 122608297689136) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 936838893184614436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 878301994170105896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 8265069173412979130398) (lf 12416524441) (lf 12416524441)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (node (lf 15638143161) (lf 7010591500505180471332) (lf 15638143161) (lf 15638143161))) (node (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1071946878649925644) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1098976173398310960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1044942872669356092) (lf 2617319431)) (node (lf 26941055131661) (lf 1144026465202847820) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332400842) (lf 122606955347980) (lf 129756332400842) (lf 129756332400842)) (node (lf 15906726061) (lf 1153035863346249742) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956871) (lf 116561319952468) (lf 9731956871) (lf 9731956871)) (node (lf 7852154901) (lf 9371873814539030609944) (lf 7852154901) (lf 7852154901)) (node (lf 64327135043605) (lf 129757338239036) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 97867272781874) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119307280490633) (lf 927848737165393964) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610987) (lf 8855211866882985787432) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 7674647250169005228040) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 8781532974780047196196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026913085091496068) (lf 819738704729260056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 4026925068) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 134148203708464) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3342703) (lf 140753863868476) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 950352990869733412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 6567806583544469602324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87970662170760) (lf 837759151089598488) (lf 87970662170760) (lf 87970662170760)) (node (lf 34638307680295) (lf 6862963501421172195358) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 828737101985054728) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 1098982773421408318) (lf 16443662549) (lf 16443662549))) (node (node (lf 1532059) (lf 900822184887795747) (lf 1532059) (lf 1532059)) (node (lf 8523341879) (lf 8855337967672552390696) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 8560226073697495678984) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 140748628918310) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1384489) (lf 954849992085504030) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 8855392020763685584954) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1098979471933243404) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 140751447654448) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1153035865762168882) (lf 1204359)) (node (lf 92919941079177) (lf 1008900884195442732) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 7822347340931912024140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 1062977062656868364) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793297612932) (lf 107212987195422) (lf 8781695128555888640080) (lf 7379454317793297612932)) (node (lf 130854635782310) (lf 8855211858086892765208) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573321) (lf 116009885728810) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 140747420958740) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691192343) (lf 918841536971112478) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 738665109706276872) (lf 6510288981) (lf 6510288981)) (node (lf 16577896681) (lf 1044925280483147812) (lf 16577896681) (lf 16577896681))) (node (node (lf 8191075032088930599054) (lf 1080973874818842696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094107697) (lf 8265042159511796252716) (lf 4094107697) (lf 4094107697)) (node (lf 1892581) (lf 10737811468) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9002839863767970807850) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 1080966174814896186) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 1004392885984198664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 882783596853985294) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 107214598701110) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1089971177395601554) (lf 7600959361861928157208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8265082710607389065360) (lf 122607492366386) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107241) (lf 91270202916902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573011789929414664) (lf 1008913530189774888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 8855392005370522796062) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 7674611221371986198536) (lf 761931) (lf 761931)) (node (lf 1108019664322756792) (lf 855774093315112996) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1351843) (lf 1080980471888609364) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 8264979114614571089974) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 855775192826560524) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 936849882931986480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 1044949469739221052) (lf 11208302727)) (node (lf 59926403964965) (lf 1144027564714475598) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 14965768204) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177933) (lf 738678309751390228) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671480971) (lf 131954482741360) (lf 10671480971) (lf 10671480971)) (node (lf 3825508373) (lf 8855446045267516456984) (lf 3825508373) (lf 3825508373)) (node (lf 134704470204565) (lf 17180647484) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 101165807665208) (lf 1990771) (lf 1990771))) (node (node (lf 7969714099905612644488) (lf 1144008874291871788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078618) (lf 7527091329569755938856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056347) (lf 882780298319200264) (lf 2056347) (lf 2056347)) (node (lf 17249034477) (lf 9002947946860493013028) (lf 17249034477) (lf 17249034477))) (node (node (lf 10847144912192706764834) (lf 927825095786348568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670170696942895236) (lf 7527172404258653405242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 127550328537100) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1098982770468175920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 8707800055974254477374) (lf 92918464454791)) (node (lf 129753983303844) (lf 8855148807692109463576) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092016033906830) (lf 1004403882979688484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573198) (lf 801722100888240148) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7822194193255813709854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1062924286097981448) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 140751448309840) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 918841538850160698) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 8855355982071061905448) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1153035862943596552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358887615) (lf 1153025969352065062) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57727112241189) (lf 774711504548495400) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 9372026955618059157562) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 114354578489356) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326251) (lf 1071986461069115440) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 882806686598266936) (lf 1335435)) (node (lf 128105521160357) (lf 900819990696493110) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 8855392030659290234956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 738678309348737038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 89620399390744) (lf 1153051260938453072) (lf 1006739467)) (node (lf 3288703017) (lf 7527091320773662916632) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573265) (lf 1098994318964588586) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 9003074038853966594068) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 1008895937332641822) (lf 10671562903) (lf 10671562903)) (node (lf 3825655833) (lf 8265042151815214858270) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 8560027915313891016712) (lf 6510288921) (lf 6510288921)) (node (lf 17248985321) (lf 140748494602276) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805829785) (lf 954875284275494988) (lf 10805829785) (lf 10805829785)) (node (lf 175926021685296) (lf 8855355984270085161004) (lf 175926021685296) (lf 175926021685296)) (node (lf 1925351) (lf 765702099425329164) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 1044928579018129450) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 8781695115361749106744) (lf 11074084997)) (node (lf 102815948431499) (lf 954873081829687368) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551661581) (lf 1004407179635572744) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 936826793187835918) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 43432789794823) (lf 109962102702152) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825623077) (lf 9371846792941266337816) (lf 3825623077) (lf 3825623077)) (node (lf 8855446076609772716176) (lf 1004417078461595704) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 101165807632432) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929301) (lf 837764092583575587) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 9372026940224896368670) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 855758700152225800) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 1062939679261163556) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351717) (lf 1080987063388209219) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7822320307239519846454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 93462515236876) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 1098979471933243440) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 140751447654460) (lf 13355835527)) (node (lf 33538393350181) (lf 1080987065535823968) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 950352989795991572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 1098966279941685268) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955783) (lf 734173610880778264) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236837) (lf 6715371534432717832222) (lf 7852236837) (lf 7852236837)) (node (lf 9002984002601856041108) (lf 1044957721847988286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 140749837697080) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161560200) (lf 918841538581725238) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 499771) (lf 9371765736944066543656) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 1071931485487333384) (lf 6241820749) (lf 6241820749)) (node (lf 17181917428) (lf 855775192826642470) (lf 17181917428) (lf 17181917428))) (node (node (lf 11342766215) (lf 1143997877900525592) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 8855337977568157040698) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 17180262412) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 1062957271447273520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 9003056047545201262654) (lf 110512261111943)) (node (lf 15839109284) (lf 7527028270378879615000) (lf 15839109284) (lf 15839109284)) (node (lf 62127843434573) (lf 1044951123033391140) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 6789203541226405904404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 1080953530968047640) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 6863008537417445982238) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 639585917098639368) (lf 1777815) (lf 1777815)) (node (lf 8523800679) (lf 7231871364596804927524) (lf 8523800679) (lf 8523800679))) (node (node (lf 10738679956) (lf 1008908582051905594) (lf 10738679956) (lf 10738679956)) (node (lf 140200551866551) (lf 8855446054063609479208) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 747675606019325964) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881518900173848766) (lf 828755793683021866) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112241161) (lf 918826692624613416) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 134148203708428) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309873) (lf 8707691962986127622194) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p32530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e943e648678aa6113a320c6210bb619020e7c1b7039d1906320859510ca21fc42841cf8b96073a42ac5d1103f06dc0e743d9875a0f623d1c5e30c3d1e7e1478d628f371ecc44087fa8f2f17540e5c1b703950aae07d9124800f001c6ac42378c8e03fe3d1886a800f03fc1af800683a321fc3f240ff836e06c40d981b51a5a34dc6a780ff042a35440e88d5905a60b546868d7501f60aaa0e8c1b11a5a03fc10a8d51036a353c0d98d37036e44746868043222d03fe0d98d37036e446c07f85d104e6072a07fc0ff0f3e07446ba40079a8606dc0038237049244140e54237800e06dc11b85d1039e010c6ac91511a1908de00387f11ad606dc6b880ff1aea1e6c3cf81d11a6e1e5c0e7802919ea028421f82368f2f001c07f8d750f3e074469b8d710b72350c2e58d6f0d56431c43287970fde45223f8c1b7008e175c0e7479f9ae2350c0db9123039635ac2e58d6f19ea114c355843f173e44244a482910d9d1e6e07f8d751ae218843118d731a6e07448918d6b19ea114c145843f221107460db8d5905920b846a78d0d008603ec0e7859b04720ae207fcd71036e17540e581cf001e00a4023804319ea35ac2298d0d03a203fc3118d371ab20b1c6a782ab847244920e8cd7122b2350a07fcd710b7610fc1d381b70c86219c3cf881f0782040c6ac82d3058e35446a786dd056e1c9c391832d0daa2b1a003c0ff1a9e001c42a8d50800f03fc6a781d1000e09cc6a1821f1ade35c435585b1042a34b42ee81ef0556075c177d1130fc90aae6a1821f1ade35c435585b1042a34b42ee81ef05de358c88887970fca0a1c0ec80511a05001e88d821f1ade085469685dd01fe353c0f78d37229a452415587f10f361f9c0ec8007229e35c42d89114a29f03fc6a78d590592453a0e8c0ff1a9e07440218d0d058e35620e8c0ff1a9e06dc0e885d51aea0b246ac47e98f3e1fa288ac6d70c461fdc42cc5950f462162882ccf50ba209a46b84855857a356236bc623046503fe07f8d0d036e010c36b81d10b3642ac2ea8d751a86356416a83931aa20be46b146d781fe343407d804303de06dc8ab8d37222a456c6a88215043e45346968d6f05ca45242ee90ab0fe21fcc2d486d70dba1d4c3cd879f1aea1f9c42a85b303b24414003804b1a061654013862502f235cc1498358a2c31bd4087515f8c5a45763178558a2b735641cb8d42a2b31aac6b7871f1aed45268a48d42a22b455c07f8d0d01f606dc89282b31aea0b948a691151aa145368a68d36a2af03fc68680fb036e09cc11c9125057245563708762a2971f9443f87f8a23304b418940ff9a86040488c8d371ab20b846ba80ff06960e4c6b140ff836e449407f8182a23b44740db81d1001a003c8a582b90b4a091a8a5c10106a2060a88dccf51a8609946ac5119a2960b9488c911b22a706dc2ea86dd03a2003c15b51199a86092488c8d51043e35bc8a98d710c4616c435582330fde1e5c43290c6a2a735648a8c2e1229f35d43ad8d76a29707bc6a19119229635428a6c1ef1a86452e10a821f1a5a35bc2ee81d70fce1e6c3f8914999ea451e050824f046145163f3914391021fc28a0c16f06ad44fe0db81d0a27b44cc3d8513b875a011c2eb83d4a2730eb402385d707ad44de0d881d6a26b06dc2e581caa26721fc3f751318e120c4427f8736a22f07442ea9116a25f10ac227512da1ba060a895c8690f6f21043db510d8a4a137211bc2370fde1e5c88651298f6a449e43d881ea24b1b7415c41c9836e0722891c1b7008e175c0e6512190ce1f7e43d87dea23f18e40558246a23b175488dcd7505c2356288cc2d31ab1445e6ba911585aa35624a4cd2d1292443e6b183931ab144363d880b6929307f42ee89491296443469b910f03a2011c67a91091ad6028414985b51ae6189435282350fde444e3cb911190b617f2887c1fd0bba17d42d785d11ae2188c3558643173e2194367879705261f948828d02a21b0a1c884510b8c861fbc43f8864a21303c450851078a461612882c1b300a20762881c8870f9d44062e7875ca1ff34746ac82dd1a1943ee87f90fb091211ec52a50ffa1f6290c23f8a3ca1fb06f40b5816f057143ee5238a4d090628ea87cc04f0bba076287bc16d21eb02ac2ac457f814e15622bec5690afe15f43bc855308dd209e43a8826a1e715a429584af0b09033606690eaa1e307f40f88d1ea1df15a429690ed8f26161a875c169032d316e2b590d288231044201851298b3316462d8512a1d3438434c50e786b610863aa87530b59106e21084fb083543961d684d70ba60f62871c1b70bae0742870c6350c66156286fc53302b543760b5816d004d436e4228603910620ca300c6030b161802276c4f309da1db286cc56b07ba109c2478470a1af1d2c86ac23906b1434e1ee8474a1a31d443be50cf8e961d8a866c4270895432e3e788870f854326196853502b90d563b6815f8fae2134447415582be13fc0aa435386aa155c1a950c78c461902862c5db0c4a19d20b8c12502e20672861c64d0cba16b2860c64f0cbe16b285fc175033142f618c836705520bd285dc50d09fa023c20e50b9833e42ca85bc36d216142d62b085170ab615da859c169033142c608d818a8ae7147c2b950af80860742856c1b3066e08ca855c0fb056d42a60d781c299e742a401a802f19e542a66d3802b1a35) (ReplayFast.packedGroup 6 0x47841ce835f23cf2d0c8f2c16f030147864098817110e21343e7884b031614ec2bb51dfa3662d442b288330a8614e485891a7237947468d98b5106e20c5c1968b410e02046c8ef839d06be2d0c0b7918502fe2d2c080855b216a459c42182c9110e200c17a50b9a3c242e48e891e38f1e2d328f0c56f062e46cc5a8856509fe1454293852d21662d2c5a683650ab615dc425884d102e0e041ce835f168545e61b791792321443e8878884a3a315bc8ee8a7b23a242cc0958330a3a3147c18b91b316a220cc1b2838116861d041af839d10262054443887d110a1f1c27691d1027147768ee89f6a3bf46cc5a888331026205c443884d110a212c8c88539237947762b7811f01a643aa85cc56f2172161c5a650b982d20c5c8d98b51217229ec8ed838116861d048c583871681462e28f91b316a2045c8c88885110e1f0c8c58138a3b715bc8ed90b2a17346cc5a8856f062e159408f832d21722d041b2870123ba2d0c3a0835f22f547762b7811f070242e28edcef102560dbc5a051078ade0e0488351d18202040c8e851a7a34e1f3a8ecc51f0ac2059c865818aa3af1d3c3a685aca3ab13243a686e2a3a71f5c8ce839ea3a347345a551cf8ada1d441c28780a2d704048b551cd898a13728e5c3c309b146f62b090b50aee2d2c28a851f098a46f28e4c495084e11328e3c11b22d13b0e76c83971d854716095809aa387131426c51c1909a212a8dfc705231b15b43a2918ca37b29ec8ddc10b09b946e60d585869ad718ac35b8d6aa36f03ec15950cba19604e28dac11322d1026e0d090b281330264005809aa29b183c8a650e58bc6171487251b3906646c63a291af8f061d7a8d6c4e70aed46ae154900aa3531a3434985aca31b1a1c3bc467f8f121c142b686ed0de61d1433f51898552401233fc7790cf719ec33f85aca2eb14d40ac483390662d44382856d125224ac3a287830ec21de43158693223920ce372883316861d0437a8b4b231245d48c68add06ee059c8b791a91699463637a8b4b0dca20cc5a1918922ea15bc0b4918ca31f0c6c17a5189a31e2b740d191891699463e3a0856506ee059c8c78b4d0ab646a628b91578aca455a8d3c8871085463e8a787c514f545262b29148a2af15dc421888722931f3c4429156832f020486e41738a6a4522066c1290199031e0b980c7032d20ce8c78a7b0dea2d2c41986e502de453c5a69167234b04040c147c586461f128c7c3230dea2d2c8c78add06e2159437287c4a2b7146c260915a9013206c40451a3a16a46861ce919f909646764268816a29f15a40d4914e9067156c8ba81a916991f16260851b0226040c09c87c30f8a221c44187cf1066062c29d84d4a33707ac21051998a62185c39c5197908646564438884a327195c3b0518fa31e464c0d18b4ca327463c37a8b4b0dca46228c8c5650e020dbc3b651898ab646240cf8a7aa31f05d42b786f516961b948ba918da29e2d348b3918b820205fa8c4c10322cd461e42190b4a30b042c0bf51838aca1c041bc876ca30309142d6517f86fa04ac85f517d8a3e15da8bdc76d22f322144438813073945de0848105004d45d62ad9170a2e715a42c35171969a45be2b4914ea2db0f7420f516b864604e28b2c51b0982156c8b251698ace0da40b3818aa2cb040c8b248239066220c41151678982145c8b2c4d522c7436c85a515b89aa04e48acc83311061f128abc18b09e61db28a8c3830ef5453e2969116a29b1c142b686050b5a1d3c33d8778a293048c0ac511d8dda1bcc2d6511b909a1f5a88bc78f0b0d444e1ce91118f9e443e4438812a20f047c85f443188621562882c569220d43fe2938734838700ec0e150c78a4a136a856c3c309b51f9603785f18fca21fc3d345ef8be217bc2894d758ea235c6388877a9adf06e42f890c68f9721343e54d6b8b8a19926a8cd5900c6353c00382c51a3902a6054855880c7018c8ad8d50855706f41554d2d8c4a34b269bc05b0a2515f627d84fd0af934b605182349a071c2467ac5310c3a1cda1e0c3a7087e0f02621c1bd0dba0ada620c1bd0dc20ada3f7c1d10fb51e7e1ef841e8c831a74320428d87c2009a0ebc3a7099e0efa031cd43000e34740eb81f11a5a07bc17d81bd040a35bc2f481ed00c2018c00b8c4118860adc36f872f0a25075e6a181d70f3e34dc1468d588f3f350c0eb8281221d0a360038d1d049633d43ed887f0fde1e7c0518d0305220a346b98d630c4a42b23cfc0071a3a097c0d782352226189419b879f1ae5075e6a181d710fe1f6c6ac8cf5800e34740d7825f05be35d46b58d710b7a33d40e14d6b837a1b7488880071a3a06bc6208c430b9a44140e190ff0b8616dc8558d6b1ade0bfc1d6804509ae10441eb5105800e347467ac03519e9075e6968d4303ae441288ac09f015d075e3f787e5000e34740d782e503ae07542c785df000a01446b98d03222e08d488a5117800e34741259115851634da882c1bd222a0adc36e91051ae9445600380fb21fd444e0d7824b0461075e0038d1d035e0b9417d8d2d03e2075a888c2fd01fa0ada884c5250a2544160038d1d05be3562872c6b70c3d431e03181ec8e77011487247338e6613f439d485f90f6217a0bbc17902ee009a3d9c8810f651e563ca80088f331e6400450af8bb6343635285fc929306dc857486b888e15623e6c13b0f4b)) (q (ReplayFast.packedGroup 6 0x113a3e6c7cd109d476608991d8a48714c43c686170e6149060698175070215bc0d0819aa38b15b41c591c4a47f03b404c467b8df21bc433d523d8c921c3a91dc56b07ba144a91cc15902aa144403387370bea0ffa91bc2db05c63cb28a8c56d0e0a4542063c56f018d48d62048512a467172c30f52318ada45463a891509253047c49445778ac215da917c5670226062a916c4812429445e2b49116a457204c1cf52298e921d1c2d652278aae1d8a412c87d104948968ef8134a4470cc481352218b5a44743818730a43b194c90e519d8a4204ea3ebc7d7233a0e6290fc06b141d487632485ac8b0f1a242c3518d8f0a46325cec47b173921d63a2838d10e943b62b490ec910b221c2b288850ed946fe3c691bea43735bc28952198e8215941ba87010ed9455e8ab921789ce13941aa50d38e120cb439c4d718ade0e2c6b845878ade038c86944d38982134a26cc56f0a5e06942c343c989b2472c1e486649db3159c76c521587b60ff2909c10109bb149c26e5211863a483e15183a0a41b1ce42f38512a4171e0c3828734a4130ed41fc517b8f1a45ea6bac56d0f0635d23d0c00910821e82902c74b24091f662b387d8a40f044c09c5205870621d2858c56706f242c2901c56d1ae920b6443882ca403178c34c413d8546286209ac13d09ce04d28ffc791095921d62b68874a3fb04e48fdc7c71029137626284dca39713148e550ad898a42b28fbc84f10320e8a43ac7850d0e1df2439c87510e547c627f85110e6947b632b875ca3cf1c1c3028730a37b15b43c187050ef545ee3b2917b0e69137637a84dca3671e34368517f90260e828bdc6530c9242e28a4c78d2325444e2b39112a2230da4089910d873a44448b443558aca0d5285fc56522f542ce2b7812b02ea067283fc6e523a10c3e2138558861b0c34288830e86ab0d540c54ef18ade45fa6bac37f1ae93b660c5911107412d46887839e969f020403a8026969b1314886480d910620325a5c4c1076a1342401c88710052d26346870e906b221c41a84f48e1f1c2c38785ac968f18ac2e68664968b0a9c17a4b43a33e0e825a0c54323052b76262810b0a521372256c569095a14ac2c1481b858a3a9a40cc81b103129ee446882f90ea20ba4fbc657125712ac22744b389661622494c56f070a42fa419c569034642ca3e7c7cf169a1e3c77847cf9db23bc44948527169642d442288831056210c44388850f9e156c2988b450a6a29ec27d84f90ae246cc5a8856510661e345a7848d23da2b740d68371022645a40c5818f168615042a180bb0e961dbc3b186670cda18ec5a48475092a2d1c1da8440925327dc53d851f23662d448f38add06e224ac4948b4292573bc43c68b4f23662d443a081672292455c262855b169524a683f8833237a2d04384873723e22d143058613125224ac0b791818e960dec1ab8359055a46028f8cef10f1a2d3c83f8833237a2d04384873723ce2b744fb8a7b0226147c8d98b5106e215941f5848d0af6210c44387cf110a45a40c5818f1686150c05d874b06f61dbc3b186670b8a0a748f4c5e90c3d27de76c81a713ed46ee26291baa3cf47b476c51bd9db246cc5a8836f237a47b456e4ed9a3662d442b28ed915ba0dc48f48a7b0226479c2938b4b216a210c44387cf031605840c051e7a3d229ec28f8ed915ba3bc48d98b5106e21e345a791f10a0a479c8a4d1b316a21594419874102ce45248ab88870ab615744218b4b168e15ec26c848d07862d128f8d1b316a23b6456e837123d229ec8f8907f064631828f8cef10f1a2d3c8de8b410e1241fc419873714f6147c8d98b510aca47945a1874102ce45248ab88870ab6210c5a5857b098a13642468411168947a676c8add23662d441b891bd168241fc494892b024643240b989f723bb00f403a918ba1ba060276cc56f1db242ce095838721653b660b4907f23662d445a0836f23ba29ec18f918b1db21d048fb51db8e8e1d7a778d07f10663bc45a685690a5a1cd42c3870903462d048f88adc9de320cc8f4907f23662d44419874106d63bc456e91bd02ce2d048a48709110e1cd44218527216a2d2a778d1ed106641fc8d98b511dbe47ec53d831f16821c2439a8527169642d442188870f9e476c56e8371022645a4778837b1685476e8d98b5120fe3b7c8fd8a7b063e2d041c391daa3f741fc41985350e6a1c2418c8b40a35b13c409b517d8c921d243ae484b9026205c443884d0f9e212c8d6818a8fb345f4089884f0316206c3ec51f99dae3b9c16c8ea8a3ef0e045a151f585be3caa8f5c2f5100b21f440251e38272477e42387c790fa1f1a85cc7070e0616b283fd0b915ba0c5c8f591df16820cb453d81130e5a46cc5a883710aca20cc3c7878d169a2d3c28f91e107420e741af8b4306f605bc3a5835705f641fc44387cf110a063c05d829d0316199c2a1876ea0ff147c3e18843027215ec17086af20fd477e8d98b5106e2478c8ded1b316a2159441991df230622144478887109a210c3eb91bd0a7642c28f5d0b915ba0c5c8d98b5106e220cc8e891eb16860e743a08167102647ce4439148a3e346cc5a8883323d247be3a091c702be460a85cd0b923db06844fb51eb86be47a63af874b1685444e889818aa3a31d2c3af517189ea1f0c4438834a17342e456e917123662d441b883170aca474453d81130a3e) (ReplayFast.packedGroup 6 0x5bc0c153378bc6475a99ac51103394cce0b3884322064752403c807100a446c998c88b16814cbe0b383770e82455a996c1dd044d4cae0ef8224a65318ac2d65327801a44b2992d12907794c8e30e8738a64309141ac52cb82ce4b2a98fc2031f811a4630c87328d171a4434585aca63b173c1ea43e987d2144a98dc701106e222a98cc3b308a14c5e2e983d0a62b10ac2285313a38215da988c10b09b94c3e3a88780a61b143420f530b82460572984c3dd08dd4c160908156a47b194c91e4431821214d4982832f26021bcc28885030a121c1c0ae911d245201ec8bb90dd0861056629a832f260214440ac53078aaa113a982c535065e45ea981c3db24c54c0629a8619065e1ce297fc55b0a2e121c1da9282a5fb18641978732a50b4a1426a52fb87ae173c22752f9833a4bde06b80dd004d4a46249842725214bd695f8762a19b124c86652f38cfe1d72978c1df00c94bbe197808902a9031e08f80c7019a45da976c08901dd4bae3c1874525d31c143bc52e7855a1b8a972c4fb0a1e056a971c6150b594b862eb83d8a5bf195c251912ea5bb14440ae52db905e212296cc47d24c54b5e0b48180823b048408e52d587ba12ea346c6930d1a4472969c62b0cc94b462868476a5471d143c292a283330e2c0cc52cf8aa61d8a966c82f111a1dc2965c377245d4b26344846e81bf037c86852c782d24b160958387033146b641283fa87ff0ffc1fe84cf23594b0e1d9810109b54b06278813aa57f154c22852bd8e121ce295dc71107161e0295cc61d0c2a0f52959c16f0e964aca95bc05301254ad63a8877aa2b7040c8ad52b38ec21d7c2ac85cd0c5e1992958c50d0e714abe0208452a2b3456409a52ad870e49ba955c53f0ed54aa62a1876ca54f090c1ac50b1a20646545a0cb4121614a963c3874525471c441c4877aa543148c2c1482387fe208c268529f87ba11c294ed1e724521d7a94dc42b08994a661ed845e907717f441d885ca52f01041e9487f825a21fa94ac52d0f26160a949c52d0f1e160a8a6c577108a180c8a652918d1211ca947c6e50ec54a3686d84d0a5130234944528ba32e15da944c5310c3a4922943c4d3250b180c422857694f729ec3b7528389a6180c4228574824b04940135281871a46f293fc51f0af54986930841ca4fb174c1ea527b8b6e42a293cc16f02fd49de2ba90db09a949d63a2877c907b1e8441e526b8f0e49aa939c66724e3077414e526f83ba0c4a88cc1e3223149b60ee822aa1c7011c871526b8e2249a63a2877aa4cf440c421857aa4cb1d143bc467b8cf61de2931c42508b949862868736a4bf149c39991c3239a185492ec04507a9496e06990b2a4b3109c2385239a2b2134a91bc4450ab147861b291bca3bb1f843db80b8a3731c2439b51678e8a1e0c3ae514d8206134a8a3c3dd082d43e63338474a1e300f402084da910f04b4441c0590a2522061e691c290ff049c013487d8a6a48e20c4c56303110f2626283c890f7069c8ee48798ac24782425c561109521be3c4914c8f8b156c8b345678ace1f12436c2e1246d04f614f813c8387170c0e148638ad246e21e0c5bb0781215e0fd90f090a707fc87c484d8366451a36bc1b30dad06362b3818c83ab06c40ea457b8ac215ea0ecc1b103b108d60d98234846306cc1184233836608ca1dec3a707790efe1d383be88bf158c22f44d589821352268c4c109a115e62b085788edb15943b6418f8ace063a3b7c5650edd1dae2b2876a88cb158c23244638ac6118a22ec56308b911862b184608f3b21343ce4829909a20a2004c87b00111eae43d87aa9077220441d479991021e62428c88110f12076440881c8fbb22043ee483790fa20da41cc883107120ae441882a8a8b221c2a2480b910e202a408c81110dd210640888629043204441047c190821f023d6c8410f59165643f85948f2b21fc3ca483f90fe21b23ddc87f0f7516564288594907b215c2ca483b90a616522a2c83d0a8920e641f854489eb20ec27a4837906e13d23cec83909e900263ce8008a4af17740edc1b103b5475608d818b8ace062a8e5c51f0aeb15842ba51b78a4a472a892c169033e047c0cc47718aca1dc285bc567216d434e29a90d28b0f12642c34173865a05ca875c1bd236d431e26290c69a5b06cc6964d038656340a066c56f019943462b790ea9a9f06f48924d1d8ada43421e8c3ad07a10f5e1d683d68dc7132437141cd836e07320f6c1b903d916262b485888b0b15a42c245838ad2160a270c4c509c1136e26284da89bf131426f4433876210ca1e9c3ad07a50f561d683d488e315ac23843e9875e0fa2123c1bb048d11ce2b5847288df15ac23744758ad611d223bc56b08ed1e062b687808ef315b43bc477d8ada1df2003c0071a39018e0318d4e857306f415c42bb837a0aea15bc1bd056d0ace0de82b2856b06f415a50ab837a42aa864c123219106662b78198833715bc0cd477b8ada1dea3bfc56d0efd42ce1be90b2a37b1d148de470b8e16475288fc1bb223d05c62b78170823b009c8bb811d02ad49561e3844c896715a40d584b2a22f14b40d59116a4a704ac1c3819d8ade067204dc56f02560e1c04d52518ade026a927c113249b040c09c524b87be144a0c4c1890a82117a924c3dd0936107a923c017021d15ce28f85610276477c2b951eda45247b41ea5245884e))) (q (q (ReplayFast.packedGroup 6 0x311c1018c80987b0814a2c4c3b8bda07b261bcc3d186e31cc1038c3a986f08341008c36987b32a463b8203187932c66398c3b041632c2644c9f5190f0da451c4c6d98da32a463981f3190d31b6a2f8c6d04023222a2fc1f903e231daa2ec5e928b7015c0f65459842230daa2bc6210c85431622b90c4a8ab00f404a4c8da8aa515c63682051919515e0fe81f1190151566398cb103ee321aa29c3eb086a12d2a28c3eb096932ee65d8cad072232a2a26c56f289a513e1b8836f06d62bfaa26c56d0ade51345dd8369161151362b6856f06ce0db458b538ba71602baa25c7b7222951262a585490ada15bc9b4838ea88f1edc05754458ab64cbaa21c36b15d55106027942ea87f0ba489b47dd8fba1fec152543d814608d265dc393072a32eaa1dc625046950e635285db0bfd50de1a5838ea86b0144a174b6b86e22daaa19c05103b150c62f1856b0ada18ac35b8698a8270014a09542f8bbe07628a1c0a3228550b632885aca85701442ee81d8a85315e42bd853709c6117a9a0c5172681509e500847d13fd3d1e29791729a330b4c16b8f4085e70bcc10482071ac90bce7a382131a310bc617984f305e15096102820b1a75508e2988535012d508601b83bd225202c2a0fc02f215144862de941b2242190aa0ec0a12285506e01a90a8a833103c89d51438c4a0a948a18234a82f0144a0b40b3854a1e6c05954178bba50561529413a2960762a08c58b0b1e190aa07c0a1046939fea078e7f05ba3c82a07c2c7058a3992a06c3db0902117a60dc0e321652ffea068bff0902306a185c0fd06160ada5fcc48b17f12ff623f848317f92fe6242848d17f1503623e8487180d502e07484bea813149c37a91c28d031a041f1846ea4c314c493054078b8a173439854058a3a12042ba54038a3a15ea320c5b10c81469e27184f10aea469c0c55401890a19b49ff876b09ca13bc2ba92db08b94ffe446888f105e470422e84e30ae946868d08576a7fb373c788826f1f954fee30a8736a7f301042e4841307a94fde31885d104e619929fac27327bd4fce08584daa7e321cc42453ef8b9e174c3b24efb9df608140fe82111a213bee77d820b03ee34926d9cdb327de3f4277dcefb1a254fbe78f826b1bbd4f9678e826b1bb936ce6d98f4304c238026d9c25f04ca36ca786cf0d1e7a37e41308fc89e1b3c346eb825f1b553c3613582651e2d3c2601e809684a7094c7868dcb04d63e92129cf0904b2094c6d94f09a7ca3d0a12bd3ef1e1236fc12b8da49e13097478453ef9bf63cfc12a8fa09e174fbc12c826b1e154fbe6e382531b594fb60fb81fd1e214fae3a28760a7d305ec2ac52778a2e49da9adc51726b54f9e2488582a7cb380412a8fa4a7c73cec6fb82611f8d3c261378f08a7c3093c6f051018df244048e14efb83fe3bea9efc5d103954f769c590a8a7b7148c8b953d993ba122c4ea53d78a6e15d29eac55d0ae94f4e2ae848b0ae94f4602184e0a79f010c02384daa79b4d242bb467b8ec219ec3af53cb8a7e11729e4d0c10ec14f1e0f085f2a78b10bc01350ad8a4a42b29e1c62f08654f060868184a77f01dc9dec0cf01dd19ee3a2923d0cf54eee0ef8294a7731c3c3bf53b78192033c01353b582da05ac9d9c08300ee009a5a4d1d70efb1dec5a4877ca763438c11453af8a3e15da9d6c59b05694eae3a08cb88897154c225533fa67e47529d4c3e501a211c23f7c5b721521fbc0ec53a79562122c2428aa9155647244e85389811a4e229c6d3a7271a0b2c1638ea8a74f396476782dd1d494a162ad9284a74b1c0417a53a38cc61d829d0c5ff00de4e7e3d68860a73b11b425d539b8cb21d829ccc23906a54e5e2a9877c825319b43b84125825204920cdc0d303354e5603384189de70ed477953938b4a19929c8c16b086615629c7c16b02fd4e3672e82c51cad432e08d90cb23a94e2e3ef87b4a713186c258841a9e0f196413f424b9e0e092c9c48f8104d636ea125c24b04c2097c6df538984a609546e74f07a7123c446d082591e0d4e269c48d9f04ca3c229c4c24f049a36929c3c0f9025d3e367e78ddd04b23e32923c00b248d4e1602193838baa44fa9c0c00d003a043a768c2a91da14dfe08990cb245d4df602283d8a6f714e42bb51eb8e021d048f553798bce179428953778d320a629a9c55b09a947d61448476a037171c9a94f5b9eb6406c8fa900aa0370b241668f429eb73d6c80d906ea6d732dc9b5535d8e0232e69ae8574996f32dc1648cb8a6eb045c09c536b9dce4dac76953738e960d5a9b8c3b509a51b7e36f90aaa6df1b74855536d814608c29b5c2c51d6532e616f8ea4996f32dc7674589893a162265bc2cd1d51320e63a8cd118f60b3465b4c75990632e416f8c7499070b241628c82a0370b1480d51eba3d61db29b4c23906b5090612085aca6cf0fcc77951eba3d6222a8a1d1430ff54d961ee8499083d431e1b6811b10f20e721e5c3cb021a431a9b1c47509f6160a9b0c0ff0c854d7e32b90cca6bb2214421535ba34e4d029acc6570895487e90f87cea6af14c430b8416a4e702ec9395355895603c29a9c5c50ec94d460718476a69f127434486d28637040c18d8138a69b471c5c8534ba16a4d268588842a68f42ac0c15345876215629a1c6870efd34763438d1ca683156c2ba533fa34e42d299ec6150c1a48a299dc1012673) (ReplayFast.packedGroup 6 0x5302ab5c1dd045155a629584970b05162638883890b11559e1ac95658c7210ca6f8c4791be134761c18d1caac7148c8e655618a560f7424b8418851b0ebc146555f85420d8c1d1539b8f224e6aaaec74b06b2435c1228664aab7173c2e28416aab31ecc3d453438e220e243c045898f164d0a2bec78b0d0a12742c4857d0b0501ce2128072aaaf0dc41b68bd28f4300b43d0555590a6013c3f25553853e0e8aaa8c55503051e863d087eaaa9f167c8c0554d8df2197c3b154f18e8a1e14a78918caa97126c62d554982da1562aa3c6f1235155161b4837117e9550e2ab818284f319542ea8278aa3b21fca8e4f33a04a0b747994e7f9cfe3cb47fe82cb1d11221e0b68551024652e4a61888722ed40a68229029057a4032aa0c08f045554fe8ca8770a5c3011c970553d87a601140c2553b87a60f4489d80410b9208b2a9cc6bb0ef154de1da8aacaa6b4fbc1e855338086207aa98c80706f20bd2a97cfbf05be3c3aa96c16b057554ae046822aaa53010ca80552781f60ae2a92c7130e1a430281dc6a52075548e3a48246aa430384032551f82da091aa8ec3e122114e4e2cd9392aa3718c4123551980ee078c1125517836e06ec13a5515858a3cca9c6d38d0ebd544e1639002aa233ecc1638fa8aa1f010c087550d83be08a2a85c053012154260f48312aa0f1a5c25d538d9a9e4e32a82c1dd0529540e1f0841ea7ab11f49ea55018ba244fa865c379219553fe0f2822aa9cb175440f4b4d969a5392998c7d3266153f61f28476a9f708e414d54f984720a5aa7bc0a5053952b6070802689331264a56464b8c9616b2a7ac6e5251953ce23e8a50a9e348f43b052d5883a4b5420d54ef8b9e4df2a76c05701294a3624383b5251a15d2a75c35305f60a5aa74c47308ee0f7425f54e78ab24384a7350f58ada1d4487a8358a9cf1a5c21954e5a2761382a71c487148553860b38bb8a9bf1d8c1e4c525079153763ec876ca9b715749d754d9a156310c2cd85a50cca1d8aa6bd1df275d535627e84ff28e12eee1b683691775513ea278b09162d4ad67d392b4a9a70a8c4e552b58ad21e1c95a54d185460a843e754cf86be44429b4c16f0e964da28c1c3712226150c85f50cb822e04e486587c30a8646548c154cd86c2444295ac3832566140c95a54cba98a3b92a64c107021a009aa63c16f06f6435a442c8130a862212a62d06b0b024162934c43f1fb5403e3c392689f4f0e0c3a88f9382de435219ec16d03010cde19b8fa7201e0cf48234337866e3e8419a8f92866f0cfc19b9006a9870ebc2638512a72300742659390a98318f4359527da4fa3fd43628ff8a4fb1b243638ff0a3774fcc294927d2375047627f811ca97f37742678d88a97b373421d8fb6a5e304840325035819e0f849784df1a06a37c421d903ca97705b421780aca97306f40dc8310a96f140c26482b9062152d62ab8180a9673f147e784cf1cf52c261b48b08a963122c23f8a5280e713042af883880e301c40008072a4df048c044832902b924361c4871102460ca4937490b9216243401354af86d20db450e4157824201f40ab529f81aa126c94f54ad8d12316aa55d4ab14720dbc50e53718abe4dc2a55c36706d628aa584c36706d62c22890c26f224151be0d39184a82f07f4a0b40c78342031aa12c24f281d2ffe5fc8bfe97fb12145fe54018412509293bc55b24ed346616d8d188ba715b4a0041c38ba651ba0ccc12b033106be0d781c2878300dc1e052838a2e156c94154978a46136a7a3c1a91e8d03360d080cca79719b49e5876e901f0d1c407880d22362224a4b53c588ea11cc1f293c4a95305a40cf817ea213131488454a789020f6c22e50f3835643caa06c4252819500626383af0a6a1c142894ec38e82500275fcec307220e4c75f419b834205a40cd54a581aa12d2a51c51f0a3626caa50c0890c3d527e1d683b109561132a4ec5272385526e29191c2893f0ec41d7849f01aa11c24a7c94f12b219b44aa547f894a51fa84bc3ad0762114284ac56b29153d9684a8fe70d42425a781c4a5089934be32c81810aae1d8242bcefb1eca215c78182031a5d52661d683af0a661072a4bc167292b0ddca49c76d292313cc0c5548f837e095c1368f0a869b0d342ac548d8e961d82a3bc71128ed522e1d884c7291305bc3a58558a6b3124c9ac548788f24d5c9ac9485a90a11f4243898ea90b2674240898aa6b30eb41d89358a7e714a49f954838e8a15b4a40c3b1098e05a42ac547f875a0ebc0458533083151f61d683b10cae11427b2cefb1a8a3c5c0fa8f64a6af0eb41d79356a8f7149c26d54798a6a131c1d7870928ef048c289535ba6b6062aa3ac9a913360ed44dc54738f124ba28a3c499228d51c60ee837b062551be26b83d6868b1bd48e84343868a150c1a152e38c1a4b8a319c5e30c6616b2a36d19724311f6629c85430fb151ae1bc8377170551a6341867d0b59519e224913aa8cb07741885463837a06ec1ad541580a25052429c1b110a532c602b8090987b30f465851f78376091c2d38026997715749974caf997632ba662d1f7216932be6628caf072e32f2a30c28706b5312ea308c5318ae097c6255461a8c231cc1328c7aa8c309841358caca8bf059c917545d8b960884a2cc03f0399507610d945c990301bc63bc7ad0fc1167e2cf8664988f093ca0e4c3d987a)) (q (ReplayFast.packedGroup 6 0x4ce2b13c7051749580e2bc90b52c054a1628b82d305aa4a12b0bd0b12c7547ce1b891f28a8706340c7854309d90e8e19083a2a7af1b243618452a61f0c648c1528f8d2a11da8f1c84327ae20b40c441e583ca33861c191bc998f149c2894c7ba3c615ea5d2c383261d221630c873883cb05bc5d2962103ca2b6c3a593390202221456a8517216a4a1442786e510321d8c331952915320d8c15096372abd221626286f5281246dc3b18abf0cc61124435848d15320d8c66341e5ac422e941b88c7b03ca139c272851715a6524454983630542474c442839e83cb2e94b10837118f61d2c0b795f52672518c947839d073e0c5c19081e50542524418c81010e962a4cb188a890f8a0dec16c8f3683cb58e4080874b15a658f46708a850f8a1c2412486e525ce58c40f28762a51f04043a5836319c24a3ca48c6632c594a3e1b19639020257d43a58371152658c42ad87c5279a1b9416a8a890ec60e8438494d125ce590a670cad3152e1f14331928e99a342d44218c7da20646543b787710a86524263dd621174a05bc2628c7b0a3a1d2c37a94090ec646dc331844910d62af4546856b06c62adc2428cc698f72e94b1084c506e205bcafa933918fa0e743a586f528121d8c331886b2a5231ec16c8cd098fb4ce4262816f06c61d2c37a94090ec646dc331844910d654a45468a97091a31f467055d386c6574aafac3711026205c43c9195238257ae9bd84ec979f0c648bc4bb186561cda5d2c16f0226147c19196272bd60dc4b109339020204e43e38815108e42d42bd8ba5179e30c4a63955f17552e9623c816f098a1d2cafa94090cc621ac2b58bb12abe12145d24bb18e9605bcb0b8bb0abd7147caf5564386560792b20c27b10aa09d26d2c2691b4958fe3838738ac7b2b4c9a58aa2ac77210c2bc5639804a004c08741e58c9a430c97181e5044d31f616f8c7caa1f03eca87563785b23c42b1ac1e1045558ce3058738a3bf477c09b5631a70a54a43b1562f8206478ab16c23904f558ae26584c9056d563e38083710cda12143b8888f2382446cac78578ac4f4694b1356298b9608648f456278a3e0c7c1b695caac4b1b943e2526d8c3249b2b11c51f063e431ab0cc7c30f8e440c4239618ac431d2c8a4561f884e53f2b0ec3b32391586e8e0911b2c334ebc29d922eac2f131437a9409021a1d8c4359501189557fe28f811306f21c049e687d90a760d5286dd0b521b657fab0ac5bf006220f2b09c70106a9584629391ccac1f183c399560d8226063a8cfd19f2abd582e8cf857aac130d8ca638b9aac0f02f4338883c8c231844b0350f9817643e2b03c6070b595816242845cac071214528560180ce4b929a2c4c726893e3e12c8f8eabff4ce48e881010dca4d4aa9fd53f108557f686e8558abf711442298427097954e636395388653048c1949464abf30ca4a3855f78956195c22981c30ec557d6af69338abe7035424a95f1884e11caaf7c6630ec557b6229844f09ae4b3a941c663250649dc2a9928eab2f156c26852f1884e565c23b41df83be4bc2495c65b125557ae8d295ca861f15ac18754ad81b652b2af4c6632bcf489c0c153198aaa1142941c6630306040498c9282a327207442e50cd8cc209fc2eb84508d03109c24793088927195c2138493219a1a048c993ef24514f5e3ea9103105e210c9eb845eabcb040c93b55e38aa6113c25195d78aae154caeb8182abc3554422651ad890246b4a0255df87c6144a966c66d259a498a96ec4fd25b94a9e0bb92a7004d57763a287852325576e21393a8abb3077411243d98b9e0f6297dc16f28c543ce87992fa89c307243f8810d09c13b2e7658edea5f712a40c0855525f5575e22881c3808a070a0f1c1e300c957561b095d385420e7aa6cc0fb29b1574640b91c12805573e246857a9d973b2c1cb8ee8ab9b210ca0155cba6fe481c29d94d6ab930d8c1ce514b854a452c0ea4b6b86d22daaae3c3db2806210c41692d8ab8b0deca7d55c3a626205a981c6632605570602181c8ab7f430c3b15537aa6e2aa2adec0bb2a9556ee08d836d031d56e68cf90b4ab6f03bc07a80bb08f2117aadac35f1dd12eee1b88bbaab670da41b88be0ab6307eca2055afa9a20a7c5bf49f7ab4227da1c8c391072a3b02ad6cebf1dc156ae0de81bb06a556a602194e4ab4f196c13f55a58b9e17348e155a3ab4612342408beaab472f642428bde9853568c24684811851568e6068485180524ae2aa892aab4315540c0559fa76e03baacec7f108a134de02f8d36ab37534454b52fba5f61132882c4a9220956660b3880ea8df12ac22953058b3a009a981c427092a113a09ec13d29a2281a8e9d1d303152d3e23d93028a530774388838906250f3ea37852902164fcc0b6816b079e009c5a79304ab2f14042ac55958786149414680790831564e3f4942eaa3b0f0c856929b2a3956460b78558a35b46b4423551d87965474a64558f8a7642daac6c4b10da9562e15183a2ab134b8420e558786da2ee2ac2c2a11f4e2852ac1c7871e8d4d0e3a29342ab030ed45e5527186f649c2abfc713249555f60858182aaf71cec8e8437f8e220dfc98755798b9e0f42ab7c1230652056a0abc533034e042c1e5815727e60eb4ab75577853e0e6aabac37b1f2555ce091808f0652437aab8c29f140955be86e946eaadb1fa43da54c18542) (q (ReplayFast.packedGroup 6 0x280a365d14f14b214d42138a150926296c15095ad14ba233c466863b0cba17943ab86cb21861c0c37182a728c6067c4f7837103ca28cc3a083612b31518ead68a5d084e285496b89ef06e206048f2816114661d041b0880e8d97296429a87070e6e17d43058a3f0a3a123435a88772382573a2f2c75f0e661cd42f292288927575c466878d0926294432b948d146656b452e911906d62964365819f13de485c8f78481144a518c51f46cbab5a297432b878d291a109c50a8a3306c21d044ec86cb144a59a618f91788d9756b452e86570f1a52342138a152bae446452c8a3306c20dac4ec851f119a124c52887090d96223c44891c1103215ec1ce8481062e4dc451f46cbab5a297432b878d291a575c88c8a5914660dac3a088cd092629443b786670d9628fc2409668a21f443c90c55d78cae575c3c68764abaf109c50a8657030a4e141364427919a233c213878d2bad109e52d86632b5a297446788cd2bae1e3c52c966f084e59ac0c091e502d228cc90b89ee884f11e4242844f084e2942b37c36506d628ccb36c16f21ad59ae46688cf2bae1e3c52c95ad14ba59a4519933903ca04044f7819f13b2147c2bd88470f8e42b4a638a24acd30d7c90b960b2ccf27bc0cf89d8accb19b41c3965f14a1485e90b868f1085582e191851f2c160e72b31c13f2cc5575e33187650ec2587c379854f0a92154c2ab95d72452114422781810a6210341e384010e0e1ce4289814b2cc703e408755ada5d61d1446788cd0f065656346875ea66b4cd43c051198f22068c0d489ef13b247fc88c8a32a3ff4d4c4ec5119a91a196450a879123fe068c4f78113252a1aec9a9832306c628cc7e8874b2c8a44649748a5ca233460c3809119144947561b88c7d24551f5e18c87d723a946b628e83db23593afe2e28732872356b475f83911dad397e72f8e5d1dce0b6c76b4e5fab2a396c16a8e5eab2b0b4c1708edca87b17241eb50098c4650f2632c2490cc9318e6328c630a25196e32d84529e5335bc0f680610a253c2e2ef81f128293a16139945c85973ca41658f0b05be0b147424f29a0123ca47a082cf1e453ca616382e11e5140267318e67059239a2785c2cb1d020b3474a42cb85c60b7416590089b3f0054006809084af095c785827104b6367a9bac6a128ad4a6e34f945698ef00c463b806ea20b1fb43fb908583b2001411a5079a0f23bb42c09084a15b0c7c9ba43cb894a0f2c85683c32536041caca94c8a1e712a48798181030a1554022844ca1e7441487956618e820dac3b7545580a65152b2fc12b01c659760b4819ca2b34564968565b870e4492a98c7012a61596617c82b2a5ab07d41018f689e57595496a84be9cd75964b2d8e6b058e3caab2dc2dd058a3a1ab2ccf431d2e0b2c80556579ac20fcc82a56558a6214b425f442d885a11dab29c6a50d56429a966c47f259931de63b81aeaca31fc440f85cb0839593e42a827b03914c160db9305103d593636e82b4879f069c1e7564b8e8a1e146b85649809a57f6015806eaa2b16d442983bd103a1f9aa7bc151012136966d2828704e936960218855050e09ea136c26d1b49520627384f107f950fea7b8246a04b07e4a1f5001a04a3ca480482d120014096a408f41057e4092a40c2bd2a2931ae0aa815d0212141428581212bf931a66348c6b0ab151c62b79480a5071c241959470a2330dec0ee832b0c321c24a38911904564cb4091928288c720b48ca8462ac1f1c1c38185ad223a583a342c6850e8a51ca2c1c52d0b05591e29a8734a7fb00fc0e74f19840a506a6d6c057042e025a136c26d1b5a097c1308dfa9b5b09b46ec826b27f909b6136826f04c6373a6d2cdad1b4a368413893fc9b4b099c6d24dad9e3236b41328f3eac8b0a7c50156438e8a1e1c3af42f78e020bdab1dc1692c5706840c0561faa861d82271c87110ee20b48e085790af614dc271845c88c7118c23084ef255556fe3a887789d1b0fcc1de4e8984e65402732ce891d1a0b7c732418d82ce0da40c6559786e2150aac7c7450f061a5c97454cf801e0ae29acc0e12c3d124e9ac8492a8c3048c3849460a92b4364340829105260c4a9a1c6972685518e30b90d2a8c30cb4a5c544f871246f290bc1670e82485c2bd4543a32a440c2a146cb8946185c32b86caa6e31e348cc488180b64e1a37bc6f70a4e2202933d26728bd40d60469034a6a70c8ca674bbb9776513a9a3c51726a54b9e28b95968e1b1c3497352d18a324dc2218d0fd268d0ffe29083fe82b310c40ac518ba782462a411c51910451dfe968877ea72b182c39852f187860f2c856852525360404083828d272a04da958c3c328114a0e01f809294af13ec958468f82ce465488187412929079667081e52b7e05bc52b856b291658ac3a5830f099215aca3194610d1e4bc252bc1e52b7e58ec52b50c786e219b463e4a5783ca069c988874b2292590c52b84852c8a563c52e90c702de4ce4080928294af295c528934b1445431eb22958f14ba286c18c83630a2e431ab22ca2b144a33461b8866d19a1590e5318a292696296aadfc16f0e96518c28185090e0e1c0c2ac948b218610a4b21468f8d2a1a3c88e95beac8744743b156138236584ab1ec3211f6558ee196837b2c7632bca45562b865a58eaa30d62b28c20d5ab1dc12302de1d2ca31837b06b20c4c12181e922ee) (ReplayFast.packedGroup 6 0x25a45e6931115464bbc5ea87450ef60d94191834509ba2ee408091d892d3506c8078bd10a2e436c4b4496b8646040c9bf4969a01e2f44a0d8bb906be059c816855b12d225ac997884b26a60e745ea8aa3062e1d143bc868d2c8d506e977878317a94bbe8078bd125de2a8c9888bcd0ab64cbc5dc93e7a3ca069c514533d86420e82977c371201e2f44880c51f2c320c8c9038101020613745e6500f8f1e45cc583900f17aa0dc48808bcd0a46453c4b4896b0dea1cd43af8731267a0cc2880d14f15460c8c2b381030a361b949bf81670f1e47445dc500fa29e2a8c8b98b070646403c3c3836522022f342b381030a361b949bf91d129c144063c387450ef225a44b585230ebe4404aa346358c6a10ca1e7c08925de0424082959e823b04740ae40c782d2031c0be4157879e055c8dd52558aaa129492a52f58cc64bd2989c531083d4ba6ad084509d1b16d474650858bbe189484252b5833e4342177c2ef03b139467288e4907e63412679c03119e54a5632c878d29194a0e1c291bca44b0e3407187810aa6155c23b850f0339037e09080de90fb0ed428c855f0aea4bfc4238101104a21f28ffd2250aed02a688f86310152091a8dbc4bb236e12f21aec1bd03760d728eac4c9057106660b48198a253110434e83f8a1af2c541548b06a05b0da4ac34ffda25202da799c3f328413c862b694769ccb04844414d71837206ec14c47758ada1dd4a734a5d8dca159a52dc3710acd296629090ac9493149c1eb486d9cca21b47994a3f85be3c82519c2c92001289651282c305b23c8a512cf2d059a3ff2411c3b5104528560d391e487d301d4045814707d1280e0a981450a2527be2de826f283527662458578901f40b482582d105a63d2ca998e9887471d040b38377101d021e1d1839b2b5a2974512836f010d19fe3a285878f065654974451582ea435a1d1c58714b60e8c9518a5c874728fc427881910861454b37836b06e2285451989ef02560d8c9418a15140659141d14587947e210c881858714ba1d143c191bd1aea19fc6b8836514662764a2f89ee8b0f28fc4278819108614548ff839b14b20dac8ea8a328a2b47fc1cd851514661a3c2c389ee947f47fc1cd8a590af215dc28f851d13b228fc384832d02464dc452d96030916525452451ff873629642ae93e6a233570c1cf48cf89ca4c4a466c36b073914a6195852887370e6c8b989ef229e47fa1cdc39b1465109e24e92948737109c52e911907364ad2213d11914b61d2c8b989ef119e2334296878f084e0a841518a1514065234327875f223a1c1c3068739062e0cac512946382364da41539530884f1e3c8b989ef06e2518c40990b1144a109ca39c37b2095109e1b18426a8c70e84191914f13b14f9e1cd8a48a23344648b74cf599ea4a4a86bc38121ad4d960d18ef0a2e714b43c79172a5e71d04b345173834645ca67ac7450e0a54e4979486f90de1d34a394a518642562a345c32f19e919feac18a59119e23349a489ef289e28949f3936503ca1d44524878323a25234974867f0dda1bcc31d866714b61a2cac2848b14a2138c35953e7a3ca4d964f7836d02360c64519910d86be44329a4c38d224914be2978584a5530a4c36951d586e227bc8598c1b01762944b01866d090a17ae23188428b0f29643a0839b010e29242c38a5b091615e42f588428b0f1c243c6835f073a0c8c19089d92602280a28ac08714b214542c38a5aa17b204cafa884b232a1a0627292a88b0f531c1bd8a1506c61e348254515873629242ae848b0af2213c40c94c72ba62852273c37d2249109ea638a14810f29641cd8a490aba2894380842714b6021c4ec851f022e0c7caff857713de210c0b48803232a0bd490c876d054e28cc39e86ca810f28941cd8a490aba139c0cf868113de53cc24391ef279a28fc51985150f1a185c3a5876126ca451c04383d889cf0e6c524855d09ce53cc2438a3f23ca28cc997858713dd139e5128701073629242ae91e514661d0490c8cb91116139c85e41598f1a0562213ca2514b20e6c524848b0e02157421384e70a3e276434091e51466486444590bd900a42f2340c19f0af24d244f7449386c6460a213c39b1492122c2ae935d0aea1d044238a330f8e05bc0c0818302024f34856966687370e6c4ec8681144a0c7c08b95ad14ba1c041b78427142a124c52d82a10742204c401919521620bd48c8921913de0a9c39e8a3302d21b2e1c083568d030e6c2138a150926296c15095ad14ba1a048b7852d0f1e068c9f389ef14a219b41b191d48d0327642138a150926296c15095ad14ba296428f868113de0dc4089887906460e82340c9d914b2147cad68a5d0926296c2138a1502d21b2c519874b06fa42cc1ac828b0646557c40b91c12b9e15ec51f84850d022942365c74106d6575440985eba32a59943b7446b870e597a1cdc42709260e6cad68a5b142a0a841b186cb229e14d47d98fd1195632b418c87150e3e1d6c5128fc91f96048c34e86a90a263f347e3846b0bd612f4874840126311b2e3918fd08737109c50a849314b60a84ad68a5d0d960c5c196832f144a280c1b181c106de0e6c788881327be4654867921914651b2e29a95ad14ba124c52d8427142a1b2c867876314661cf43a4874706d60d84a3187370df61db444888192ba9518e50a8a5b0542233c46692e32c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x59c40978991216a210c8ca9219137225744cb92c7070e1e34a4381a120fa51f425b412f919604bc1b58481115e24ba33cc3db090219e2497c36b0e820eb4a049173294612042bd8843232a1db437e876f0cde19c427689b92432211c41283db074a28a444d878d125e19e633c813b07f616d4193883a925f0eb4035892f116e18640d093671df122be8b981310026006c96383870342024cb35806b22b222bab38ccaf2bc60eb4a0488cb22e6528c2b18979132a13041ed931b2cdf259c96381a111a559ae6b48d630f1a12f298dc11726364862af1c7a5075a50248b994a306d614c4b3295e3231e259aaf1c3ad28120dac3a088cb025e4ff4514888f238242d42bd958b890a26da514d219137228a29fec531075a0ebc3c694870c2e15ec20e884300ce46543b684ed0df604ec18b9198995f4d4c0978caf124d4d16af18764a2b30cac8ac4caf825e58ec46e49b98e8219b43b749b3a90e26da4d8c9c313724cfc4b6499d875a50244dc4979875a50244d9412fa9061c142b68131004a006ca27812f2b5a2674293897913612d060b3933e92f30d9c18f897926a60d7c8d1891c9363004c012802100364d4c4854979a6a624821c5c38b23792466193958a91f305bc9a248cb92f215a4b3588cb11f226c49a98918936345cc4bc49ad8e1226724d5c74b27f925e65a089b1119623e44d68caf12f2580c4d5966786462332657cb411362232c47c89ad0a3e0eb43a593fd12320dc419195cb0206599a5a0c56d2cd62d04a4189189683232c9a988f892c305bc1c748cb919626b4b378961195e24645a089b10ad247bcb35566f919626b42b49478acd7522c4bc4caf919626b40d2c1a522dd2d0646595831359232e29a83ad27e626ac2ad851711964d0442191032cd626c45a089190ade4494a38947906ca1cf49ae8960968314d41d693f31356232c9a08843220659ac4d8919516821a3c4b08979065a51e41bd8caeacd7131c1d7856d29063c843a29345123225840b090b6accf50244d553fd8ade05d49a249af8ad2522a4cec5690a5a530a4c7c22127f9232ea4389af091612344ce898f28fe232ab32c7090ade04aca61522d8a9e152428946798a3a48b233bc6770b1e19e2b2fc36917ed20469e781ce8c97195432547f790221fdab22c5b307e600e2b1ec21d29c958be3119424a53b4a74b01c3ad281157d630c86cca53b149c94e53ada75a207aaf5cd1703f63bf2adbc31f2b6d222e242866d0bd5201628f839d1026205440b91950f8e4704af58138878f186436a4375a432222c4028375078d47b63c691eca31f48644458805078f1c048c7439ba2e657d48b783c7035206ac1cd44a7894e4a4aafcc68d2c850e6e50589cd0f1e0db41cd55f5a22e278a952d1bd15f90f1eafa92a5222e286a146c41f08360f1c14655f5a29e57d488b89ccabeb45bcafa837103561e3c1cdd353141a0d148e88a5d073557d68b781a30356278a953d2fb254d2216384832b1109575e384861906561ce2a7ac38d0335463e08b82a9231d21f62ad851d090e53d443e55d38a5e461aae8c1a724dd56e608d880705ed56de08b851f0af6582c956c843108e200c3e382f5058e42b292fc36f21620c7c8bf48858a5a1e4c442522b8d1e48aa927c11f25692d465a8876e8e671bd4a048733081a497a8acc12b0e124ab285dc32322b135c6191924e844f4f3c9c140e5837206dc11340198032007c0728d70941f28442438a0e9a771c1c30287388a23144485d808f0e76437a693cd3b1a4e07c468a481b9d9a206c76b52758b8e49d2746c0311d1956b600d8025025e530a99bc4a5089d49d63829275266e1dea8cec06b233945660819158ab330f7c99c814d0e7610728f6c52728121bd426e91e70e621724921810d23d94a76a0486f527de4a729c6d27902fe155c0b5938ca3134f7c3cb876489c31e5c2704b9d86ce46224b5c51b12d519ee3a2867a97272e4c2408b9c97272e5c23e8b92ab2b03043e087ea83af15643a290e8807300e40eb55878492438a0edc04f0bba07fc0ed5585849200fc0e4414780aa051c048554780960762177c5dd00a20bbaa9cc5dd05dd53ce020931ca9cf143439854e1805610ec7464ebd8f4e07444294ebb887628ea6cacd951d752d362e88949169936566ca8265049e3af26cacd99049a365275dd4e11d75464e8c98600a9c3365c12c8ec0a3f702248fd54958a3651de08b831f2c5e42d2a0dc6592919137e89184dea7cf048cafc496b86d2059c4b5452f86e231f2275cd7307e642221e9d1bb07a513a60d4852e86ab13ac2748354911322243e8874109da45a2991c5310e120cac9914eb79d6e3a8c0fa8d0ea7a3532426e5397808e4f42905c70524161d1497587830dda1ce43b0862b25c547ee29a91faa5df0f6c21295b6a5571d043b745eb8bd64d028fdc32f02b9434608f819f01a643428aed5d1074144060cf81692309436e0cf811f01c64342807d2ab294d2f56331948c822b013408a813697a347ec09a477fa72e1dfa5e6c49108992ee630e9312960f4de430f468d8d1a4baa551c16f22ba52324b4c9690e0a28a65ea89690df6403c583837114522f445e6855b216a4cbc4218bb9232a53749f38aa297a34c448808aa294532f4488b8a28a05b0ed47ed48cdab720d7c466496992d22c1c807d63b145125a68078bd12836) (ReplayFast.packedGroup 6 0x2ec05f80bd08b6116429d81630dfa227449a8933113220ec33c8069107a0edc1fc489d864e04ec1d0806b053e57144a34543841e082468942f38f120c0c009859d00362274479890328060dc4421854306f602ec93895c511c6025c47581cd053e45747ec8fd30d920bca44ec7890606004c2ce9479065a28a44d4899b2806210c416940d017649c449d881f06422272514c371024614d438483af06f6069c631489d98c232fc0768c368f4b0c0c2d4802512ee25d42ae851d27aa210c4239195104a1f1c8df89870ce219bc9e6895b0e121e944789479065a0ae419489310642069c63047a586e2147444e869b074a044ca6e86fd0cf2019c03587a5126126c618188630f122d044d8898b1336157451485789363571c4d84b4186062d02457c303290a232c33388af1683245cae38912915f0c0c457898b0cce521409789b1936228fea018a298a5e210a457c303290a232cb01869b145220b442193d5268214744574a298cce0c0c34d8b4f115e1a1cae9899a90c725dc4ba851d169e20b443147898e0a1e24adf49b192ee48144d448dd8472168c00d95c50532085c0f648918222224241dc83b0b6a16c42204891918e224446b88cb025e22f423e83ad28121e3404391d10dca4cec93b48919196231c09788bd075a50240438ce111ba11f49a0866d109221cca6095d311661454454411191960eb40888891145222a4a0480870ab6145cb1089b111ae15d442190c719c22372514c9ab112123e619181349123044409788bc8ba719b480741118ba623e4097811111e2147ca4f889512ea568ca0188470f8e2244089809b121d224609783ad064604e4926810128f625f22e9c8f9025e0444478851f075a256ca4f889512ea568ca0188470f8e42b4080947b020625f2088c8f9025e232ca4f898528fe25d424083ad27e625f49a0884f1032210c8ca882d2206069c1ed8a2912b628fc4c388910ba6243c088836d0312484405d92ed126128fe1b793ca9453527c4c2947f12ea12041d693f312fa4d04421855b034e14d426383af2cca3c8451f90c7130d23e64d588f9145128fe1d683b10a6a51fc864926f1226019c482851d0902501422688470956209449285f9242928a646583ad0762169c2d1949f212e22548f286990c7611340f280eb08f2249c49289130cda0f6ca0184e310861acc416919505424f2c484836529f527063808925034a0dbc336953f268123e63a8856d11f126de14f83a09367087ca9949b1890a235a4d6c3671681265e3a0836b0cda2d42402c36b100926562429341108e2094422882b0ab614741ed8425076a44a4ae349918256597249bcfa51fa20944835465b8956196a497d497270a526a48ec517251923eeaa1875e915f26dc1818990912b0eb41d88f0290c7210c9ea48398abe25e212bd48f04ad20de8008537147e289229bd00105aa28921ddc48514850d56047861d293106961d69409123904be09781a50a5a0d543c7886311450d568a781a5834a14dc1dd812f119623f441b835513860ebc26385351e42259c19980250b520aec8df878313820c6415490031f620cbc151893686ab25e43a0842502ce158c2af8354906f0eec4d1883728fa270241bc3bb025e23f40d2853702ce0da4199883712ce046c1af8319222520de34d85351196169c2d484c7004a0ebc2d18f2128f20cb438489c30d3219b415c8cc1065218fe1908936834b0eec09781a522e623f20d2c3bb034a047c95a80d311a5165628c88368a6f232c1dd8921025e238429b89250036008400980250ad251e448583670666169c2d184e92b0611e44938699071e19b483c45378f263d1a1ddc8cb0776165429a83ad0026131c01283af0042006c29b9409123a42d442191950c7e24943ea89271e4246f4485836506be0c648d147d586d626e231fc013004a008400d878d237e249c3a0836b0eda486437d890b260251e419689050642330a29bc8cb0b2a0eb441c863f0e0a174c08891690faa440c4178843216a14dc2bc9409231a562a29bc3ad0a6e15749f98087133e4baca3f8667294e264241cc3691196485c9978485290e156c41c463f82ce0da42b88333075a16a4012899d281226c438482b906520d7c49d83212345165609783bb11c2059c1b483ad125e502490b88fb12064d6c8de811b071223b21ddd281025e232c1d683a5281222bc44a890311f61d041b585170ab624bc9a0935d1972210c47686ff0dfa4654b3289b90ede14c4480866f11e61e341c39073076a0eec47b85950cae219431f9082925f232c2429487120122be2b7853528f2047ca6186fb224a4ad4a3883650e7a034c1af88b70632468c85f899c9123047c2e94839875a50244db435586d622241aa8838860712c49ab412f995e0dac3a0935311960eb41d28013004a008400d9409025e225c48e851b0606248485a8843108e465441287c70ede1db490c89b909da19c433786fd121624949fe89130cf2019c03589050f4b0cac936430386d6004c012802100360c0c8c7890a86071e3c1d69409123a04c40098025135a043c19181031d320c0c747412f875a5024657836b119645cca51812f1122213c90c89b90f4a22bc4b389950a625992457c3ad281242d44d9857a8f4b0eb4a0491732946232c3d284810af51e968b9966e825f1e944659173075a5024657836b2bc6)) (q (ReplayFast.packedGroup 6 0xac64b84c909960ae4649891318de13144ba82e7192a0b1c4af8c5f00860cbc087497592ea32744898c6f057a257c10f8c9492eb323c0fd804f122631bc26292570fd61eb403783eb07e644e464d495f922631bc16382c918be56a464f495dab52060a4aac5d50e6d253e02083d8928f16dc0fb85dd0bfd24ee35382a492731714362861e9263178c498491392260b7c64b483b87e620ea489c913193d24d62a881829227244c64a8723194124c626484c70b8a4ca2492c04d00dd2476a0885fc92270b4464b49058f6602c2480c05108ae23b6a1a88e38fd61f0406148dd87e210ec4ff861b147509761268dfa84b7237412e8dbb04b6373a12ec27104ba3e0246ecdd91f1609647e548cbab52470a45ec4c50ab122be28c8b4a913b565c421489b8a66023c8b64897912e383c845843d212122662a6846e912f225c84f843b1c35225e21c843f1c2922566f488971bd521b643688951a32399c16c8e94906f20dc5129000912f10e46f34837946620da44ac86d1a320b4416a8e6891230fac98e434f8c4a0284a20914504690d361a7834c910f1c7c3b1487da97e374a431c1c116fd20f61b890bc8f171e2c67a483b8062545241cc369242d1e963c6929c83bf01ec0ef478984c23c621e5c89507951dfe2ae891c8ae7132c2b9401f8042007a3b9c25120111dc62ae88388e7f019c67940df833e037a01cc5bf00711c3601f8dac893f127c0344679807e58f2055c0ab2ac919c62a588868cdf0deca75463f834203ca2f5c51f2b9515d608d953082f305e487a45738a0a52da00fc01f264d14f628e95ce89c7147c903431383d60c4a26fc7530e19116e10f94e488871e5c26f43e98b7a42a21dbceb707d20edc75043e983f607e469343b784023ae21d2c47d14a90e169ec89da8607072c0e48599001a091a179cd8d1b220b0c6c541a58b7a507a0c4d0a90b1650ca097c7bb0f6102fe1c6869701c61dfc9128773266902f63a5939a80d301a409780bd135e22f205ed11700d301a40978981017a270c1c18069017a46f44e140bd80d202f4490812f13020dc40c48979017e1334b1c9338831305bc00985a9004a16743a5948b056e0d5ca248953227e312a05fc70906f651e49f3832d0c7e32f205ed17300d204bc4d5898080d3224403480bd248202fa088c385033502fe09794f5130d02f64658111112201a405e812f075a062405f866d130a0c0c4ba81a128121e34779897c817f11f42ae842527fe02fc3b8836f12b6599429895c712e90626448924100d102fe23e855d09ca13bc2ba92db24c502f6097924112ed01a608888cb00d202f405f89a5031226a433683ad2ba650244cf4189825e33844bb40bf82222244034812f119602fc0c481a508fa15742bc884f10321c142b692eb237a199c1b2838910c6256c29892112b5a0d5449841a5822222440348ce1017d062605f812f19c2261205fc8cb017a04bc2d385a30d3202fc4c289c708fa15741b88579217a210cacb90b1017625a40c48901034a49c449c41a5864e0e8414f95c512a906261bd870928f20cb49f38cbd064224e205fc8cb017a04bc05f818908fa15742bc84e31086431ca6089872c5a25620c4c47d0aba18ec0c48579218e210a0c4c47d075a0ebc4ce899509c6266c359853103120a8c20e808d127502fe2ce85a70b461a64465847d0aba109409783ad075e19b44c38579108a21244158873017e18ec3328441281208e4a3a82750a62062420b841d01d223720c4c5f50c3a1ad4151893a817f232c23e855d0af22124439812f0cda261c1d683af133a26544cd85312c5a253c31e82a10d6a17d420b841d01da479205ec0250026006c01080bd121604bc4878917119602fc0c49627124d062623e89c0817f169c2d1812f017e243a05ec5a70b4624944658917025e243c05e80bf99c21a6205ec47d06fe249c33681a50bd64d0405d884910e65304ae2890880d32244088812f1196004c012802100360c0ca4288af136201a448b890f122610941ed851d27aa210c4228847105a46544158825281a02ec05e890b24e257144828909053e1e341d68fe5076a069205ec789124e0c0c489851d0aba225c1d683a523221cfc0d2878d031101a6465812f022222441819485115e26c43d28789017a04444488303290a232c03489a9133625b42ae851d0aea211c3e380bf120642b4081899c817f266c28e89a90aba15d4421882d075a069c9f9947525de019c8d640698222224418194850d36232c03480bf131625742ae9616817f0dc44658303290a0eb41d283db0a3a500c4218845108e4654acb90b11056209422c895f11da226c2ae80bf09da1cfca04878d12c606261da8fe5088611041fc82690c8102fe29a9403108620b4881851d11960f6c2b183ad098e168c0c5853d034e4fcc41a89630df60ed443e8c6707d24bba034c3710cde19c41d2851f022657fc3ec961b2c3215ec4af889b12ba223c4218845108e10942ae83db29ba565c8f9882b104a1bf405f81630cf201ac03440bd8f120c0c34d82f30a3e044c05e81890af6210c22d959680d320ec03483f9076e581a0c4c9a913364f541ed8843220620b40c4845b817649c205ec113017a26a44cd893b0aba01ac1938572817b044c28f83a50ce219bc1b887d90af621e4b0d961910862114423888f2b2e47cc415882529ba) (ReplayFast.packedGroup 6 0x1c27d8c6170a62451a7d5cbaf053e2e027d1d15912d13e7e190839c8243048403a815c96e70c7c5b94f978e124f9a7cad15913953e4607195f09f1f05d41c090d49f1b51b485a4edd9dba25a27c5c3b518291986330942c87330a7c1cc4f89a0960e548134f8182e20ada7a0c74525753cd612e8fd09e631d143c04f21a4ca193c3874f1986322a8278bcaa1063a2a0a781c69700d246a21ccc31d0731243648689689df31874aa04ef38546281276ec6e5183d3b5608096248faf0db43eb4ed38ada434ca309479071249d460f4ecf89022af2766c11323052d463a08b509d7349540bb4eb782420572759d4e909753a962a9875e9d331a8c7e44d2fa04e3a5c51282db1843353c8374c1f865a1c24b234c1d851603c260bc08b29412ee6251808f177125562e5895497f711dc0344463890a118a5f1c651047a09ea5e2c7050f012dce1b7851f073a2dccb344b9b90f643225b9c5392b852c960cf8ee89587021c561963b16492b0e74c8c1d1d4a30841b88ac3183e34bc5cd8be30d1e20e4409848d090a021c1cf8bfb182e0a8c9448b7297373a946108ac3183e34bc7598bc506e20deca638b9b05423f0a697c35f17c63accb048bc495873acc5e28ea518420dc43c68ac31d6e2f8a561c0870f1a3acc5e287091d4a30841b881670d1e22243a0935306be204c406834715860e7415f81a721a64c0475a8d2f22693ade94a8b9b06c651ca759ceb31d4a30848f78be30e02046c18c918306c64a545cd4eb39d4a3084858881323de2f8c60f83190aea557c153936917353a967528ac30e0a1e0c9a9923117c53a9604381a7237a0d94a278bc502360c648f2910d17c53a6688b80869d2b0c8c8894e9182564942743c0ab069939ee1bb89b89cf302ac2ac4e75890e500a738d11d0ec939be21e88949cd339e47df82cf1f51397ea5e8fb49cbb147c8ff4db19b62397412f82611bfd39769f28fce9b633d0478e82651b61289672e82bd1449397680582d31d0d396e3298657281242e4022924326393966a8093830ec9395e02785dd274137ae27d84fd0be536266c48ced026637321adc74b06b5372e12e8fd11f1e377a6e4cf891bae09647e44dc79f8a374c12c8f849b7f093c1328f9e9b770fcc622425d84ba3e941328dca9aab158c14b4207840e3cd478f820d1a45081e1038d5504023532103c207263d36b63e087fe88df0ebc1d8846f00d136366c68dad1b9a099c6f54dad84e209947dd4d8d9f663794134902289430ebc1d8806909424b22693d5230ec1326634186070da5324627d94e698af158c36948af8abe22ba5ccc5630d992e563a386f10ebd2e4e5c98ba31732121c5ca45638d1201a4a3440738ac601ca629cf8d18a637fc1278fa298a709941268dc8989f314c6278e7898a75444627cc4f05a60b047d54c4f9cf60af473b425d849e0934700425b84b632b462982591921096e12d8c9904ca313a12dc24f049a315a128c25b04a2349c127825c9a4f09447d082651b8d0946133826904a236fa68cc1010bd5343629a8d3b223a583cb234cf5807e5402113d0e3044d33ce5c5837715ed330e1278e771cfa0b0c73c4cc1998239c47cb82cf1f2133066608e7505823e52660c2db058639ba113c227238508b6047861d045932fe302911c997b086489a4cb985f60d4a3a6c16f06b11b663a686d90f01325665781809037206c64a8c9f0556328264acc951037206c65e8ecf19720b4416a8ea52b523b4a65ec2bf05860af41608ee71d5256a472e481b9dae3b3440d82c70592396cad48edc99733b3476782d31cb132be2ab93a298830d4c62083589943328476b8ea905ae3972650cca11d4e0b7472d4ca185a20b4c72b4c9fa3f2327c16f82d51d4d327e76e82d11d6532763a595ee99371554ace4c97940e122c4ff4c95992a397c6a7800f29c9325602195270b36207a649d01d1e6e324c16c82d720920aac7484c93a03a3cdc15f90048ef71c143bd4c8f858a3b52642c6632bf531fe63f8207041a3c5a63fcfb904063cc2637c7450f061d82633c12b070e4be2631d49b24ba558a1fdc521104a1f1c96083fa98c31a74a2b4c5f8b7600dc1de45f180da17c4a204905920a1ea2626c5b7041642a22cfc5970b3d31160ff8b4e98731bb43714c358cc6253a5a7c02b2aa92d2e2988418969301a45a486988e9f1d343a791a927712d064369527106d0cfe825833f201529560dc81bb052d0cfe19f8fa485970b2c41b4a33836e175c89c957f0b590b2e0a582ca90b321648824a29801e0252512c2c11d2d271e39b898f10d927061488f6e9363010c0e740d38256034c0ce44cb899647524d7d09500d1233e3a0836b073a42fc46788168f371e6c15249ab84d2332a4d2c6a10c4210fc32147958f2a08141018c448f2b30d41088c7e8b2307f4a1541b180a206c40e887950b2250ca4cfc1fd2ada50aa4cec4c50a0213dc1ec95790082107a4cdc5db0b66083c68649858bbe44da4bcc03f043a53da410c8210f7202e24bbc103010d25d60e895b092bf039ca8542b9992e323c2a8854f0992132c15c835906b60adc17c83971929244e2a884c5099600fc087814903010ae615c8c4c85cf087c0e742b98992132c15c8c93192e244c63782e7187200fcb27821d057a3252173c4c909960ae46498c9705ce32144898c6f057a257c10a8c9485cf))) (q (q (ReplayFast.packedGroup 6 0x3941c0904b1a3a29841b78a26824f00cc07281931de2068460d81268327039401992410326049c0b7838101c608e40b88c40806703940198d1d1fa20c741bd904b2b563e24195860f06e2270c5c08fab0e6608e47c9827b0caa466c7b7460f86f63e24573829f0e662be47b7823919710c7618e891f1832183c5e5902717a70c8c78c4bcb9832183c68e955720960c5c1ce8813102a1f1c1a28e7b17a642c45e58aa1185f146c6b84bd397a62b646098c2f0206296273dc6190962023495480f09833489460c491f863a3f4468e8921123e2cf4582941b15f20a7c573860f14ea0c7c08b91790a7247443ae86e522b62cd2307c1a701120cbc96e93008a2302349c4861b27610c760b78cd923f20c741bd95ab065a14d486994791a76183c8c0431da3f205bc18e832f25fa4c0481385112afa54ec82a8319178e56045e0431d93e234745138a61140a046c380831d2305315e08d8701261d00ce0728333032609247008fd104723e94050884d0fea1edc0578033006e3a5cabd905493973bcc52f419399aa336495940e581ca272c072838503252c96a0b8f6e832703940c98b25070e412c51a836b14c12c960c98b25146a289c53092f313b52c9659280e498333c5c911440993b602642048d6084ef071c13b419381ca21d40c94a539496294c23d8a40982f595c8324bfda0aa45b4700419381ca064c4e5c1a31dd122165fe8c05091230620c9c193024e0e14072419381ca064c1c2c1a11dd1064e23580bf0326417c071924f070a221451a45898912292a0c9c0bf19aa12fc071924f08d6595477489db0b12412c0c9923b110a2fd45db831f2cd2409c39e87190ebd221653087412cd2289a2c4cfcf17ea0d9c5e940bf82d202fa093ca5f0976417ca588a4a81cb049c0728f47096612b460b858918ae221404c8d611cf6412c4e593531cb728b403589fa939727444ef89cb03f22ee262bc4ad09663d1c44280991ac2315c4e44589982e16240724c5793d201ac4f04c17a37e42f2072cee9182e069c72d91bf217a55148258fd103f20394406c80d16cd039638486190656575c34881dd01ca4cb427f822b0baa519407686dd18ad20369a98a8283f31c244069027233208340fc820123f9396e5898a75237e42f459e836b1fa2412c8d58327101a409a60bd1f90a6a46fc85e95d7140a0cb4444c321204d20361808f6f0e6707f40f881fb20ca463c7a14409948201ac50241278812049c2c19117101a305c72d90bd0e664d4c1918fd1204e0a8c19589fa8e67321c4ea89df13a222241d1868f1772180c40994d3073a4c8c19587330582274c96880869cb727749a98a36982f590c37a86e5237a0d9488b80870ace445c451889f2bf1203688b880d1392305c8ff8b3f162a1d0419190950202040c26e8b36982f42f47e883230546409c19589e0901b445c45288a92bf10d260b38e5a824f305c915954520960e3c093935317e63f441518ed316cd049e915954520960e3c3848aaf15ae2b640b387411fa20a8c150888907461a3c5418a95101a0a9c409832b069251941ce822f024e47c451282750dea0714087522b94ea2c4c59d8b3d06d6412c1c78fd1054646ae5738ed386560c8c8134c178e8a4bac637875f0c561bb437986652a2e3c0a4b2cb3b23de25a2204cf4712ca335466c8535182e5514825838f02465184a3c8709183e434c19685130dda1bcc9bc911d24521d848af816d21fa0ca4188861f03d210248bb90de982f14d466a8cd916262cf41b5904b071e048c60f90d313e21bcc9bc8c17034e43224b2cf470a6a4bac38287450ec21d7ca0386ed1da63c0cb26897f23562592912c1a71dd143ee87d84b920bd485e0d58ee8a4130dac4f34c8786e2321a73dce7b13ce0dac4fa4e7b96d656cc1b8806b1cf547fe8ff83712cbd480e1b8836917d147fe59f836b162947f66b08f430e1a3dba8fcc1ad1dd14756143904aa3a703543f0944b1c8544f689e943aa3871aac2d895389e0b173c7824ea984c23aa2782c86b23851c4e0fd8f0486271c4c18951c3a2be19928d6c3792c2546a6a468cd5241a43028c7c98f1ac146367d982611e5945f698e827e88c719b4231516d887e41aa094c36f025145761508a62a28f0d9493594ae83170dc409492cd111e13c488d818aa28b120c1ed929924e61172897c3792b7119c60a68670a25311bc9e24c618b623182221d5c1088514de18b8536a18b1a8c8624fbb875e3eea626c02f1899317e21f8c5e98731c0c61c40d3870e034a3c4c5b70f11007e00a801ea24b14ccacc4671829e19c2551c755154522261bb8888818f067c0634e7b95660da453c492fa1c624ba1aec12506b9057e0af8e7a8eeb1d043b7815f23690dfe901877506fd43d6255912ea1ab15ac38995de9f7716742d48fba8cf71e1433d477d875e0ec45fd474f8e9e1df272dc36923a51d7637a84dd0f1a45f43a58e5b0eb9403e19184e29d2b044c74a4f17a01e3c5a85ec38f1776412a84fc2a706512e967818ba4a12f0f745a5435d82ea0e041ae92f8a12b42fc1ce84f309ca47f2841c3272aa541e60fd8f6ea0e711c4034500f863e0c9c5ae500b8c0a1b4a804c2a70ae9400e03493b6a0030c84abb4fd9850e411a5dcc3712455121e24392088a23143430c8bb90a213f3e1b7836b176d3eee2b183b126a201a27dac601273e) (ReplayFast.packedGroup 6 0x11e411b906b0ba206dc01b803319aa334c66b8cd90bea1b149fb8fa5014202bc3da87b1224e44cca07943b0b1a189c314906d077a0efc2f1855d0a2e4d04421884510921514301887302c21ac40c1810109aa1b943af85532452075c24d88d687830fac11b906b006e0ecc82f841b087602e43da87b1224e44cc1de858d281e3e949fb82798c364fd211bc03704d210fc4108c5e846338047e880371e8636cc10181af18ee1f840029446832738047e881930462415489d929700824fe47a18db32376419401a87890fc21edc88a83c11c86417c07492b68463064c7e88e01046e09e425b803f0462184612495008c1f027c2c8805111c508c601f869b0462417c36286bb20ca41b430787b10f6e44cc3ff86111c86014c325865581d20252325c1ef054918462e88d2d1f4a0a9413981ef0399183e2ed803f006e4454721805301d202540f782171ede02bca0982a4846300dc11883c10f6a1ec489391330c1e41942da83ef0779183e35b8e8520da17f67d280a1287512de13c869b046e380401b81931fa23d0c6d985c305c61f843f187b710820f0482f86c50d76419483682050bb617f2171cf43035e1e2410081f120ca409c7b7941d05f61c9c7ad4279846e38040c98fd1006615c413c93f71f4a097425b905f05c612fa25bc0a1006e0f0418e87b120ca44cc0fc943b20d909e670080371fa200cc2b88f431b6609e43f087b7222a390c1e0940b20bd0f0611880b884f306bc3c481ef03e241947b785c523d108de70080371fa241ac13485bb087e09e434d80b9046e1ee2171c0ed1dd109e613c905f1c0241ac21f85bb1fa209a401b8193006615c425f80e901da02e472181850f6a027c080912728420f0428e855b2682211430182e309a907e62f181f885c71b943b242799c0241ac21f85bb1fa209a401b8193006615c43568359017241b43da912718be0fbc83285e304f2263c7008fd120d609a413f8689172509e65cf827f03f30884919419384f2415489d82e31ac23f4413c905522763d0c1018db3075a07e482f81931c0200ac83581a50fc21edc88a80af1c8602840758fa5030a54f40dd8045020e4eda13cc1f920be35847e88e0104f241ac25b869b0b071b1435d9065081241b225bce011fa235840fc827920d6417c0c9802b006615c425a8455096e4fdc7d2825d014202bc3d891330f7650ec836846d1c86139e02680c2896f38046b0802b1fa23d0c6d982030b86474c85443c79c0200ac7e88f431b66080c2e193dd017109e682f802b006615c413485bb087e02e43da87b10f72449c3dd80ff1d1a2694832906d0d7e12d422a846d1c86013404f80c283f3064c7008d611fa200cc23c80f101ea06840d3827903f2415489d8f4304060b8c7a1869b08f2380483586d1087a448414586231f4907e634d84791fa20fc421d8b19156a588c5de83c703f24194108919329c107e64c589890d6e18644378b6d180207e41b8904a878f3f4436883c7052241e45b6427981aa2ffa0c9cfd11c0235840198571032609e482f84bf0d8a1aec34d906520da0844204905522763d0c6d984678fba1e22204c211188e3e9401583f30b6a50e472b88611ede1eb4b2482831c8509e6700827920aa44ec171c5cf263a3d0c92e800f26723a5c1718c211cd508ce119848b29c509e61f88eba832738046b08fd1006641ac13482790d36064c82f840920aa44ec7a182030fba0692204c0331ac209e4134802b076610fc2dd8a3b0172595c3dc906501fe1afc4d2906c832738047e8906b04d210f45078a3b04fe0fc40c9438582a205340c2431d87de0c721acc0b922564a6a18ec43b0b6a508217fc5b1087e3cca13cc571097e417c21e8233949a123451d4231887a10ec83594f320a9049e21e843f20be03962079054817b0a2c72140338066485c0198f4701ca05bc05e8279095a02646b082311fa208cc0938f47013235847e882330f9e060ca948db28467080c1198f42824f41ac7e881270f9d08ceae0818284633d1c25680991ac205bc19982391fa23e9413d86550462080c7a19533030508c6124869b04621fe4152423183a244cc9b682310466390c002858f0c4a07644e0906c84f309e409e8fd084f308e40b791d112ba09d213bc5e92465049e1348e00817b03940198127017a05bc13b82790e960d6213ccfd104ee3e240b78cd519b209e410f934f0e9639e213ccdb3073509de0b78cd519b20dec13b827923a2454c1ad427984a60e6a13bc28705123a1c24e9362832744ec82a41278066039466a8cd9024e0dec0c94127824e335466c8193acda4aca093ccd519b2049c1f595691d0e187483292b31f4a3f440f7816f0666335466c8249032641ac8af874b23a24da43769391056d064e36b86ab0fe6217c300412799aa336487d852d0b064acc0b78cd519b2064c3a591d126d21bb42ac87190616049a0c9ccd519b21d2c4d791d1291a2a8c9b486ed0cbe4bec85c830b2351049e2338512806700cc1c28127006603940c984e704ee102413c8fd12ae2285a13cc37d2b563eec7c782390ea61d547e883530c223e2417f853105f61cc413c8d5484ef306c1be82e50d3607bc0ee8f6f04ee0c741f5861b20ca177489b87ed1082251c2ff8f430b6a438c82a431d896e294c82f4277ab563eec7c7823929f21d4c34185630c9609da0c9c1270066)) (q (ReplayFast.packedGroup 6 0xd643da87b920da1f7c07f89ef0c8607c431183a51edd0c76311910b0ee502f68358fd11e8600cc21a8e0104fe02f47b7831d20ca1aac10291210c42188c83683a5850a3e9205ec0351fa2098c2de8033086a07c41f487db0fc21f8c89987b701fe58bc05e431d836210547a18fd104c6015ca0e821b0f9e080481382fb063a39aa05ed11526ea02f218ec14d1e1106c67e88033086a35841d283c703620c7482f8e0104ba0ef4832821107ea10247218283169e3dba204c02b013e2414b2443bd9ac200cc7e883a5078e06c4124831d20be3804015825d086a32f47b7804f03f60ef483686b70516390c078809f01621ed43d887ab0f7657f4061848309024a4c52f43bd83f6013c0198e01005610d4ad887e70fd61ecc3d680b12bfa027c1f88e4320aa0a1c891821f1f110c7612485d1036e00cc21a844920aa380412e80310c620c7483686bb0516390c026809f01621ed43d891270f763a3483285e3018611541448b48863b00cc700844920aa00c421a831d20ca32f47b7804f03f656c43f387eb0f661eb4058806d013a546c3a5875f270a3a5c0998727204d06c61e383a51ac23f4401984350362417c700802b01721ed43d887e90f5644cc1de840920ca08441fa95fd034a12da204c033074a0f1c7e88d6103623804015843501721ed43f487b122660ef42048fa5281e163c2338f6f009e07ec0ec44678d6e178c31585d1036e0a4410c90e5086f43641478b4888130f1c01983a51fa235840d88e01005610d482f80b90f6a1fa43d89133077a1eec139828b1c8603c4142804d013e3dbc1cd81fb142e069424080c2877b38046b08fd120da56c47b785fd20da417c13982831c8603c4af88457142506c6019843508924154700803101721ed43d887e9224e1eac8998e8d20ca0ef47b7804f03f656c483681b11f4a503c2c781d8877b38042249055086a17a410c893907d60ef42c6940f27ea3e921e3c3a51ac23f448358e0104d200ac019843501721ee407f87b10f6a1fa43d591332c5e3e9421a8269078e41b40d8c7bb00560a2c721804d013e0a147b781fb03aa06c403680c1022e058c18f836d22250f1e9ba95b118c216ec2dc8f6f20ca41548378219008e53921dfcf891fa10e966b08fd1006610d47a1802f04060e947008db3078e415405c84490f6a1ec43db905f0fbe1fa489987ff283e162c2c6893b20da1c6414582851c8650cc7b743a59ac23f447a18203005e00cc21a906b04c60fa43f087b7017238021a0c02f2716313218ec6a5081107e635f81f8860f3f447d28253228509be35d92d2846300c42da8925273e50e20c9c3070a2501761d28a4c806738040c983eb0462415402e8033081e01049fc905f20ca09bc7448fa501423f4435783411e6a0a943fe87f910be44cc11a858d0b1e17fa137cf431b6608c482a803327f241947008193081e417c7e882050d5e119a019c23120aa017418e80471fa23a2412e8e01032601741189055063a011c7448fa5014235847e88341036e00ac1d683eb0066417c2069065015e1ed43d584d500de16cc025906f0e7644b2019c05d1ac20c741189055008e3f441a08e0103260fac137803310c241943578600868307bc42a40339ac238047e8823120aa0c74023802b00ba064c1f5803304de1ffc1a087b50f5657f4027885504323dba1a0c0b909160a9218ece011ac200ac118905503260fac7a18fd11b66080c1a08f4321521704837873b1cd61b7487e818284df00ac18e41a58056049e88a955912490176118905503263804835805d081e4fe4093905f20ca1aa40d286d5149a02343f841a5a0ca41ac82f86a91c023d0c137827f0daa2e7a02ed06b046241541d6819307d638046b0802b034a06dc02392e11fa209a41df8e43086e417c206906504221aac2d88e571ede017489694c9014a09ec87144379ac238040c9823120aa41ac0d28fd104d20efc72185d7008e4b840db802b075a0fac21e80b90f6a1eac40f90e303de09ecafe80a50096532489643bf846241542eb80471c0200ac0c983eb222a1ed43d5964903de207a0d2cd6100560fac7a1826f1fa2080c0d283418fc20c763db87ad015e09e6002806e8463064c700823104f200fc7e8823720d618440c9823107d609e47008fd1046e41ac18e841520ca16d423c80330ae21ccc7d280a10682390c074864b20da1a942ed943b0fe6217c2fd43418b6a02841e084370aba00dc6698cd7222a1ed43d887e9224e44cc2c883bf046a50ec9b68f6f2682189c8368843051e15141a0904a8e6700fc744431d9c02417c39982491e6a51749fb90650da60c74145809f1c851cce21d80370c5202e42c685b50f6241948998e850e33503c7d2423787d608da36bc09f063902f683680bd1f4909e61188e01006e064c1f580330ae23d0c2e1827920d63f446d9862920be10548328789040a1f843f187b710824454a1c8e4320da03a4325c6bb273918a601b858388764c9405c43c1806e3ff41de42799e8600dc1f5812718be09bc41042318766064c1f58e011ac23f44118823720d60f0479a93f70d36160c13c841a878338040c983eb1fa2358401b83c120ca08442da84d50f6a44540578e43000a02840378fa50f5e0a2c420943920d91356108885f0f5650e4037892520da12de02789c11c850f0670081931fa20fac6b082310782) (q (ReplayFast.packedGroup 6 0x445205bc211016d078e09681e28c031c0c3004311842e0c421acc70306b124e62d58fba926f1d1c61c491f875a28ca0ffc1ff1cad24163c68d0c91c71c1c90648d786c64002442c35f1739220e971873690df038c03492f68eab1d5499048698496546c136486588fa2b3241ec37110792186426896890430dc4410484da51648622f6c5ed0da520f61cf8821902620f488191950a7614e4a4947ff82c24cfa3fbc5270e611fce3b980868f6f377c3db8ff88fc73f9421d8dde8fbb42cc7c047738a421dca3ddcd6d19f210fc6bd47b7887e3f923cdc74121291dce2af8103076a48e46b847538e12427a3a7c36b16a11cee11d94ba8e671a549e34725854e0e8a38cc56526350e261c4914482bf057c9654595898216521c3c38712d11b561b892088d7f4d4c51c46b798ae25a2339d2c712d10d2608983488cab02ecb06464b805e082c1fa8c81189919161e0864483270c140c9405d80ba297a1d2c69700d206ec1d2447b97fe3044611847b185503f607e82b28c8f56440544645a0ae35641f9904c8c8748a437190c08c4f2fe44424623807e207a310c24f1bed180629386ef0e6117fe0b489608bfb0ebc1d890728bf7003c15945c183024794a8f45bd98f232ac1308c548b1f163c0c245bb9b1e37d42678dfe846f08dc2f945b9a47a499212ac5cd1d7d07d679b8f9904aa37ca0c4c1f503123d722d9c65f1e41163e0c181690359163620a923e836306c47888d3d04163f222c5c219082a00fca7645458fee431226cc6450b1a191a26ac745274512de02a888284bb1c5c392825c828f1c74397814704bb48d412e41f5831207d47884467809e57f221bc5270a6244e21f4c5cb0f4503162d483b11e0603121e3c2d920b90f061e0904f07ea355a1e0c3ef07e2356a16bc2bf1e460b0473342bf857e0b5c740414381f2050c08743bf898a331a1dec747203618ca1d2c2890e9d0bfe04f82fe83eb07d469e43598dde43fa1a6c14b03590cfe092819c863b0cac95e4311807e32c205cc87f0621027604f809c816b011c2284003816a000c05c4307a66e070a171c7652b52587a147ca0113ae01ac51e426382d6043a12ec095013214d4732423789f61cc2118c1950359080e8999084836306c468b82111e7906c610282031ab50626af5820303e234a2072c2fb188503161d78bfa817b0fac1ea40b787e608c204ec02b016d00ce7e881b1017a0314072803f0ba200cc12481cd043a09741448f8880673f4404e905f0312419435780e5018a02f40d88033086a380411b8fa5014202d43d887b722661ffc42682a503de07f41078f6f204e015c61d828f05f60cfa11bc5d1007e09cc14581cd1c86085c592418987d203966d98f431fa203948328033086a0e92072cf431b663f4401981b1017a03140c48f6f03e210d40728fa51c0200d405c87b50f621f7c89990a90b1a50920c4c6b70bc6171431581b904364394148843681cb03147e88033086a380401a80b90f6a1f7c3f4828b1c860a147b781f10311031605e81b1018a092467a8db2818b41b4019843501ca031405e8733036103967d286251c02503c050831d0fe903167e88033086a3d0c1de8f43013a417c7e8906d0d4e039472180c51e163dba062c09d20be3f447a180e51c8641b435381b1283a0314183829b04020c0481340c5a0da3f44721809d20be115c3538033086a0a048258e01013e02d43d887bb107e03141b8867681cb027482f8fd120da1a9c019843501ca3dbc0f88e01006a1e6c05c40e5a0da00cc21a82831f4a380401a8236816f50d4ab680b0813b06c407280bd007e184405e80e50ba206c401f81b7006638042249055006e3f4421a809d20da1aec31581f920ca16d41318fa5014202dc1e087b50f620fac3f49133046a21342c7833305c63dbc0fe8591226e390c17280e908da4adc03484bd09b242f4149874e85c700fc0db8057042e17b404a828f092a2d22131c1b101ca027483681f920ca02f42e8803f006638042249055006e3f44139828b039a390c10b9115133e3dba04ec0bd01ca17440d8803f006638042249055006e11147e8843519aa336411b8fa50c623a141399065039a1a940f7821d077e0d34123809d016508de050913d016d039605e80331c02112482a81b11fa236cc07287b50fbe0b8a072c0e520da02f40198db31c02112482a8037086a445405b8e43014208da072c0bd006636cc7a18e010892415401b81b11fa210d417187db0fc207443db9115016e390c00280a11f4a0a0c7b781f1285d02f67e88033086a41ac23390650d5616c405e905f1c0209a41ac906d01ca098a1acc5b118c20d644348003063b1edc05a423785163e92072d06b1fa20a4472182851f4a24dc18e40bda0d6119c83285b11fa21aac05e81b1006610d4700826901ca08dc83683c704c73dbc0fe85dd04c63e9414594171c850f1e02b82171876434c3864237a0d600cc0d880bd08ce38040728fd104d2419435584350c42176c630886510d20744899883f0f6e08dc7b781fd0b2242144c286731c863e941b791d4846f00fc0198435042e0f1c721809f016903960d88fd1046e0392177c1fd05dd119e05e83e9931e06c21e3c0530ca907e620a81f8877b41941d2ce01006a47743c442638c464d8488240bda0d63f4405e905f0d5a3d0c13185bd006610d470080350172) (ReplayFast.packedGroup 6 0x210c22c84430c822394ae9932f2b2e199c05d877d034e1c2419694610a6a1cdc8bd8a0d01761df41cd816f03ca433c2cf85c52301190632088e486270dec189918091cb11640d3819f13c519061cd85170ab615dc42286030dca4d1c0808459034e4cbc99c8a0c888711640cf81a70736145c2ad8443141511661cd85170ab611643208a89279a299c0d089cc8c8311641cd94951416068422c839b0a2e156c2bb88470f8e30bc57644598736156c3208459265e1b9eb338a6688b30e6c32084590a2e156c2bb88470f8e2bbc6178a8a8c8311640d089cd07360c8c4668a0c88b311640d0846b0c8227341cd85170ab615dc42387c70646040c09a9159243d19063208a13216602ec1cd888b0dce1c241cd95e50dca490c50c46e7873611f450c96211421190685980bb07362a444458a9707361c2499c8ed5248511661cd85170ab615dc4218571035a254422c864106e2574cacb8667017628cc54890c708ae2a5c1bd84b10c2e49c43678fd320ea1f3c9ef82051e8919061cd85170ab615dc424887314ce2bd408187c50dca1c2486792431a0618ec57d84850cda5344359445992a20e6c28b855b0aee211c3e38843232a20b422c8af114ce2bd4081832325fe04e4579874b09e645242e9c5d315f511661cd85170ab615dc4238825108a20ac42185712ba60794acb8b9314662a3447288e915222a3c1ed8459076a1dfc1fc84410dce19024a8c39b0ae206b428b855b0aee2114301895112a60dc40f28a33151a2a3c97f877f05c20b6c8d14a338736285e28b855b0aee211c4f7c7c7185d254e1cd85170ab62bc4533810325fe134cb0e8af292a30e6c28b855b0aee211c3e388450c06210c24d83dd12a2299c081832309a628cc09a4951aba6565c33395bc90f747945454443a79a278a1cdc39b10f625442218af892a358ec50b487b975a285c4a8895310f62eb40828109142e069c4a889532b3d1c4e4f78712975f1d2c62194d90f1a47425d6ca171747069c0c24b8d863244325c3c74106be2f3a54ad4c92671159e1b5874106be42540808103090713741bc4443952a110c9a98cb91719110e2218baf0ace2e8a221cbaf175a2e343a5816f08862a54089895112a62e1c18f8701225e15d48c181d3054e0d6c1228567126e0de497184c50a4e1d7411386f5281231d411490cf29be21aca794443952a1f3c193856706f2149c24184430dea0cc45c39009106d2eb69a98a948acf2a5428d837106464d4c0818c2f0ace2e3486587c30f8e1b943a58b87220631f440a875f2c1a199c1d0878d01762eb493894d099731e0c8de91d1068a0d94372856706f12e8e1bc848389062a525cbcf2f05be40aa241c527098a1c244a8895306e24d4c5c6816f23da502437a90cf0e962eb4ad2837b2aba4ac44c4844910d62e5c5d1848319b52eae9099094974f0c7c8654b8b96da4cba5c2c87924212bde29d8539068d2a4e617900f24260de2146d2af05190d76121835c819b03348c5437986f20e6c5d3437986f22bdcb1d8086901f204c40b882d238250a21bcccb91756203c5c295ff1526208465e91ef17160de43a592792c620c642ba839d054e0b149b58eb50e463a9a65ec1a7010d203e65c8bab197a203c54983712c32331e99d900e97530404807480f99722eac4108371101e1e345d48cc70f9e534499e4cc79f2e32f2407ccbd19722eac1b8832d23a2434c2e38f9706f6203a65ec70919722eac0c38b8b19e632f4410835f07460e74153832106521f3a65ecb8b26a62a4a65cd44f170a0db408d8783063244348a88b8a99630f6c240851d0226478ca014c8f991e3282120c1bb04812706af6930703051a7e4e08fe71fe21a7c7f949c193821aa43518ff6938327047f44ca19eca1a9c35690a0991f1a94357909c990309346c384cf1b8531e613282591cda133c7c24c6199423b5464f4c5f84e23fe262bc2591f0519566cb8d9904be364a09bc51f2c324ebc08981371086019c881865501dd02e6007802501f602e2620c0d520052c1e3958b0698770eb48e480688b1308cc520858914bd30e630694fe98571834b1a42b5ac9a476c15a42bf9cfe0afc16982bd1cc52fee2a7854926f248a2512cd2f144a2fea611d2292791308623c92f0983314e48d64c11906e43ac4364bff8c1a58fa5fdd5131d1d2fe61d783ad082d2f2e03f950280f701ec75b498b8a62262a5dec7070a6258ca5cfc21d173b03bcacf80d500d12db62ae855b15852d460818e5c969f193c86090b927290b368028f37059a41225a5c2a923d50ace875938f056517ee2fd93ac904701144114713969e2d2c96a8712969f2d2c69181f11a612d2e6a692d51e3d2c96224827e959b4ce4b20804304e92b06a6b84e2954707948f24a539dd24e3475a90ab191d293615b88368f9b147c08987cd275d28ee28f811323be4eba062c06901aa0312514c2691f8d005e00b8a28818b167406241df81c2077a519c3b300ce2d2a097c12f0185077e1f281de941f0cb4384937082b71b9408089c702b527be396885693831a747f549a59b4a03ba4c5c70724952626262830e930b26142428ece930b2b342468ab690cb26142458864930b2b1c2428ac092c3185cac6495d8936425a411d13b22f91e162af88228b731e142dc4627849256ba116c32f045911ee313847a857f0b4415f493b8056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d141878ba282af069cb1d93c11212241c0ab4353a9ea299a18dc1a706a50c3e08087c503af1b948d741998e8a0e6c0cf9101295206644948379020258c41598cb70f8906f63c18ee8819b047c0048a9902e605fc5c4816f2699002600480cd023e06f46ba8a1a837b06f408f80cd0012496c57e839b15462e84a6d88470f8e331a0dec0cd1aea0026191800903ae1164211835f07360e7440b91c107120e6c28f85770aba033426281bd238a241c4848af30cf60c6a0dec39b0a3e15dc2ae874513c606f45088169061e284a22cc11f143658ec57e8423822644321c4d1a306f106f645888b30736147c85a857b06f2121433d8a188013075c066839b0a3e047c5c881bd022621e400487cf064e0e84a6892a3171d00261cd81bd023e2e440eb80cd0012440c42190b5062b0de40c7c6f5236100260f7839b0226147c43c9619128624fc08f8b91245e063c29d854102ca058c2bb8843105a0c8c09c813b074200b402680090f321efc3fe87a9124a030c1c482a483af075c1b4811f23c22e420ebc365019a075c748811f2549075e1b281bd023e4a94066811f1436592c066839b08d6284c1b2812b2cba02ec28f8a19090a15ec4078843105a075c3e7835f1231075e509839b1432121408f8a1b0e2204ac0b4856f03ba0c5479884cb0cce1a4c230842303ad06f657780cd023e0e2c5c840cd890611640de80cd06da0d9c57740cd819a120c22c81bd13c60c7c08b910d141906f667081bc8907120c5c181bd250603341cd8483170604c42e9c571035a4792241c45926a62bb222cd281037903360de80cd08b22e0c9a994f515d9116606681bd022232e457640cd8736147ca3b831f022e06f41cd851f06f211642418169034205fc08081390f8e211c2bb855d2906252c06644838ba60de422c839b0a3e2bcc2ae8577108e1f1c24145d386f20e6c18f836d0acf484c2f54459837a0e6c28f84590907484c856445987361f0c3e39103108e15dc29d95dd216e58ec18dc39b120e2bec1e5853d15e106f61cd811f17120c7c0de831b216a0de4b1d84dd15fa04041b685ea86370e6c28f811f1086211c88187c7215a04040c1816102d242dc57e41bd823e286a0aec1170635047e0ae839b06e2047cb0c8a92823f047c0de89cc823f047c988837886ef20841b8839c82bb05740de89e286a74f040ab41bd837a047c24141bd873604040de817b06a620841b8837703ca159c08f8379021a042c26288eb11ce149c113845907421d2c37a94090eba1d8c2e786652b364e4c8af84432156320a22cc11f06f20c641908a890f9e110e3a586f528121d8c681931c86ef0d4c1b8839b1042047c1bc810b06ee2a2c293835f044e0e8c1ce82a70dea14da1bbc35306e219021a9c11f06f2042c080815d14ce0c8c1a98aef0e820d7c1b5909486a706f40ae811f06f2042c533839b0a3e05ec0808353108e1f1c8568aed06ee1d2c373876302ba241c484811f06f2149c3ae95a52a9d0dde0ae811f06f2241c1e58af102020e6c0858a670a3e06f4191817b06a6211c3e3813909e6210c8ca882d0e962624afb85d315e90d4e0ae8907023e0de41cd857b0aee15743a58af313120f2c57a848115e106f608f8379021605741a98443037a2424483918b025a2bb41ba8376837b047c1bc810b06a6110c27f822702020e6c8f281bd08b2462c096946b0acd11661cd8c3b128a32ec4a641bd823e0de40de936b09ae5022221c15d023e0de453388eb11ce462c0968a8923de21ea1a9c45908860d4c08f837902161bfc31283170e7a2a242ba82a70a4e089c9b587230dde294a39ec31711d6047c1bc839b065620841d0839d06be566c3ae8a8a8c4b047c1bc8527044e189237fc45908861906080839b0acf0c8c2f5445988860d4c08f8379021604040ae839b14ce242428f918b08b215dc4218847232a1f1c2b3873d2c62190409c811715da1b9c64f86e9a6d60be47558ee105be3bba373c11f0dea0de2320c11f06f20c5c312c6f5193d159e1cd815d023e0de40858a670a3e04043b684f30e02149c09c8aed044e0c5c19295190f9d11660ae8909023e0de48c5839b0a72157457983cb23ca27dc5788aef15f614f442191950ede26e4333935915e9110e0ae837106d60dde8f28aee86a705740de81bb120e110c1bb836506a62502221c11f06f2042c080815d0736239c48395ff2c32138c49e83170e1252e20aed63b02ba047c1bc84590ace44042214567823e06cc1bc445982ba596c4e6444395122e1c545415d82ba047c1bc8a0d03671bd4a0481690ade13141a290cf0e961e34782415d8646159a08fc64108860e6c28b855b0aee210c422880b232a180c472874106d61db43b786fb0dfe1bf4373853508b2047c1af88cd062e0c848ba815d0f9e04043e284d30dca1ba416c82c3074e1cdc1a1945d043606cc31288591d41116622c839b0a2e156c2bb8843232a48642218aed0246233419087cf23f6278a373c8e508b20e6c373839b0a2e156c2bb8843232a4864221966702d24b1454448e588b22bbc22192d6822b040451d81150f8a585426944598736145c2ad8577108623948f9816108b123961cd855b265e145c9e6864117061c241b884430fb22a2c29a8173065a432408087c50dca1cdca2e8c609107137ca6a88828c8305bc22cc18108870e6c28b855b0aee) (ReplayFast.packedGroup 6 0x4c3c545e580264a9a2d6c01318d516ae009951c8b53004c9da45a7802653c22d1c0132a49167600994c88b0f004c43f457f802618ca2a0c01325c505de00981768a13004c8c5450580261a320acc01302b113e6009922889d3004c8bb44c780264472250c0130e1d127e00991d6892f004c896449180264372210c0130841123e00990e68907004c861446f80264302236c0130b59009e009802688c3004c19e91768637004c18d44599fe23f241388dd6889b30f4794430386060252211d52f1f6508e611c8008878f108c1e38f3a88470b4416a8f56879f0fac30f405b8026142c282805b02ee15fc01343b199260ebe5cb82d505a23d220b8c1712166310a1d6c5350e6d0d56660839b05b60b3c1aa439b99860bca1ccc4f90a121cd21c8c56b09760174672437986f20e447ff82cf20810e461bc82db058240621c4c28301dd0de674f8e8305863a2a1aad3e11f51017602e94b106aa12145254355a962291a1a9c0131316447218ac65900110c3e28f832323410b5e13e8982857f32bc00442bb86be2ee215bc38f11090aa615f82d6852706ec0db95170496002213ec74b25f509ee7a98f570eb63d6212ec31f0ae907d664e800883333e4c0044197902a1f1c4099195220648bc3409206829b069c062c013079d02569ef825081270aac8aa95268123004c29a812102aa065c0be406986c2443c1cc402582360db428b8b848043004c3b282550a5a179200dc75b04a1004e00d806900260ec401285ab075e26bcb1d929f018a310423b85fd0cce11e401081a7012100862d580130036009462083ad28120614077802104ba0e440a696388043006c01080930b56061406280691876169c2ce86652c7626bc1d694090ad609d40cc8391071e51e4b1c4093803601a400983b1004a16ac1d781f50342069c04a929f018a310423b85fd0cce11e4048c09304f61dc404888fd11c223cc51f89028123024c04889211302270c1b887748123472c4219103232a02444879661124d024604891b5130d09ee00d8c3b0126268c47b89a90122245a04ad62d012907d600d809504f607d41c8825d80d2004c1d880250b560ebc62091f483eb006c04a818504fe004c01285ab0b3a2e7ca9941998b3a54cc19796388127127c00d40218942006e010801b00d2109c4694021803601a41d6935f075a50242b8801b012600840cc8086812701a41d68fb08123147c1b8961b0fb2223c3b7866708de1df423c80bb113a15ea010c01b004201a41d6842711fa02444709409135e1a14a3e8b6d11e24cbc48140919272006e01088a303ea45cc1d6806903ea006cab088c311524a4c24888c728121fca00dc52d004201a4009801b0122024c24b861d17f1095e08188f883eb07d41d688d304ae147c85a88470f8e30bc0ae88a92cca22da12bd409010d07d62938531010e07d40ccc103033107d629881f5075a32120fac5a70b3a02543329603004209f4b1c858e812b16740098094837b0a2c1284095a27e0a4a010c1bd0b520094034856b28f202548f282bb22de0eb4a04958f17760e3c010896d1da2261a010c013004a008400d81f512ce242c4b1944512b507d60fa8b87121d07d68f7825d130102560cf809483533e9c0044095835201a42b59479075a004c1d880250042167400d89af2b1e02545dd838f089a4d7c2478c85001244fc8fb836303e902560d4806900260094010801b012a0aa412b930506aa12fc32c878d0d1257d212bc0692b1e06a42b59479012a0aa42d48025056e0eb429a84c7075e3c1c1878257029204fc79585130e2e0b2a12bc9af0b52009415b8bbb071e095a187c0690ad60eb426383af02a2280c38e8f2a8553004c2ce913f135e00844348008812b17f404a846e852709b4004425184a209ec004427d80d20eb41d88bcc84bb4d2c4be41bd802600942d5814790de493a0a0c2bd05863b9a04ac3ad00d21a5c23684e905260a4434485350ad651e400980250042168c2ce801b135e2eec0a0832f260a051c30f80950b1241d442b8d5120e20fcc499414780d215ac1d68013098e0ebc5fc8147083105062d480690ad651e401282b70a6a0eb400984c7075e06f4814858917f210641aa825d0282263c12bc2bf192506f62d480690ad651e401282b70026008400d8837260a0d542c4907b208a0b248064199918e021c46992ff1185055e13e82570011047e1b382a9073a204c40b880b23822bdc2bb41118656220a066c32b2bb1002608f839b001206640668a99139a48140888a67154606f2066c1990e9605bc1cd831524f2461408083790f8a1b943af835302ae0e6c0cc831502de46141bc927902021f143a586e50ebe0d4c5519631020a0c3c9b580cd175d0c3e0cc83150e9649e40b7918506f20c3c1cd4353823e1e0c50d4315823e0e6c0cf81a713c6286c0f29205037b1e0c9758c6f168e47420ccc11f033222cc458867f1435066608f839b03320c540de895912ae2e4418d8379216a210c88191c7171203361cd811f12b2255c18d8379216a210c88181a7173603320dec315037a251418a8745037a25042c341bd834e0d7c0de43158012047c54c8315023e002454c8a8b03320e6c85a88432206471ca278a888333002408f815706a62a620abc389023e055c4ab8199120d0e2608f8959290624220abc0c70736055c1bc811f15fa)) (q (ReplayFast.packedGroup 6 0x51e1c88101018a04fc9888b6d07922fbc3cd814716291e6e28b93cd1dba1f121e4c13f07220f2408080c526222db41b5835f265e051c59b8b2925fe2c843cd838f21ae404a3cdc32d264622245744147820a042414981468723031409f931116da0e4460f89690a2a2e1c60f896917de145c9e694a9162914564b48c3117ee26b44074391827e14541c88bf68a2b52a4062813f26222db428a8b29265e2f9a28ac13f295247fc37280c526222db4149839117de2c5428b877f10422f7c9e6896900124c8c46b8b6887230d7c019413f827e0d8c019413fa3a21bb4a4680c5052614d4470846f142a0e4428a8233097e338c77b933b1d3a04fc0a588e28a2b4744376948d052611bc470879a879343ac1558c1e87171e3c1e440098a2a0022069c0d300110926124838a86070924181476f84921dba04ac249012906ce12481b28e771cec004493faa9a0022434c24910d1090612080089047208c004493da732002249ccacd001124ce5928008925f2694004492b92560022321c6430011191e124864692530924a2c45c18492170226ac4d50011249e1248d6a8a230924288426f849209ba490c249125d245ea0d80088cc3198400445b38b660022487d3a30011242e1248e5892132f8c0044907a92200222cfc2490b3d241664a800892074c0c00442278492089a47ecc35001102a612480a8827b092409e48f98492546a47bc2492b8123ce12491348cb7196c00448f184924622475c249169923a612492d291cf4a5400448e5a5ea0022470cbd500111e5e124879691a70924a9148cda9f20022463d5a70011230e1249630916f09249c148b3ac5a0022458d5c5001122a6af48008914743340044883849254a243fc2492725168e2d1800890fb4da4004486f84925172431d44900111e8612493848ea33c1c004473d84924aca392c24912911c4612491228e1f092488f446f88de0022328c6510011193e3278008838b071400446f7849244fa139c273001108f611e8008847708ec00441cb8492072a0e6c2490399091e124824684ff09fc004465f8cbe00220e3c1c7001109d613a8008847f08fc0044663abde00222e3c6630011145619690d3183e2ef42e386ed0e21034e3a3875901a50f26950852309ba1bd4a048b950a2a1d7c3b280450e92112498e870f0791189e38880088a2b4fbc37c949a89271bd4a0493ef18c507060629117229e124c53189dd0a2a25a408b8701064645cc4f9918303820d8c004451593ba0c8c9b289f306e214540cb81010206178626e80868a2b4d944f9837106460e741b18178892728dc8a7917313ba4d4c4f9438ba87e0a5a062c0c518661d148d780c5186626f428241c1863e518a069c65f0e1d03160698ad7018a2fcc1af837512d24d4c59d836b0e820c8c84a8103071630b2062c0d315ae0c8c062800909262cec0e0946312d11386aba80088927031415bc5150011034e15b80d286ff0c64858917e81a7034c4b48b3b06fe2fcc18c80c50707518c004437f92ca034e06981c1818a05e6a63800881a72cec5f9835f065a034c5bf83211dae2ee40d389ca81a71c245f98725167503160698b3b038226f41b180c515ae4d4c1918bf302de0dec3aa81790e120cac00990270eb636320bcc1c101a62cec1b180c515ae4d4c5f9837b02de0c8c12489bd16fe218c84188150f8e30bc61684c509c23cb47a18f370e461c241b884df18662e940bc86f706fd034e0e0816901a6297a17ac36f274907060e08b3b02d258ac52f41c192d2031456b831f038253345f941c195ae0c7c08d81c118661c0424941c183820a7c0b7831f06da26ec4df875107060d5c15395c9063e046c1b68813102a440c40187c72b7648bc17882f502ca058c2f0805109ca50cc09c87a10275070692f8ce11865031652f81a7137a03145bf862704920d8c0e0873d1e211e6e5de860b22490e2e1c584dd186604043cd42b7a49e26f415b45e5942a1d2c3c1885926720424082886f002a0dec2f2486fa62221bc531808710f7156c9978a3690df0a4c2748709065a048c430c37b2a111c96392832890b31e0c0e4c1c9101f2cfc92789c5056f52a4084810510dd0726407878f0a6a21644918b3b10c20724197807b08c1072640787670f1e216459d8861039221ec8f28969162a43ac15b487b865a531c40d41c9901e1e3c42c8b3b10c22ba4084800903920a7c1b181c11e2121869888b370ab6145c93c817310c22c5242cd24f01ae037414984e92951203e0d3819f13e51f3e2a087bf8cfe1cda3c5c36117711df61b08b0a8eeb099c70b47719b2e099c6cd475d8eba16ee2dd8265049a33aa3aec77104ca09643ae47719b1209346de81331b0d1dbea8d8d268ebb3dfc0998e6c8b7733b412c8d32899f314c3ae94b30b76093c73984cf1f351d7663c8c8110f91cf6ae081848407074410141118c6e11b2009c01302210c4e00983128e3b004c54a435d80260d7238bc01317f51c460098c228483004c120470f80262d3a37fc0132959190e0098642877b004c1de46e7802648822dcc0130b710cfe009833e8cc3004c33045b3802616ca349c0131d711a360098e708d0b004c65f46818026241233fc013217119ee0098c668ccb004c90e465980264eca320c01323d918ce009920a823b004c08e40c78026031a092c0130249189600993d08bfb) (ReplayFast.packedGroup 6 0x3bb24a2c63118c907263a28783039113563c184d482531c0409449438aba27624a0cbd10741247e45d88a7116a306c464491789ba302a45fc1fd2385121e28e848688870a4c22142378e0e08da31cc31f0c71218614987be8c2f1e3430b40218f1e0082034c36700d10d760dd835c8173007405c4755ac9e092a39dc6a7188d07fe01881fe825b04b44304421819e4eea0aec51b02b904460dd811086af036c39d424b849609d2156c37b2b5610841ab8755055a11b2040c1a7010201d4455c4910301209e24885588c87197c3214673a28e321a2cad57925c209b22b2c3931fdd1306296875f0eca479c259c7470cc9109e1b587410646040c1af9094851f1994146c4f90ec109fe3c8827f051a12b42598011094e0a3c4f4852d0ce6124c50f808707b727bc998428f8f2209fc1468521095a12cc0088565094e109c29686730926021c260828f13da27941ed8701022e45c40ae428f8a420a3c0818ba6851f1dcc510428d895a12cc0088f470aca129c4e989c9084e14b4339849313ae273c04383db0e02046c2ca933084ff1e4425684b31e8e129c13f89d313aa124ca9a8087076a41541b1835f122e274213fc79104fe12b4259801113d2278403588a5094e27ac3d290bb010d09fe213827f0f2212b425984a7051a27f44ff88ab0f4a1fca146c3710f2212b42598327051a48bc0b0828f07421f268d28196851f1e4425984ad06e20a348da960d064e044c14f828f0a4201ac8ce87c30f9214bc413866708ae48542fa8815862a1b32147c8e714590a3619381130fa61f1c8ce88bf0f4a30bc043427f8f2212b4259801104fe27b4500811306e20c9c14f83a1102a1f1c8ce8a3c84ff1e447a384ad0966026414788e71ac20d7c518426d84da09fa008c1a321dd003e0068011001e0a3248ec0430c22114a47fc65b2272231a2f6c5e90bd923b60d590f2802f316c00b912891c7071413f42af9682304415788368cab238c32a82651d51238e32a8ec104d63a8a46bc8f904e5222670882671ba90f262e883c890bf171c22947e5809e1f94ad846359856131a088c5e30221047e1af811e875b1c241d6446988d218d23dcc28b01e503fe3da87b910be03fc48e480f80a223b23ffccdd19be144a3e7c32f075904ae09580fc812f0fac04b47819e9e0fcc690449f893e1e02100c2011a891e6e29a810e8d6f4e2c854430198fe1adc1058f0e85370c0414d4717a94a12fa35bc21118fd05f60b4924f033e037406b817c8d3f077414c468b847a1502180c301053119ce3c695d68cc30774195861d2a55185e29886170962258464c86530c921b9a31cc7011d9905f6274817c8bcb147c93345678e961d3228ac66108a1143e0ba838126e5120e35a93f10af5110e27b84c90f9d078e1f381e287b31a7c64786ab19410efe33f83be867f0a2419f43c98b961b3a1c8c5f308d90d167e18df3049e3e620ffc5b507e607fa16bd16325cd04fe09f8adb0f061d1447f81c98a0a1d7a09fc767072229dc09f834503920d8c16b896907070c641c141c9827e0e4453b81c90d6d0d163b3813f23a21b941a28ad303824cec3e2413f95620e4453b876723de1a3c4b48843027e42d40e0439187222ac492089dc87230e440d089dc87232e1c33942d78f1e048406241c986e21d9c09080c50f1e51ca09fc76700122b4c0e48767001204fc0908a7683931d9c062800911fe0e2a09fc767001205a447f84dd020e043433d4121824204fc0e48323142e30c41b88233a67617aa0e4c13f02421d2c0048ad315462b1c99d8adb06e220843e292ff0dca2af468181c8827f04843a58009027e2b6c410837115461374086844303932a1446b84e0827f0484191813f1546309c26e855d02022b0209fc3230e9620841b8839d06c61382090c187001247fc090813f1562051e1918566827f4d4c0048121030e47fc1498adb13ba0d7c410932f10720e8c1ce855d08f20a9c18b8321158e13743848a8525620434a3289850a1e161c0659258824304849a98adb288a2b4a090cbef142e2ac2004d14f05260022063c7030e0e024627c846f0ec5002600481c9018a031c090818723fe02441af8a3681234c440d38091065a0d7c4b481810ffe2fba090ca15001203142f28969018e4c440e4933902120d8c18c8aa316da04fc867812107b2193c32f832f0cfe1a2c25f82332c2e40bc6188f8b184d04fe9b7887c824300240e480c5267204842f28969063204248678855106e0a9c2ba8a62824305bc0a58180818f002498881c9018a04842f2896906da0c64063412180124c440e480c5030e47fc0638317024200240e480c5030e47fc09f9311018e0c5c0a382d7146e024629a8090828f14d4988932f107247bc1d18b6d08f225a415385c7089e114c091893704a209fc2a685470c72247a09fd311018e0c5c29a812110420e7c14f813f136a021c0a68b7c827f145c2ad93cd265e25a451b95d116d1048629a89c514c602460d3809102421182063c39d2346208461840099e8e031429a8293027e00240638c1f02460cb486986ed0de61c5c487836319aa33643b088e30905031e149931112d2051c5f78bf70a2e156c9e68b15018e28da0a3c96906324c441af8367028e468c6184147970e25a2004c13f018a0a4c9888391020204240a38c31184e145497f90d3182a18740e78db30011))) (q (q (ReplayFast.packedGroup 6 0x37522b3d311010d04b61bd856704861c24196812d09d24ce231ac32b237117fe33383570bfb1bfca7e80268bc31d6c13645d38f0e4faa183c553060e4afa2d5c9b5135116663c887648ac3166412344f789ee29122a7c1690cf5143e36a8c888a0b1d2c46944f7941201ac06b44f58e1214b439c44c38bfe060a0a7c14f096d1196a46876e88bf433c3d0933888bb00340e6419d8ab62d42095c19d0fba04aa22dc0d7064e0c7c4fc42a9855239fa17fcd3d1b9e3f2c7e48e3305fe3f121d5ce5b13a10e9e7e28d3d1f9220ec7ae438d81ae044c08b89e48707268c2de826504d631c20bad64302e30a4c282415ba6a6035e06b83ab13bd035e06b89c9070605c44e8815b13b609fc09f82a10f15056e1c1817113a20d8406b815b139105c60b7874b01ae27241c1836302b6276c2b4827f0f1e4a4ca468cd5246e1cf20adc571107a06b41508ee90f1a04fa06bc38308b627441c68171027e035c15089cf0e020dbc0ad919503661db404385390a2e0d8c88c417188b627440ba83a726e615bc1c1878d23a205c41b180e319aa25421d3c3a708b70e341c1836b06c2116c043855b0a2e213488c89cf053e3e5222dc89f0f4a04fc06b8b87139d0e0e44f83ab13be0e0c4e7845b01ae1a1409f445b8706273c0bc89d10756277c4e4845b0ae24cbc41c81ad0aba11e44ea85c72b42113a22dc383139e05e44e883ab13be2724347881306d6227c4ed827f027e14b43c7835f073a0e7c1d1831729a60a9c0108bff126e1bcc31343838756277c44f8685027e0e0c4ed845b13920adc5c389d088b747bc85889d110862a8c4a189d487070eac4ef9173139247bc1c189d0883b0a9c18c85748757227c0e443a98f8a021a1d3c38113a10e368b989da81af035c41989da82b7210c85a89430a7a021c4ea92b113a5035e0b4889f08d6494c06e89d70176035c4458625010d05662a884b70921036e08085e0817f109c0434069883a036c46d8069017e0e9c0ad80870ab6145c0ac93cd1169056e98880be82b31c2419681230a6a156c28b90b5108a180c973815b09a502fe05f88db01b7224c0e440bf883a22840ac88c9017e02ec06d94db118a4a4486c88d50a7a230206dc069083a210c34788bb030e174a05fc159119215ac034841d2bfe22d426183a9017e036c37d889d083a147c44994db216a15ec462808708f216ac32088c1091a235206dc1130a3e15843ce8835111e210c3b58539275d02fe0ac88c900d2107428f85611126130c1d48667017e210ca6d90b50af6231404384792be24d6406d862482b301a4089841d0a3e0ea42b084c302b220d434788bb071a02ecaff88b507561da4333887924e222c44568327136d056620e851f108605642bd848111810eae2978068871b1074034851f0ac2130c1d483ab196223040ac882d017e11920acc0690226107428f88930f86210ca6d90b50af623146108086817f044c88188350ed25832034c0690e8a02fc46488a7083a05a41d483ab02b22354242845b1142147c2bd8843105a117c22e80bb0cce0e3499a445b80d24d24453415980d221d44534069817e232420e889309860ea446d80691142147c0ac88bb06d61d0438c88b50e12116c46a86412cce021a22dc48508b505664538159010e06cc15b4159883a01a4450851f074e156c8a64069883a229c92780bb11b602fc4649101010e222c46a819f1126056445684f5116a01a488388ba80d301a434244f5a19205cc5079454817f229c05f8455114e236c27b84f521b6228227ac41d0a3e158426183a908d622d43808719063e045c27a88bb1012143a27bc36b06de247a20ec8d1083a45cc453441d91a2453c450841d11260e2c04384f712d622ea27bc8d1229e228420e88930716021c3c791d122a21b9452d88da88b70ea41d5866d14f6117220ec8d1112609fc2fe88da84b3107412c84c525c2153422d84f70b8e113a27bc7a11269116e20e84c504b24b84207845b036e561c3f889090c69116e12c8047098a4b842a7850109ee19e422d841f0e4611243b049138502094220ec2592b0e1314970854f0cc50ae615c8c5518ba099c62842b9857226ac65542b984ca09c465942598aa2060c28084f70086244c20e861d2ca1093615c825918aa0934628425984b2093c65549af81521d5c6d949a3934616f21cdd5432672060c2a880a886ab0d54660839b135e093c7d782c11f7d26be1aa89af1bdd26d66e3824f04ca3e6a2a1c54318ad26be1aa82f30582378a4d4cdc7049a370a4b0cdc512c237e24d2c3450a8637424d1cc5104be31224c3c987231a09ac1328f0e930f37346f2825f1b45260e352905a93033f1c1358f1492fb097c6d346219f3a18847e3472f842e0a6217ec72f0a260bf407e454384ca09346e042138426150a03dc4e90a6a01ea4b6cc97140903861f280e108e1259e021818489ff234c2ac406589f613fc032496580ba31a24b1c5d1008607324b0c24d1bad256e7e88c5f1bbd17b604a824a846f256c25986050d0617b411b495b8dda1bcc147856320152566196868092af195c3c69345229112ce3af84b30ec9254e1b783a11026205c8ca91c126f64642340c5350f1a1a0469d85990b4a0a3a342c78d062a1d943b086f30dda1d243428b988a1f2d142874951ac4252240558566929b02ac9e1815692970c9c8ce49498cda) (ReplayFast.packedGroup 6 0xc4046821503ba3574811896903ab0c7c7da41338266256c7b641339dca196c1778e411f96014437c80ed04da09446ae81fb0f5e04cc3d381d103aa0a2482382e90f0e408a099c7af0cb61be413685cb1bf603b46ae802b1f9607ec1778e4100a200c4492806d07d60fa410f902302661c9474947af8df237ec0768d5d00563f2c0fd82ef1c820944136865b00621ee449283eb07d2087c3d747b98f521ecc49d46f98cb60bbc3dc80f08cb7196c12846d792560a9232dcee520c2196c6ae8fcb05de39042c881d10ff207f407690591bf609b435782a50dae41442eb86f90f5f408c1ca8289208d196e7e582ef1c8216443f587ad0fce1ecc0fe8dfb04da00ac04f96491b760fac828913b016310d405842ef91c60bba2f8c1fb009e17c2177cee501ce35746fd802b04a241647e582ef20a20fc432d42ef9dca039c6ae8dfb005609447e582ef07d6196a177c25105de3b94128826d227610d46fd80e71aba41647e589510d4e00ac0fd95870f5d196e141828b1eda419c0fd87e485df0a2c83340318cb60bbc44980308cb7196c82882ef1aba227483590610d823f2c83380b71c82238e0758ee48cb70bbc018865b1127224c128465b8cb612c447f42ef85de207e0768ee485df0bbc36787b9931e09b2177c95b0063196c7b680311aba0bbc82893f920c23f2c0fe85dd103e1a6c1368711282a268a177cf6d11c641840188d5d1f960bbc72080e701d21ee412842ef8b6a1a6c17748e384da3db4018898f1ab91ebe05982a5000a564c3fe4031806207ec7e54031903e196c01887af07d6238c82888ffa27609b2471c69b03fe0fc4830889d20b100c6018802f11fd1ebe027881f0d3601bc3d7884111c641840ff894711ff41443f88f3e91c73f2c3f288fe903f09b434d88e3134a35744ba9061103e08544958f6c92eb26946ae82511bf63f2c0f7865b0c36086489d8f6d20a2227482c80f107e20a2c233906712ea1e9a44ec6c920d5207e4d28d5d04a23f2c32d85f504560a0c72080f1096241ac89d889d103d26966fd865b011a088489d906120a23b9407380ed1c821b5c82c48e39f961a6c4718d5d042e08847b69061282e268e72080e71dc925860f7821f042a41847b683d508cd238e6fd81c711c63f2c32d89612046087c10a90611eda0f546224961838e07bc34d832312c241841ea8fb493030a44720492ba0c207fcac3905091ff419c35e906a87ab0fac1f983d520a1207e82880b720cd196e13681b71302196c49580470bae207c0c190f51346023403b859d11fd268e21a89811bf63f2c00187b50f56196c02385d7103e07bc12884ab20b235749aa8961050641847b683f508cd2606ac3946e92d707ec4a8496183de1a6c10f821920463db402783192295256e142825092a30a0c7b64921850a3db248fc6c31b65190632093e29217344c1358cec91b71e843ad8db28c83190412f82651b51140e149846c8723140c1c84833953a2c0450b8bbe8ecb1cb43b24779808a50f22d2c4f90ec50b062e582510582169437bc247001a1bda160c2c10b96533c37b47598ef2021a180c301106515162a28d2c8c47087431146b789420e92302c09f0b3514b629690a521461a847fa459b806a1ada2b1c5630cfe4f1c236452daca63fe434e86ab1ff513f602182e689eb16842cd84f90cc511967e38e991f9900863c7832b08ca406c01044c189fa4c32009c70900250ebe136892103560eba232c32b09e90d163c784c108ca1304318929322de0d1429686f318ca11143ac85690736230c46d452d89821e3c1a28293071615a43af8505229e4e041cd446588ca0034485826c89831e3c6e543458a5a05d414987930982181412588f10f42575c99c84c322e62eec1a2460585261e4c26086f30dda0a3c302852d252643b45cc87590ad20e6c461849d893a129c055856907361d6446dc38327d111963c78464875f453c4b38263830a098c0c042d9875e3cdc82482d9203912a625784a907a91e463c8895a91ab099470c48d39c361aac70c470fa1221aac84740b5885202d237cc21d125113fe38784fe8de31bc437c846c91a3099467b48c984ce09c467648c581de3aca460cfcb20c21a94833477192c236fc6e445438a863b9476482651b35150e2a182710ee1150e76082691b310d161a28543134922ee35486af1f951ee63dc86ce916b1bbcb0848b1807e1842456c5271761229e1959130914308ec2ce489f81d60a6244ec6c11839224e14180f09117225421d8e6f206121d628f8c7a909b041cb0843918a0213241c8483b8646035a419cd5328023452404c7092812149c5d887f089b3147c08f42f385e613621d6c32d07591f3e04486790f9d1f7602783f300623af4037479da8862b821bcd6170a763062179d12b00050b3e015806c85830de41678269058239a2167c2cf05e51e463c88e1b04ce38023c8c26904ca41aa161c2f9286d0b0616182db05823eba161ce7d058639da167c2cf1bc60b046f742cf85b60b3c6f04787843e23ca3bcc10301ad0e961d287788ed70a1c1458f308ed31c9c64640d38eca034c3af473d921e171c95f40218a5a2ffc01086ed0c4d1ce60028c768e331d2c0cc46ff9f863eb41648fd6859b0b3437f8f4905923c9237fc2df058a404237dd0cf01251b560db81bb02ad19eeab385588cf31c6c96e46419302)) (q (ReplayFast.packedGroup 6 0xb60009067006210d401683eb013a37ec00187b50fbe1fa43d580c100d23cfc07b81ad0222357420484671c820a447b6411180620c447b685dd2a8e00c44bc90231f9650cc8128e41032a411a07bc1b707d604c40388d5d029200fc03e84968183027401880c1035a3f2c058c211041e02c46ae40c18062067c7e580b384da08440fe8d5d06223db204ec00120ce41ac83085e3005a184c14984f9110d00b60168fca80d300d493d402da0d6000483380310daa00b483086bd04da0944afd87f10e3e185427a8110805b00b47208001037a419a016c4350002419c6fd825100061ed43f48591124100a60d18ee4802f453c09f4001800200a47e54001802e0004016905900d209b433380310d9e1b4443782191aba1c446fd93d711ba4142014c02d20b21a9c00b806904da00c45038217042a08640ee8d5d2046196c8304017800200b482c826d1eda3f2c3538017013a35740149047072a408c10f892a805300a47b6802d20b201a47208901013e37ea04ecf6d002e3f2c000826d007e21bc10e906120460e54823802901823902014c28704a1005e13680010e22414401690591f961a9c03486670062281c36783c910de07346ae802907e21f92000c001002e3db2000cdfb005a41640348fcb0d4e0a943fe87fb0fd21ecca178001000a02ba00bc0b31bf600b482c806904da199c0188e41013e115c4078f6d002e35747e586a7054a36b42734017836e00fc10b8016805b3f2c0169023072a411c128809d05023db204ecfcb005a408c034803101ee41ac0998a070d92418404e8d5d1bf600ac136804f03fe17c4828831f0e22452a099c09d1aba37ec01582511f9600b48118395208e0a8414082871eda3904ad8956d222903de01690231dca02746ae8fcb08f201a41368667072a532c82380f711820a8410c8f6d2b62013c3f387eb0f661eb46fd803112760b3c7208131046103de7e5802d20460e5482384791dca532c835809d1aba01a4136803101ee1b2410c8f6d2b62013c3f587ad1bf60b3c098831f070e06b207bcfcb005a408c1ca9047013a244c11540b385060942016c09d1aba3f2c034826d0cce00b410f821511823db4ad881d10ff21b5a016cee508f253140348031062e3b9423c826d0cce41ac502802d035a035c0b4851f0af6213c40c839d06ca02cc92980f7052e04cc4fd8239028b1e5c867413386d63d0450440f785f60a0c337833713f502ce4fc836f06ce1c6c50491cf13f500b60348031062e3b9404e8d5d1f96332c6678131028a052c0a9819f1d26278401683770be228247b68705065a486a04ec25100d209b40598dfb036a3db42ef813301ee3904a19809f0fce1ecc04e40f78062014c07b41b584da00fc7e580690cce00c410b94ed0b160fac2079061118241442da9439108220041524133816637ec09987e70f6606d4720809f013906d67e59023050e0e5482341339f96177c8118069204a50d482382871c8102ce136803f1f9621bc83085db0166087410b90231eda0304720813320d2266c42d81d1204a3f62099c26d007e22da060c26d0b221fb4420899b116e41a2059d58504d9027613680af000600dc21a941920a101a67e5826d00d235740599023041e0272059c26d00d23574311826d016639047e580691aba030433380310b96418446094171eda015c07bc9791dc903060f7958480d302cc7208fcb1bf609440f7826d009a083410881fb0056408c8308f6d0b9617a414089b303963a4c0f780b31c8237ec04f826d036e199c11c823d08da01a417d85fa80d3411c0188069200e06d407b87990f7a03040c3850f0db21c2a059c0b31aba3f2c4b58250816709b47e5825105063db40fe809c81630544811403987d6070a00bc017140100c61368fcb00723db401881fb03fa357404ec98f20c100c61778e4100a23f2c0999067286a1f9c3f587b30f5a1f0404e86a720b2207c6ae905905de39040188dfb01de027c0159649298a030c1f58455016212d204ec2ef1c8204cc83394350fd61f0402885df1f9650546fd809f0186115c82c809d0166207c6ae40b39f960bbc720813320ce177c4959414813b0bbc720813320ce0144a1a87eb0f8237ec04f80c308ae416422a87ad006221bc6ae80ef2c920274a62945280730bbc7208fcb006237ec04f863f082a00e40ea8b6f04ee41840598d5d0e1a069c77240b380560fcc828913b0e2210d405941d58c7e10541288281208e0bbc7208fcb0266419c0188cc9199a085410c821703ba408c8308d5d01e225a405b847905da0bac0ea905107ee0fb402385d7095220d4ae680c4807318fc20a8251050200e410c82e880730bbc099954b07d6411c1288dfb1c823f2c833803116f6115c82c84a5095e207c5bb80ab118a03146ae855d2c9215e43d487b9108e0e540d081a7103a1c443e38ae9027e41442718797007241a220acdfb05de39047e5813320ce00c435388c120b2086413b83eb082a357447981a48c7f04cc8338fcb006207bc31f86a71182416483582770e5a1054811820d1ab918fe0f78fcb006218fc13b90610422083c6ae9023070a1c3231fc2510502411c0998fcb05de552c31f906b103e3574108820d20c21be639690228c7f094409990671f960bbc720803120b2115c14f82390c7e2fac1b48b308cb725a41fa81d485d30fac09988c120c2) (q (ReplayFast.packedGroup 6 0xe9e1d483a715750f2616f8f14875347940d38a40874f304c08983a717820c7c380857523060a9c1b1887c874f304c0bc837106460d8c1ce81970202040c48b4387a0be380421d9054867f2a8c19f895701890cfe551816f0302069c55d83231546264c19f837106fb0724609433f954605bc0c081a71576060c08083371826065c1d082a1120d0cde4c981c88623159483e42ff8542290a040c1a701024322177c2ef180a453c55b82ff22e605d4949878f1636302413f84b926a62f641a288e085ff0bbc88b8c0485df0bbc58d963b14790bbe17782ff17b24d4c55b94452622300a17fc311156e0bfc60483712c32285c807921318050bfe18882ff156d0bbe1778c088623285451e42ffa3c2044c28f9205180e21e4191955f03510bbe4c681c885db0df43a642eb863e254a174c2930f490b3e36186c504310a967e38d3d07e23f12147c3f31bf109de0078f5d040a3bf212ac16f2a5909263c681fd83fa09244788db304930a4c3424237858a405a118c23b0495086682a8d6107e2417a107c1ad103507f6107829303fa1aec11b420f83fa19f434182930d190836142822a83fb186414986cd03fa295c34882550c321924376856283fb1864366820d03fa1ca427d93c7052612ca106c2930e061c1c33241fd8c321b34a038731065646fc14981fd11b61924376828f03c24ce4261824883fb186440a41f182de123a0edc15109fd075611c8938839f1dec8a08bba836b13242d0844d10ad05a61b8816882af27e40ab963b15bd055e49681c916be055c0e78b5282af06d44b489f902ae2d74496932f1072156c2ae848d16b62d5c1e58b54839f24b40ab8b5d036a07245af81cf12d22a8c5ab89430916210c2979597218e199c05d8b5918b611d42398b551ade0f9421782990c4a08e45ad8595054240b20e7c9f902ae2d740da896908f220e45a98aa326722d5c0808943108614bcacb90c70cce02ec5ac954b16aa4bfc5ad86f52812043498e90ce836b27e40ab8b5d125a169c5af963b15be1e343d28617046e2d6c5aa8479095620e45ab8b5320fe1dfa0cac363107905a641083a082af445c4fc415384d209c413684b122763f443648543018303b407582fe816703040598000803702d42ea801b039502d62f08db280371e8400d88b7001a02d499c876e816b22dc01f85d505261d6c05a86ed08da1c8c615401b8036372a0a8c293002a00349c08496827b40bc81c843f112904ce1328269000104464648d4681ef000431e809d0d560e9a060c0c1145237da060c271111102ce7f482651c2102c6058827104ca3f52058cdf31ba2099c703409d9bf209a422c409988565522038c5310c161e7a034cb6b0f3901861a281ac80bb0f8c399403185260722016c3e70a2601842f940298e4e1d9200cd319030500463c984ad229e035c00884a7003216642e9948d0dca143c13f8a45149e27d451c945f0fa2180c4578493010d00668a780d70032004413f89f5095a29142538a4f25261fcc3298315095a129c29193db18c6089c24e824a803300442be8687003216e2007d3ed1f9207c479e4001801e00043c9906a8003003c0ba8571038200041508fca800300c4014800f02ea00b4823850f2b5615c40e08239127a066437094cb0002419c0ab88bb20c2172c2bf402d800201a483340298052003e772906b0f0600b47e582a120d6003c3c681c0801f00b47e582a1053e017436a906b0002419c018807101ae216436086bd0d1241640cf89e113da120423e89e913d614cc96f8bcb001e13a424b4071805a3f2c835803100e21e348ae40718002419c6658ccf006204c40d6816921c200b47e582a10daa41ac5b980711f4604f2038c29f0002419c01886c10d7a1a24341905920c201c4136876309f2175c828844b284e0c8c8118215043a3db43ee8d5c80e31b9437880c107510176000906700ba411c034c28904a101760188187035a3f2c016906b0002419c1b6805d00e20e541b890230d0e0d340a88153141255bc515405d827a0a841b8890d14c500b67e5805d033e01a40f7906b005a0274830871f0132357410686f8813341a4018858d01324fe482c83eb20a216fc3148dfa813b00c405940718002419c01886bd1f96418410881fd040a02c46ae8f6d06223cfa02ec06920d600048338031035a017435e8fcb0162418202ec031035a01a402e800905463f2a02ec02d0002419c018807120b21a5c02e40718002419c01680312a0d01a6016906b0002419c018806901ee416436084bb00e228144f089ff140e250c421852f0d2e2822038c0310002419c835802d01ee416404e8e410d8201a40d684bf07d604c40478d5d00e21ea43d9893b1bf503de0188069035a00b423c80f70b1225b402e861d113503de3c6906a80d3067c03440c18de225da04ec6c1273901a6018806902d209b41888f6d007e09447e586d51bf6061c0009067013a088483080c105163902060c09f00a256542c8409daa16367c19f406984da00c42c78dfb1aba00ac000906700d21ed449d80af1c8202841458fa080d300b43d58043020235746fd803101ae41ac000906704a201a483086bd039e08647b6846707d612fc2c4905880d31eac3f48d5d0002419c0188069140a27fc2ae851f0aee211c3e390ad03b62482034c5f51aba000483381c707aa2584b2489810455) (ReplayFast.packedGroup 6 0x26e984801681030a9c12e40639ab2358c19a806280c3305c3638644802f00c4030801704923052030c031002e291403091170335018600b8a45002e01845e1963b16460db40408abf063e17ac08084dd2672303c4d68be081030db408d8017034e47945c68be080c3026c88b8017289e01845f0809b24b62c8c4cc819b067e30042ae8081157e285c1d38c0e8137005ca278a4480c3513c00b80611646026c5224061a89e005c52280df03360da4a2780171332020455f961b0bca205c24584852baa018460040dfa89e005c88b8a4481b30da42f2406192060bba00bc01700c245bc0cd406181b2045485a806101be021c26e832306be040440240df81be036408a927f090a0bbc23c90b50526005c0a681732c762c720a6c5092b424ea2030c0df01b2045493f848505de11e44a190b50526018400b8bdb17ae28b4aed8508822b0a4c06f8061002e053419e8163054628b45b0963b277e189408a416381b201840a68323002e05a496b8b0a829b211c3e38843232a1d041b584ed01b2147c00b916b0309045606f80d90a3e018400b896f12e62f6c585855b216a0dc4b0c961b0fb2574c8ab8843108a223c3b686690cd605840b181652b2e180c37e811502fd050624287d5232e49fa06fc0d900c2037c5ef842706460d7c60692131009037e06c80170f1a3ba41af806112e21e945ed90b5108e1f1c0988323142e057412b8edf161658ec06f832b07550366030801701b20504553813f0f1a56d20a0c0d90ece092400440d98282005c06c92d714d9036614980d900c2005c3b3837d029a0acc868838f110a2c020a6c01725ae27a206cc06116164c4406c918717b50506030814105260ddc0b4835f054628b4553814d16c105ce41083710d3601845ed95d5265e20e46148415010d05060308017067a05041af9285154e4c445ed41418526018400b831710360dc40c387671dc20e3c0b98aa7288a0e8c1d4814082e701ec0b9414b85420652030d1e5002f005c030847d033e069c4f44061802e0f540cd80610262147c124814b099a109c08190b504fe211c3a587c7215a068415082b702f220ca0d0cb2112d2068417682ff0471052e124801700c2052c13f874b056a2c8460686f5281213740d9866310450ad615082b7163a241c99c8823281109fe2258b0a82970924191801707aa066c030836b06be2014b05839d0202204c26e9195181a1a9c95540df9766109c5df401781be005c191837102960ad400b8371052609fc3a5878f07161d7c52e8c0c856b005c1b8869b01be0ad40d582930e961e3c1c5875f14ba021a15ac0df002e0c8c1b8814b8466066a06fc01726a60c8c1b88a2d0356066c2f58a17020213745ed401780c2052c1cb83190642037400b80df034e28b450f89fd0ea60e8a00bc061002e03740cd82a10d36052c18c80d7153a05e45538839091626144818ab4802f052c149801703360eec15a8aa7027e51143d28ab8856b0c5c149876703cb1a04004414b8526079400b819b07760ddc1b1835f154e2f7c34089590f1a0c540a5832f056a0b8c73541e581ba066c1bb835f03ca037c0d38a2c83cb018406e819b05422a9c0f28179156a2a74245837881bb06ac8a780d680c301841b7837b01ba0dc419b40dd87aa0dbc030845701ba066c34d8179089a29b41b181a11836102425e8fc6889b05e43a5816f0646147c1b1955f198a205c8e0927f27a612141778c1b163a262458c436f80c2115c2268a9d06de0c641d08813216211f653681a101ad115e8a780de889b0a4c22683d50336147c1758b010342287a226c32301ba1a6c1b8816924be0e840cd81970716040c5df40dd81ba09fc0d180171642113492f8968889b037413f81a316420dc4030837b066f0cdc0bc40dd80c2066c1dd851f064605a44a98249164225a40bc80dd06c6331460643bb81be092409f406187760d7c030844b834228b21ddc061034228b403081a3033606843a0836b0e9e0e7c3338813102e46548e0876d09ca15ec23c844b0b120eec7c882ee88971e347e8440983360eec23582ee80c301849888061229e066c2048169107a069c043914f250a066a204c061229e066c585836b26222c7428b855b06be4462030c061161629b41b5874106be0c8c213909524262c72030c06108120aec553844b03360c8c0b4444b954e497c5d9837103562a9c4b8838b00422f6c1d581030646250220ac90316d9102613f819b107a05a41af8323154d0186030827f03360654030827f033624443be8a6d1616147c1b591190ab61e9458e406180c206ac0cd840916421df45368b0b132e1d3c28f836b05de199c88c95f30aba2c62204c1ab032a066a00bc27f002d0fb6151816887ab06ac0d189e887970c8c8ad43a98dea2ae21d3c6f509ba5024080810d22764c7456086fb0a6d0df686481730e1219c40c040df84fa04b406f837d22024344043437d8492037c3b3800903364c4458e8bbf010e0cfc1bc848b1585037e0cd827d0ece092400490b51086036450a837c81b3493c06c80de86fb09f40968a1f216a210c85889e881bf02ec23182ee81bb05bc3a5856f117a42cc053827d01ba1c7206cd24f01be52a406c84e8866f0d8c7e1419b86fa2f7419b83a7163e0e040cd8a4086fb264c1be8a41075258ec58f43a9875229044c991ef01022f021d4d3531575))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1508db12c6e108a009c011267200940478087068a09f400981ad069a04140968a4c80270044012808f219e021c051824b04861974326933923a21e341a280310e9609f40b7819f03660e0436580d7248e04ac07d90ab004e02ec0c8828301c6004c01e83130e2628045028a0704fe2822051c0112672009404790cf010e47443c6874b02de21fc051856f033e06cc1c086cb270204ac07183830cf5028e008808f23a21e34867802510fe021c1a2827d035a04b421882ca811f0094008808f08be02d4012408f8de60044012875b010e07f4047801b18c9023e1228252810f1d2c4619338804b02fc008874b0186036c051819f2622021c5b68517035206640bc887d06ca0a9c012808f002e04644f593cd1441023e0129311010e42d4421819f02460c64190808f13c9048e9888087216a213c40c88431006067c1d082a3011e27944f0812305e1023e98880870a2e2db429a93cd218e055c511861d011e08b41ee9588804b4c4404390b51086200c0cf8011149e27d451581190632009417880171412048e0e9832f1df1046699d92fe8147004406185710145036e00882b70022239c061857104fa06b40e48008818702fc00888e704fa030c0ba81a301ba1e3c1c591d1010e1b9406d89f5149e044c2af83ca81b700443a584e101ba004413e88e70716021c28d878f23a21b940d1914f017e0e34191875922b604e42af87c3144242c44f540c380220adc4f88011035205e443e8a61083a289a05fc9070021028e15b81ac802300c400880a30526030c51a80db2622021c2ad8517017e28740be93cd13cd02fe14980db017e0cbc0f29311010e14d40618011146a028c38481232cb60ca44f384cb0296574c85a86670cda210c51895970ad60d5c0ef90d503ba02ec28984e905324b9411e84c7138d036e0618011146a02fc06b80db0232021c50b915913cd046605f80db06561c240618323002228d414987a528121bd426e8527115a28dc0228d0327f6183495c801709f214f48cf866281b7030c1918011146a147c05194ab143a1c045b995b706c60b8c23c94950aee021c2ae86f5145e198c2e388668187028c008815b0186035c1af83751076036c51340c382b60a4c0518011262205f404381190185056e14980bf01460044195815b03ca0d7c06b8323204e1e3406280dbacce036c402415b817e065c0ad80171a061b9437a80870f8a0404ab9875882b7028c3a0836b032e14f442191950eda13bc4dc92ab109e20644238825091a20e428e8011017e056c1958709052645640ee89ed0ae60d7cb05856b06ae0e7c06b86a50a6a048c0ef83fd0a2613a4b0041978e12028c05f801106be45644f893530746427c06b415b86d60a84aea878b102e470429e915913e104668f78f8d13e1030e051801113ca2874a228a26817f030c05f94ab0146004408c89e5143a289c4fc8821023f0d7c7cf41198146004418c8b8713ce28d42ba83772bfe0b2416380d70f8a159a061c0bf052605f422d80d7018652ac0518011144e28d408b8b4a818702fca5580a301861d04b33835f1756021a061c51f017e028c50e89fb16e60bac1b182a30d0a28da05fc0c32cb602fc0618119010e1c24051801101ae0c8c08f836506d6264451a846b0176067451883ab04fe490c51b41198526046208fc0d7064602fc38480a30022109c51a89fb216a067442783ab1032490c1d082a3146d030e05f80110a1e056c043811f0492030a0add40926221fc40d686e9041d047e34d850f017e028c00884cd05de0c84151811f065a035c3ac84270742065c4f3411f8e12083c09183ad183e14d46548423194e25544c789b121be2c1a061c0a30022031443d89f2817f0a4c05f80d712b20cb4004965b00221bd404382ef06421bd404380a300220bbc15180c313ce05a451a40c386be3eca05fc1310dea021c37280110eb202fc3e28a34817f1bd404384270147004451c8a61014627d405f80d70a3e0d7c191811f1456030c0ad86e50dea4594043415b94121c2406b832314c2236408c8087033a331427b82a32486298a08cd40909ba2134022854e818700445308a39017e035c28f8323023e28ac051915913e902fe05189f511b205f2051c01114724d4c06b80bf1456059c6438a61030e2364384931112b2021c531855b216a212c42195d52206202c4169169031a13c408c80bb06be294417781dd06520a9c1a18347045e028c29f8743053208d433387f50f82581406140bf94c2471c3e991030f8e210c85a808709ba4c44080900f01ad00468a780d7017e004435f40218b8e09b2008c0bf0ae200440e0833702b622e48a780d70ce600441a2838b00420c8c3ac89fb032e483a19bd14f01ae02fc9a98011229e035c05f8a1d117242c41c587c302ba021a05fd16f0346279c4528337229e035c008838b017d0cde8b989f4866b2d0c93f42ff87ba005a177ca0513f62824a2289e085db14ac00b415ba29e056a171c117255909fe242846304fd0ad618f84d884ff210c93f425d8d6a031212cc433291104f6445813c837b06f436742578b3a125a11fd587049506862dd8cf11a7a34d439d8d5e8337195c0bf41959bd61e7a0bfd58704d905ce2988a4882cb131412c913882c705ac0b78d4e815b009c0bb823f0159053604580168237106c00b41158aa61d8206fc4c70ebd) (ReplayFast.packedGroup 6 0x43f41448175039e3dda0bfc0c512d2500c42387c7215a0404b0f40ff9a9a33e46bd8d7900061aac2d880fe82fb342472583f31ca505d645983a5051207645dd80511c8d054e060873c828b06dc4b388aa81ef50cc06bd56d000503063c8801b110623ea04ec5d12a65025604a809d10bd02fe7ed83f31fcd02de2938d370b39027604a891d2bc1025604a8867260e060c2278429013a151c0c080330fe2011c2eb8165036e03c412882830ec6070c26b96630cfe1044391822a813b025408a844e812b171c0238610806706dc01f80330b5221540db80330b52326a019c03f036e06040c180ed00663a24229844f0fe210ac04680770b3a44e2019c2510306220c2e34025802e12bc008401d802200740008175004a00cc00b80b70f220254a3781530d920a3c6fa4095803a09b404a8527044d025601980b7002200740128791002e00040ba80bf030a579c38f8001013a03041f98094817f00743c8826d00221e8405f81a70a6a23dc39286790f9e087c9fd40bf817e007413687a1006602dc01280c3096a15ac15c825108be489c0ed40c3a57e006c3b140bf803a0ebc00840b78066005c012801d000205d405982a507e202561348df4806700740198025016e02fa019c025003a00040ba80110066150c04a80b78c3a018204ac001013a094407580c104d205f46fa8d831b6a02dc1428dfc80c309b40a283028067009400e826d04a2000401988f301ae0a1407b4033804a00741368033043e085407b4033803a0004128861d041a035a012c17f003b007412580250066519c0198017003a01843b880e303220fcc0c44033803a009412585d1049a096c00884a5096209bc632887f00661d6c8af809500b205ec06182990d3e08540cb40c3804a0044252801d049612c4019875b11d64b8404a85d10b3e09bc03081cd00160a640f6829b24c1025600e802501860042030c061003a092c30e809480c3009400e801100c2030e0758d9480c30184395803280c3007401286c5049658a42e880610f460a62030c0250d8a007412596290ba20044149821f0c1a18cc14c862b0d3212544744025803a092cac38025003a092c44195e0804b030c00e824b0ba20a4c0128061033618b427c80170c0e31920cdc621054a06441f8818999e2093c69a40618186249c00e8621004a062400b82a500c207bc0d083f1032337d41278f9a80c30624061801d049617440c886c300c106462cf861e831300741258095031200940618011003a092c2e8824d04b60a4c10f938918ca21fc317855900661d6c413804321fa0d520c4c011019e03c2061c0bf004b08fc00ec0110c62007401280c3017e03c42e780a518ca23e4223819502ca16f2061c0c3010e174431886f6818700cc06185bd1896111408cc7570c8d030e01293f70066312c2de87570152090c3188c650b9a36c400e81b11e1a173c2d78011031217040ca81a7278611a422a895d002e038c06186a50bb642bc062813f10b6217441f88510cee19d45b9859312d21bacab5811916ed062631885810b81009600e8011004a0624258819100c3005c6d9913b00c10626078828b0da5009600e80110d8e02fc078819b0506053a00ec5c50c620044149801d002e007c0788283014a23e406780d5004a1a4c019861d0e5a182c15681cb0312261c18c8156804b048c0558cd50329007e2e286c5094a319200ec011004a03c402c80330c621b142e28c65088a1124a04872d033e091c00e800d003e069c087419f8c621714632801b267206542de844312c506662238194804b009400883eb014a23e40678293267218943bc40258b8a18c4012806118c900960cc82a5014a23e4143821900361cb40128987072a0b620ccc0110c6203ac2e0419784aa0d520cad489010e312a0c8c4490d8a1b1c2518c17002d035e06b8fcd0d56418a071cd3d01c63f220becdf503fe37e20bacd3d04d233c20a7c0f1037a173c4ce86b9014a23e406a85050eb602ac0a7925d2671053e07881bd014a23e431882930982065423686e30a22072c1a88c4b0ab1052e00c913904d903ce0798010826f0a1c12540efa77a004202ac18500aa259c0c085572b5221543b14055a2de015402c8181029600843a8855123ca152c00880f50e2e033c0c2829308c2142406a824b04da18c432f80ef02ea056c96b867f026e2204159898b06a6190a09bc101026e0c34155814e826f092c02c828b062e1c4c09b880d15cd04de0348b6d026e05f44a4812115d105f65b18a8123b22b8a09bcaeb026e2a1a0a7c3b700d20ec2077c4a10ed50166077801080ab06040a5826d0cbe092c31882930302061401e849100b201542a58551077e19fc0a7826282eb24bc008415b871200420a5c16f02da0614434896712c607342b08250825b36cc4b18790825717740fb87ee82471b0c2e2894481c70fcc7e2400f801e09dc7b54061859e018206dcd2507e63d8206bc6a10d3a3f22061cd5f20a60fcc83140bf8836191400b40a38962005a047d053087637f2009cf791c2a393c81e908b1eb2027c2e181f30b350046008801323c90096441933880270094008874b02de023c8e890cf010e4ce4051824b0026132449b82b1017e15bc0cf835d10d648dc06b803d0c820d8c19189870e5a106c1e08016817f0044012808f010e4ce48e8878d068a00c40d6834d0012)) (q (ReplayFast.packedGroup 6 0x18c463280870526006c6d987830132187c236801f21b2137c49b80f12402516c1a5829c813336cc396872b18960e0c2d085e90bc64de414e830b106d022e0148003000e17143188c6502fe039c00e801b1b6636c439682d5130d000e01480070b8a18c40018c64810f0a4c0038029010e0e0c625824b016a36cc1cd81230eae026404582230cb2261c07d8536811700a404383831896001c0bf8db30496048c3ab839b02f648dc07882830e5a0892043c17f034e00a400385c510de087c001801d2b0e4fdc632825b1b960934317915f0eb606540bd88eb099e03da030c41b002e018404380bf1a85021e1f783f51a81018620d8061002d001e014817f000e092c78686310116005c6d9808701da1b1c00e80a9014a0fcc059890a8153173c2248c64810f00a4003824b18960e0c0438db30eae02a404580171e1a19041f780a5016203c414180d50332053c23d40b3803a097c1328ce88163001c786808b002e19041f780a50052092c62583831b661d5c054819929e5029605280db12fa374a052cdf51e7209847e2408b800e0e0c014824b189636cc3ab80a901161294121849b129a5222045c08b000e092c0148c4b070636cc3ab80a90486106c07880d5033225340ca408b800e092c0148c4b070636cc3ab80a904861d6c149817f01da039c0428079011602340bb85590162029432e813512990296149824b18960e0c0548243004e05dc2ac8631014902c632b84991299029663284472bc203ec8a0837b066214c43df400780521744003817506c60072043c1ab02fd01867f38d4507e23f72003c029000e22c401480030ee24fdc31d801d00c249f436388d4800f00a40018017037e021c1f783f3014a02c400385bb27ee1b1c6a6826519f102c64588028814b00a4458801c810f00a445880290006561c00e85ab27ee01843638e0f04ca3f92030c0290c6203c40528087048d00a60bf8061002e00a4136814b2b0e02cc09940298daa09b422f87910e3e00a444382c10e921d1c2a088f680c31b54030826d0f22172c443860b09f101860bf81a72c7609b422f879100c2023463781110456023400e82510cc20a045dd80b082230944136872303121d8c0a8850481670fbc1f980b301da044400e41898a4a089a0bfc2930caa01540c0896702d616a45ce4175811a24a20a9d09b07e6422a0a2d0a31af60fcc848413581aa126c1ee8c5b11d214c4aad4133826a05140998fc48297116409987751bf1044608888c911a1051609a813304e23f7a09acdd31c1a099c6fa411d847a092a08cc7c707f64b0c09a40ff9b5635f42c88d9c81b709941358f1281af03ec06b873723721b7a06bc5270f35030e1f295208183235c22e8272813b3dfc7188fb91f7a15147db40958602084c63f82011a3d00ce2f385e308e900ae2ad928680070254224802b09561294019809d02da05bc0bd88d70006030406d801d01ad0306060801d0b8d030606085ab0b8d030600b962907e61dc42e34003813a05bc0b688d7005605ec04a80c1034e12ac2528479006623b4b1d8003018634f406dc5bb0b8d030e08e80c3053e171a001c09d02de05b446b802b02f6025422480c101d6069c00188ed0956129400b849508f200ccb1d80ff0232036c08ec2a101ad036e00b81190c76036c08e8a8316ce2b9c1a483610b8d047603585f914ea2b2c12e8871218e0a643bb8ad8823304fc03580c281b7500c42488730a3a1acc24180db07e617e46e38f85069e374a07fc09d02de05b446b802b012a03ac14a40c3818a04fc57480d916d10276060809d0305030604a80c1003600cc00e802b034e000c25280172b0e030c222861111064e5c0c185510a9605bc08c85bb0b56133c1f98771043e03de3ae83611559030604a84a50182035e2e384dd029503062e38909038e07bc04a802b01d6000c2528033036e58ec21a8251116608ec26a8093126e11b42a085d903c230ac391832b11ca2eec1c791390b3a012c03680651c6a3d7c6e880d72855019603286ab117e0bcc6db406d9ee6381406b81d880cb391470380f71ee900ae01981b70302259c0b58b9c800700cc0db80030056069c29a8055067a259c10f811c8057025425284ab000600ac06082732c52019402a83e9113d019604a84a50956000c01584490182194403681b70b9619fc1399629006612540e2860d043e150413184c901d603fc1cc873500ca125c248950f0e1643a414c40ff84c6132436e86db03e20a64a18923702d605ec512406d836e149ca4e88110dde1502015c095094a000c06081b704a200ac29393cf10220b9c1ac868a805744e439e4003812a000c07580cf0289000e060803311da025425584a5002e11e421a8059034e054c22487f1086e07bc18e80ff0006395471e8e530d560fdc0c44003886a00cc4768095095603040a98449094a1fc40f780ff086e0c7489c860104a2175c00b8479036e01340ba8e19000600ac3da87e90f5601b4290817f0a5a0a1431b8f7b08da1764a194175886a00cc4768095095603040a98449094a1fc40f780ff086e0c7402c81a7002e11e41fb81751bbe234c0c4c17f027d05d621a803311da025425580c102a6112425287f103de03fc00b83f7086e0c7489c860104a2175c23c81b72c76000c01587b50fd21eac036817f0a5a17dc14286370cfe1fdc0e181832a86) (q (ReplayFast.packedGroup 6 0x1dcc5f640d7844201dc06b849683b30abc43682312bb200f403b8026839f25fc0e4415d804a161208bc009018a073c1b681b3063e045c17281d903560574018838f17ea201c99882f50f8e0a9c0ed83db17da1bd4a04801f0599076e0d28c2f17d905760ec80ed01d606ac4bf800306da06cc18f811705ca00c41c78bf5100e4cc492f863905ea0bdc3e382a3054e074c5b38937052a08f42a0822902ba0b1c5f68a592812048c00f41d986da0c7c19e8185030204040b0937f0a3614841498055011a0164008802517da075e0678624839f06cc0628b13039706ac8b740c5856a0c7c06281cb2bfe0db42f581010526060c0b0933f039b07245f841cb8366525458840c5801206cc15a831f022e03140e68b0d034a11e40e541cd822e122c0e5d21310e9031600482b50a3e0c7caff836d0bd604040c18161216e440c42193d30a7a031426d8125031e2fa20e1c0d50115070605f82ff002d06fe3a281d722c900260d98008837b017440d40f585fe11c2008c0f50021048e0918010824304840084085810a0042051c0a300210236046801080f301e4008414d829a00420dbc495002103ae075801081d303a400840ed81da0042041c0830021035606a8010834f069c00841ab8356004203bc0770021033e067801081a30344008407580ea0042065c0cb00210326064801081cf039c00841b3ac76004203dc32f00f505662a58158835b000c32141a582e22702015c5170055068e0b885a481731c244564023804602e20a9c1532365008600180208343000c27a419f80061cf20cdc00310bd066600188e4832f000c47e4195800622a20c8c0030b450626001887c82ff000c237417b800607d20bcc0030cc505de001893e82eb000c32741718006171a0a9c0030629053e001865e82970fac1e8414987d60f5a00bc41f002d04fe20b8016826b106400b4133881a005a096c40f002d04961e180168247129400b41218936005a042c085002d044620380168217101400b41058806005a07bc401002d0236046801681e30f1400b40db8c16005a069c413002d031e205801680f301e400b40c58a4a005a060c3df002d02fe298801681670a4c2d640ad8006031a054c0030c4d029618d801081330f8c9474009813202940548009027e02b40598969016a1e3c06240b5863e0db411940b3815a02c60018178815b02640548009027e07040598009027e4d4c5fb40a98f060296052875f0e8a070404c80a50ebe1d14004813f23a247fcb0c8ba911f5029604c8171001204fc0528571015202b4421884722061f1c8da86f5016102ceaff812112d102c604c8009027e1b948b2900f26762fba056d3af0dea2db2054c003121e171c15f890503060c1c0d640a582e2070204cc0991246072204cc009027e070404c86e50dea459459b40998006026499c8101001204fc0e0851f03ea2ca42ae8577108e1f1c85680a88133002409f8323167e248c0018b1523fe0d7c21380a507160262054c17912d1029e00185b327d502965f79111166d026619180c5061e582c8d1853b0aba11e474a8b371652171c4e040898292125a043c1531aed01c630e801680bb0224008405b8006171c8b340298006135200fc007000606dc02385d702ca4b8489d8525003e01fc3f882e703de085417486f5031e13741c580c71012016c87589370122176403883df0be6021c14582730ec648b402e852507d658ec014838f1776012c04c8d651ace34ac45f8d3e8133026471681a51b6d02660ec87eb0f5a119c7038e05117e3742043c21505ce0f7c2f980710dea202426e90eb05d206dc1c5818f0a4a02644c580872c7600a41c78420810f4e74043805880bb01748db40918006024204cc3eb0006142c283944d10c6322c61f87ff188a316202dd2e1008e01fc17386f50fe20ba40db838b09ba44ec0038003219e09cc02d850b0a0e151c2a5856b26260d6c25d80fb206a3104056405b8006011c2eb92e10dea433c139864f0e9601fc1738809036e031c174838b09ba007c89d852502ca001c04c8401221203e402d91e5010e4924014801504b101fe03f804725721fc203fc1b70bae4b8489d852500fd02660018525036e1e7c20f864307c203ec013816d117a029c045c0f10021021e8db81ad2976049203fc0030dea031c39b407d8a96060a00fd2e109ba042c9704007800e01041e9807d003e05240828293067a009a00fc00700820f4c03e8293092d006e7a882df2131001e00d800704d9006ea798405081e01044a7800727f21bd400f801b00f20a4c00182310c49006e149800300fe168c18a801b221208c42c3407f8a4a473414984c500060c5432f864f0662034c046807f0eae006c1df80f9004e43dc13a4029a39a58ec9c3401f8006197c292864f003d001e9fc80030bae4b8489d8525000e193c311801f8dea218200dc5690a8e15242a5856b0036259200ec69508d9006e2b785690359001e128913b25c201040db80030fe201fc45084968007004401480070b8a0a4c00186570c921b0c362801b0c36182400b846d09662e5436e88db262e021c00e808b043e313c132801f057a0b4c6c5408b800e00a448f8002810f21bc11182a8803f37a46f383f119dd006e003802900061b0c2e28db3025a372c99c80c08007021c2f6802900060e0c62589af011600a400180070b8a) (ReplayFast.packedGroup 6 0x2fc09280f701e2598c056922c81670a4c0a1966301f2043c0c095a102b202ca06bc17104a10336066812281a705c42a6816508a1033606981630199034e06680d30072060a069c0cd0dba05c400182930032060498a82ab01f64dbc07680eb04da09442ea80432b5209040f18026819b05c437d8194818b06a400a40c38472005204bc00304e5024e29686cd001101ae2f183ce80230234008405d81aa03ca015cef700563abc77182df05a23bd43918eda80573b1c02a8ee3002208741cb8eda80533b8c76380f3026e0e4c775402387b21b3c0044015818a024c04b81ab0046030c00a802900d60672014c0970356008c00a80c504920024014810301ad00a602e81b300522c5c05f80970356008c00a90b5108e1f1c421882d019a030c062851f161a040c0158139076613c40698b0f05fe048409a40d38cda4b6202ec05d012e06ac0118015216a213c40c80c301260a8c8f083a08053025c0d58023002a285c0624015819a030c06280970356008c28f8015012606cc4bd8b1100522db42bb87cd108601ac0e681692b2e0a8c05d80ef011500a60d980151622030c04b81ab0046024c124802900120fb45f840cd8186031404b81ab0046147c00a81b300ce033458881130f9a04ec29d853916da1f0c8f9802917e1033606180970356008c033819d0189030e049832501890056149809303de149c0db80c502620054001811d04da08c4ad280c306621c4c0f581e90a06167445a40c38526024c0f78527036e0054001811d04da569433f8231012e131461b8207012a1b0c38f8009239a527406180b70266022a061c093018a01ac0d580230a4e123429e8847064a046204bc09303de015200ac09303de015429390f10526024c0f781b7018a04c4076824b04da18c4ad2867f02b2060c061949d002a025c069810b024a072200ac0c50262024c0f78527036e43c4076826d049618c4ad282930cfe05640c180c3293a06ac01184c5002a01e402b84b710d202f46368c8d118e1cb4004848d19c9030e149867f0a4e13140f786ef09ae140c03f809700ae12dc3b48c6c8127024c37a80c2812706f4049807701060a4c24b81bd0126020c149811706561c2406281312702043c2c380fb28c9030e0de809300ee045c1498527239a02e42ce82210496000c11d4093837a045c14980c50262000c06681c5038e024c00a8151092e030c06e842b03461bbc26b851481bb06f400180cd038a024c062813102a2071c0f280dc81870cac61c4093800606f406681c5022e0a4c2c380c3037a045c195870928ca024c0c1816b1a9e489a061c1bd000603340e28293022e161c139824902e2007c0ba9409037a072c06e8023001214f442387c7108a180c00180cd038a045c1958293036603140a38b11201e040424b81dd185614a406780c326ed051e0628c2f0206076a08bc1cb004606cc0628147022d03360de826d01ba03140988021029e033400681e502a103360de826d029e092c318829303be189406681178396008c08b81ed1769077ea86932b0c1a1cb427c80de83b706cc58892d1161903760ed8023035603720edc071017e077c0ed86e50c6a07b60d98117018a285c57f41df8366045c062815d176a051e0a380311775076e8b280c480ff036c03f41bd837a072c01141bd818a0c8c0d98131037a06cc57080c5031e13740348d18822f092408b80c4839304fc0038016836f1fc446584da82ef01ac29e848d0bf2211c41287c72902252a0aec07106560774046822a81bb0bb40ae40c99f721a9c81b40c58192055406e81b7155223bc01180c5155606cc53589431086431c0e48ab2818b031454d81b71552008c24581df05fe05dc55693411086076c535812126862accacb90f90a5d05de0bb81db14d505de0628a9b02ee4d0c5594177836e2aa401189431086077c17f80030ad6031454d88ef2b2e14bc05d866706ae11dc21685530aaa05dc0c1810d0b0e0efa0efc003036e2aa4011848b11de076c53581df09ba04340f681070aa61d1455985ff147d07b60ef84dd021a06dc0bb81e5817a50220efc1db14d6008c0db8aa91cea2114415884309161574556953725fe0b5c08086e503060584913863b088214fc8f9958f1565076e062846b153506de0db81b314d506de0db8029156506de06e8023036e05c406e8023034a49145568cd1155506de23c81b702462aac3368a3e81bb03748b741bd96ca29f450b8ae0828f15c4062814715fd042617082db203d03be05180088193069c0648385037903260d3818502120a4c0c08491034e03ba062c1b30046073c06280c914d503160e7836d004609240188009018a2acc1bc837f274e1a9c245848d2ba62aa40928aac839f069c0c28293067a01ec02a41558492002206bc7c500561b941d9819881930924062405da37e0022011c02316ce0174557832703662c4c089824900120a8c0e78bf52a8a3b641d081610f9101fe060813e80bb069c02a402392fe008c5db8249022e2abc0d3832f00ba055402c80c900f5008e0ec8aaf00fe023403b808306561c244bf849703ba008c8b080d680ff06cc0ec8aaf1626000c195897f03ba5764615822b038e01c403f86ed0e3e02a20ecc32b034e14d402e930a81af06cc589832b000625fc0ee81d9038e071403f8c2b0c1a035c453407f92fe068c5f2807f2812)))) (q (q (ReplayFast.packedGroup 6 0x1240758d0e81c7000c04b8c7719fe02a607580a880cb06c469e80e31f8a1ce42cd400f801e1d6c7e88003006a01b40328005013e04ac08580e9021d042e71c82831ec50196001800f0eb616dc2cd81ef01f207dc10482c5029a3da42fa8fc106621c2417d8305017e01946518ca50a25003e2db8097000601b42fa810b013e166c0f780f903ee08240a68423066202fc00782df058a3d9c17d8fae801f32b46558fc7001e04440c9410b80da042c71980e91f8d042e036810b1c72043e0768e20821703a416f8fec80db044c0c5806d012e042c0668fe51e263f1416f875b1fc5042e0368003012e044c08584790072376c78d8d4906820014325406d8226062c087806d1fbd062e001818b021e044c2da83ef0c5237620c5c0030226025c2da83ef0c5236846e7818b0eb60b7c6ee418b9bbe3c7c01a858280a30144095415584f2166a060c1ab00d1019664880c10de61bb4032404780060d941b38046818f000c06240b186d602c40a4406b80d60552005c00b02a900860108154816b031c0aa401982aa006405a405b80b605520bbc17702a9052e00c814a831300640e44141828205520bdc019171505e63878154825304a40aa417592860552059c01901660552058c019016105ce0c5815482e324640aa409d813a05520b7c7d502a905a64ca8154815700640554165a42205520b1cec302a9057e352815482b70a8c0aa41598cda05520abc0191791054e355815482a31a840aa414980322caa0a3c0191589050e00c8c2482770064581413980322b0a09ac019164d04ce00c89148263006447a412d80322a7a092c019178d048e00c89a0823b1ab40aa41198d4e055208bc47f02a90456244815482271abc0aa410f8d520552085c6a302a90416245815481fb1ac40aa40f98bf2055207bc48d02a903c600c8b7481df006453f40dd80322b2206dc01914dd035e00c89a681a70064448401180220152068c0d10b3902de262856b019602da067c1b316110326076805480d71a6c03540c78d360f3a05ac69b28a1005605a8014817b075400a40b989c20052059c69b10c902c61999202813b1a6c5a440958666206a044c3332cb101fe0c4801480fb02c400a4069a3ca0052031c74b0029017e0b7801480af0d2c00a4053844209b2024ccff1c6e0fcc71d4041838a012200bc0430e5e2152005c00b002e0272016c4b71a6e022a012c0bf00fd00868468fe10d5e422200bc6af2075002e064903e80134ce400a4007801a00840118007001a0084004801f0172215a003c171000d002600f811d001a009402b80c714aa0a5c11d8021001606cc46681530011002e33f83910ada02545e28deb005a550a004c023002a0a7452a802503ae01f403480090016014c02f814902e6005a004c055001201040b89293029607040d380bd00c6122c2428b7080c7018c7b88e03188a41d2020c0410112257a03ec1970451008602b80c7119a0a7414b823b14aa0034012801f023a09b4067867f01a601f449a80d7004202ca06bc10501b611b4263893705fa21b2069c01f0b3a0084a7740c7818e0336003801f0041031e006801f04960a1c0454057803e003402b80410173092c141808a80af06e4006801f04960a0c05c849700ae022a05cc01f04960a0c136800d046206e404580570b3a065a04ac4a1093d00962e785c90045003604a800d004902a60ad80a2812b0254006812d003e02a40ad824a8153007c006812d02660254051c22900a9025600f826d001a028c09180950eb6048412580eb026603dc09680c708f208e411d8783052609b42e781750cfe218412580090366069c05480cd0172034c0ba867f10c211b40d682fb03690336149826d0b9e05d433f81dd2a1a078431281ad099603f49be807d0a2502e62e781750cfe005403480bd0172210c40180cd035a034e0f58330819b074c18b82a705f60bc40ab40a9802a215c1148069017a02e442180a90cce0a742f982c3035902f65418b791702057c57340b9928649fc53f40a9a20646549558aeb236a2a1a04ac01f04da173c0ba8293049602543a286b6812b007c00680c7025a03dc0998123017206cc0548bbb2ad601a404a8c3d10ae064c3ca8cb48153007c00680c7025a03dc09980eb024602e40d9826d0b9e05d4149824b01520a24140838f032217cc37340b9aaf64ce2059c26d0b9e13740a5400d803e24cc13682930b9e02f40a5800b001a1892054cf4b1c16391c8408d69013e0d02048c55502d617f2036c01f04d9016e02d84650d5e1a9c831401f8032007a032c2930151016e232898320ad012ea87824a808f1c6400a40398516022a016c0450b2e17cc01680c10b3a052200cc01902e20a4c227819b260e219c0d2854d0a8e10a408a92cf0306131c3908715008a00e406080b30a25006609180210032011c02585d5007213740a44019833e012c390802102e20064021804b2b521144214854725d2067c069829301da1bd438f8723098e598c2f7822a8097012c01087f10331012e0ca8171259e000c22881790e92152414981a101ae03342a080dd15ba0f3405c809101de0efc2ec800302e2489c0c0819503de016c0bd8435036603ac1c78bbb270e012c0f3806d00ca1bfa077c3e71141037606e819502e24b3c0018451008a228c0a440dd832a05c49678451008a489c0c081790526) (ReplayFast.packedGroup 6 0x24dc012817e8053092c00180cd00c9000600f80012aa20384aa18935052615ac413803f0385005e00a811502b603e47f34011806602d2000c0150002011c0084001802a010c00b811505fe00042e5811b027e023403c94228003005400b8029022a069c149804d009e047408c8001072e04f402f843b009240ca02fc0491bd9000600a81a700020124047404f802a005c08a804d00c2017c02740619cbe005202fc015002e00a402f8dd3087a3f7c3ad82d51fc5017e00a8017005210e421d8dd90eb60b546ee4029802a045401483870ba2013402f83970fc5017e6f88014809b13f4311811a802f005401185d1002e3fbc1c38397207a13f43118018802f008c04b804d01aa005c04540518a022262026c1a700460a4c024c5d10eb65024056950f0d2a06b2011c049002a01341288393072e014409e84fd0512008a028c01520e241dc21f8e02809301246ea404d809a0002027cfc50876373a026c0151bee10fc826404b82ea0052024c01524d23fa201ec077007a209a023c1150055011600a8373266605d201dc0150aba10940b140378006002600480c3009601fa00ac1b3002a00dc0e58134806f005401b81cb028e048c0d3818100d2061419e807b02c203c404a835f02b60cb43eb8124806f4d4c0608015006e4d4c0638142806f4d4c00a80c100fa01fc0408124802b00ec01b8003008a4d4c0629353002a01f40ab4045806e00ec9a983712c322ea4004403b806e00ec09c9495027601140a4842700f9011601b803b037e04e201dc003006e147c01d813b056a002408090ad0f861f1c8ca88470aee14e40629191029100ee01d818f029100ee01b8767064601f4058874106be2eaa01bc03b02724c4406d8037007604e49888003025a04c402280dd0e12502426e80cd001a01f441c80b3016e022a022c03b031e04e201dc037099a00c401d804502f603740ab81a7065a076404a404581b604ec09981a7067a06142748075219100ee01b8069034e01f40964037806200dc01d8b87029100ee8f789ad01ba035c0528138806f031c02f80470302069c06d80dd10420de40b28479016603dc07782ff00e202fc0c4401b8036415a010c02102be421a01ac121013500be31585e3077a037a014c00305260944136801f0f6e225c01481791c1e42442e5815121260a2c0fc802f1c961eec22a809f01c624ea014c26d003e1edc14980291c36054c0a88e191c3a172c2f1828c805f178c31b8289013900a6001826d003e225c3db8293006e10fc014805501d603b472a87bb127601343da87e90f5600bc8518145042201ba017c5cb005e3df42f4828c805f07eca17846700d6429a014c43f04da007c5fe87b70052087c1cb9042805309b400f889700521eec21f82512146024c0a28285188a3df2014c0ed043a3b2a00cc0870235003e002824b0ba2188a002c0030186000c00c85b7001e0814002860502be01b401780291bfa37dc0068df5035e1f6c0e88591050a36d2017c003003216dc0078205000a18140af806d0eb6385470e800d1c1e0a1401d80511b7100a600c82d100520b7c00c4029800600642db800f040a001430282dd058a36446f78de301f602241c98e08800b001401480c9010601dc07681bb115500160018029001a003c00c820502be01140248005005e0fcc62687db03a20a144298e2e805f00a40028003008a00342fa817d0eb6006468082df1a0d0016001800f02be00641028029001a011402485b7050a00bc6738cfd006a166c002812a805f16dc626802f0fc21eb40aa806f009e35fa024c5f51a0a39247288d850e720d02022c0970bea02a2014c00f003208142db815f000601b401480490f1200d43f087ad008a055401c8d72808b003c0af806d008a00e42754045801e00640af806d0bea034c022803900b60b7474d404980da00e470940298032025c03680291c7e393c3ad82df1c99006600c80cd001e057c001809700da01247aa8da91e9a0a147808061015638a2030c06d012e012400c802981ce00a2024c019001e057c04b80ed1d62006407680cd012e3ab4142801901da003c001809700923a840558d928093025c00c80ed01d2387a00cc00f02be000c04b85f500920184006878101460a1400c40e3809a04ba00cc0590356006422a80e307e633ec674860f1a21038e77f8da70c1e389a051c0eb0522028a030c00f02be025c03680608093003c0af809700da0124030c0391ea901260078003012e17d400680e300920a1477d806119f6346c6748d11015700dc4cf911480c317d439f80611afa388c6dd8e2680c324943d387a903a21ecc88a80fe8093057c7a78d211c5636bc01b8211024d003e001809700da17d40078f15001a3c4c0248d1307e60484055806101c703ac04b828301450186001800d1e26344c78f875b1e3a36846388c731c4a016449d87b5224e591473093e90eae3c7a024c00f012e01b478a80ed1d45003e007806d1baa012467680ed1b2d0126001800f00da37540068dd307e6082c63b804d1b0203ac6cb400f800617d4007804900c2019601c80068093003c2db8097000617d40068065009216dc2fa83410b36215ca0082dd058a0b7c6858d391a9603ec07240498006003c006809f01c6012471b80eb1d89038e04b85f50416215c1418cfe8093027c00285f50006003c00680e307e6)) (q (ReplayFast.packedGroup 5 0x7ca044005800600c400280130096213c40c8843105a0044005883906d2059c0228acf234e2a940118667000e502456a802502ba047c54340058062000c000800d0056004c01481210a3a03b406a82930096211c4128011001650240048ad506d2059c022801b004200648d38aa502021b941fc87092aa2550c3b185f501f2001404c81ad150e541417c8309045500ae0018013001620e4a0480088053004c0258843220601a40c680bb0302152c2a895a1296a06141498055007a0162009c1cb039e00c456c80131506056c15d80030179004e0e581cf00622b640098acb005201fc03e82a715422f4c2ba402982ce05bc014888f09e6446c8b440138006072c0e7803115b20004090800d2812002456891ef0d1e004c28c8019154220c426884d30656042200ac487002900a60b98014804f01cc00a402582d20052011d2d9002900863bf8014803b498c00a401ba5fe005200cc3b50029005e21280148027157c00a40118aba0052007c1170029002e08280148003000414980250386002c136803f002a0454005826d003e0a4c011955101c2125a005c015002200a40d98115029e003c00980270296070c005875b0035002e00a8017022a000c04b800b1fd637547ed8f8707720ed40508ae5015e085c3d882031ec5002e00a805b002e04540018397004200ac1da80e715ca0874005400f9fde417c84d8397000a40f4125800f003e0062009c0d5029e1d6c00d8097011652ec01f801300ee1d5200dc0150022045412580050035004e00a862b022a00441498013126e0072009c0f3034e022c149802d049600fc12b8012805b001414490571fce0e4c83a4013807e543c24b4011802a00a40d9811500064a4c149856b0bea010c0098667002218ec3158931005e03f433f872b10ee00b48e087cb105201741ab80d51cea069c312808b166a29d403383ff0f090046009801104a2014c01c40138026009e1498027020e043489480cb01a1004e0098027aaa203542394013802a0454021814b000600442fa829303660354045807700a60884111821b0106092c01980130eae009a008c04301aa0042021c5c50b9609b2014c187000209b41258005005200cc0218015022a0f1c00d804700921cb4810404987260d7c0248f5720f60b1402b901480930d7c16f82c91e8a015c79340479fda0f247e340278ad6014487b84750a1a009c07d83e30359010e00a811504da0a4c82f909b06223a94017813708e500ce00a811504da18ec12582930dca1d6c13d905f1fde426c1888397005e40f405382c3046d00a60008293004b00a406a808b01ea01e4042842f2aa2009c07d826d0526) (q (ReplayFast.packedGroup 4 0x2e1918004800306cc0004007a6a60012000c00500fa4d4c002807d000e00c459e874106d60004597800f02b205bc446882f003a13bc191835f217d00060018005000e00c459e807d0002003421394091669001e00280070016004c081801a8017001400a80070096213c40c8845001601f406c80311666005c575817100220cec19c8026802f00140038015001601f406c8031166600940ae4015800a001cb33807c80230014005815b064e0cd2003c0050006012c4219195001601f406c80310022040426e8b391236060c0a0836b25560614aa8816d02d62cb433380010026001c2fe80ed02ee01045724011802a000c002804b109e2064005807d01b200440189409001a0c8c1af88cf02e240841958aea802b00140258843232a002c03e80d900622ce41b5874109da0c8c43a40058396000c0d98005039e29d4005803114f2005c5388001001a50245399341108e209442191950a2e004446f8357003229a403e836b27564aac2778667003e04040c185550122061407680350082005407c8a64803f006c0094019800606cc00281cf14ea002c0188a79002e29c4000800d281229cc9a08843232a486401b40178006004400581b3039e001400b803b02b2018c9ff80b9025229a2009c121000100160e78003000a002606180090496) (ReplayFast.packedGroup 1 0x72c0d98009000600140008007170e2c12002c005000600240d9803126a62cf2004c0030096213c40c800b000200c4067835f0739000e0e780030011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32530 : (runProg 6 (evenMask 217) (s32530,get4 s32530 0) p32530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h32 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,Z7695,(R u1 Z3 1)⟩,⟨Z1000,(R Z4792 u8 8),Z1000,Z1000⟩,⟨Z1864,Z5795,Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z178,Z3868,(R Z7811 u64 64),Z178⟩,⟨(R u87 Z1185 87),Z4945,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2054,Z6332,Z2054,Z2054⟩,⟨Z2819,(R Z7239 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,⟨Z1391,Z5249,Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z6739 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),Z7405,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4536,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1612 87),Z5411,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2481,(R (R Z6889 u70 70) u88 88),Z2481,Z2481⟩,⟨Z3263,(R (R Z7569 u88 88) u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7735 u94 94),(R u65 Z30 65)⟩,⟨Z1031,(R Z4841 u8 8),Z1031,Z1031⟩,⟨Z1889,Z5827,Z1889,Z1889⟩,⟨(R u49 Z2682 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3975 u8 8),Z7843,(R u1 Z200 1)⟩,⟨(R u32 Z1216 32),Z4997,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2085,(R Z6446 u64 64),Z2085,Z2085⟩,⟨Z2844,(R Z7293 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z547 107),Z4236,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u32 (R u26 Z1424 26) 32),Z5281,(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u43 Z2251 43),Z6790,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3090 124),Z7434,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z805 78),Z4630,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),Z5487,(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6934 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,(R Z7601 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7764,(R u65 Z65 65)⟩,⟨Z1077,(R Z4871 u8 8),Z1077,Z1077⟩,⟨Z1964,Z6006,Z1964,Z1964⟩,⟨(R Z2756 u62 62),(R Z7141 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4015 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1310 26),Z5029,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6560,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,(R (R (R Z7334 u16 16) u88 88) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z593,Z4326,Z593,Z593⟩,⟨Z1480,Z5315,Z1480,Z1480⟩,⟨(R u45 Z2310 45),(R Z6822 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3121 45),(R Z7459 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z894 26),Z4696,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1756,Z5675,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6963 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3388,(R (R Z7651 u64 64) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7787 u94 94),(R u65 Z128 65)⟩,⟨Z1107,(R Z4897 u8 8),Z1107,Z1107⟩,⟨Z2020,(R Z6256 u16 16),Z2020,Z2020⟩,⟨Z2779,(R Z7190 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z345 87),Z4056,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1326 26),Z5197,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2206 u110 110),Z6668,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2937 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5364,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6855 u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7505 u88 88),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4768 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),Z5724,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),(R Z6982 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R Z7670 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7703 u94 94),(R u1 Z18 1)⟩,⟨Z1004,(R Z4798 u8 8),Z1004,Z1004⟩,⟨Z1873,Z5801,Z1873,Z1873⟩,⟨Z2661,(R Z7014 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z184,Z3882,Z7820,Z184⟩,⟨(R u87 Z1189 87),Z4954,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2061,Z6364,Z2061,Z2061⟩,⟨(R u87 Z2823 87),(R Z7248 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4196,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1397,Z5257,Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R Z6747 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7414 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4590,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1616 87),Z5453,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2485 u110 110),(R (R Z6905 u70 70) u88 88),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u124 Z3295 124),(R Z7573 u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7742,Z35⟩,⟨(R Z1038 u88 88),(R Z4845 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1924 109),Z5839,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2700 49),Z7076,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3984 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1255 26),Z5004,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2090,(R Z6456 u88 88),Z2090,Z2090⟩,⟨Z2852,(R (R Z7298 u16 16) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),Z4254,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R Z6797 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3094 124),Z7442,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z816 78),Z4648,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5495,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6940 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7633 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3761,(R Z7774 u94 94),(R Z87 u70 70)⟩,⟨Z1095,(R Z4877 u8 8),Z1095,Z1095⟩,⟨Z1981,(R Z6042 u70 70),Z1981,Z1981⟩,⟨(R u126 Z2762 126),Z7155,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4023 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u26 Z1314 26),Z5035,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6585 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R (R Z7339 u16 16) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z602,Z4337,Z602,Z602⟩,⟨Z1490,Z5320,Z1490,Z1490⟩,⟨(R u109 Z2320 109),(R Z6826 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7466,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4734 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1771,Z5686,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z6969 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3436,(R (R Z7655 u88 88) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z156,Z3816,(R Z7792 u94 94),Z156⟩,⟨Z1111,Z4925,Z1111,Z1111⟩,⟨Z2025,(R Z6270 u16 16),Z2025,Z2025⟩,⟨Z2789,Z7200,Z2789,Z2789⟩⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,⟨Z1365,Z5204,Z1365,Z1365⟩,⟨(R u43 Z2217 43),(R Z6716 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2966 26),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4498,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u32 Z1575 32),Z5369,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6862 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3229,(R (R Z7511 u64 64) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u87 Z979 87),(R Z4775 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1833,Z5731,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6995 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,(R Z7674 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7710,(R u65 Z22 65)⟩,⟨Z1008,(R Z4805 u8 8),Z1008,Z1008⟩,⟨Z1877,Z5807,Z1877,Z1877⟩,⟨Z2666,(R Z7023 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z188,Z3886,(R Z7829 u64 64),Z188⟩,⟨(R u87 Z1193 87),Z4959,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R Z6404 u88 88),Z2077,Z2077⟩,⟨Z2830,(R Z7257 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z512,Z4218,Z512,Z512⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R u107 Z2240 107),Z6779,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R (R Z7425 u88 88) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z755,Z4600,Z755,Z755⟩,⟨(R u32 Z1626 32),Z5463,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u49 Z2497 49),(R Z6915 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u126 Z3304 126),Z7578,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7750,(R u1 Z39 1)⟩,⟨(R Z1063 u23 23),(R Z4852 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1936 109),Z5859,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z7108 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z3990 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1299,Z5008,Z1299,Z1299⟩,⟨Z2094,(R Z6476 u88 88),Z2094,Z2094⟩,⟨(R Z2861 u64 64),(R Z7304 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z565,Z4272,Z565,Z565⟩,⟨(R (R Z1460 u90 90) u96 96),Z5294,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6805 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3099 124),Z7448,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4672,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5505,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6944 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R (R Z7642 u64 64) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7778 u94 94),(R u1 Z100 1)⟩,⟨Z1099,(R Z4883 u8 8),Z1099,Z1099⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6054 u70 70) u88 88),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2770,Z7164,Z2770,Z2770⟩⟩,⟨⟨Z333,(R Z4031 u8 8),Z333,Z333⟩,⟨(R u26 Z1318 26),Z5042,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2176,(R Z6596 u94 94),Z2176,Z2176⟩,⟨(R Z2890 u88 88),(R Z7345 u16 16),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z608,Z4350,Z608,Z608⟩,⟨Z1509,Z5326,Z1509,Z1509⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3147 109),Z7474,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4740 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1778,Z5698,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R (R Z6974 u70 70) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R (R Z7659 u64 64) u88 88) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3826,Z7797,(R Z166 u8 8)⟩,⟨Z1115,Z4930,Z1115,Z1115⟩,⟨Z2044,(R Z6302 u88 88),Z2044,Z2044⟩,⟨Z2804,Z7217,Z2804,Z2804⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4080,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨(R u43 Z2223 43),(R (R Z6722 u70 70) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2978 126),(R (R Z7376 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4518,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u32 Z1582 32),Z5390,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2435,Z6870,Z2435,Z2435⟩,⟨(R Z3236 u64 64),Z7540,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,(R Z4779 u8 8),Z990,Z990⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3519,(R Z7678 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7728,(R u65 Z26 65)⟩,⟨Z1019,(R Z4809 u8 8),Z1019,Z1019⟩,⟨Z1885,Z5818,Z1885,Z1885⟩,⟨(R u124 Z2672 124),(R (R Z7030 u64 64) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z192,Z3910,Z7835,Z192⟩,⟨(R (R u87 Z1197 87) u88 88),Z4965,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2081,(R Z6416 u94 94),Z2081,Z2081⟩,⟨Z2834,(R Z7271 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z530 43),Z4228,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z5277,(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨(R u43 Z2244 43),Z6785,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3082 124),(R Z7430 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z773,Z4618,Z773,Z773⟩,⟨(R u32 (R Z1646 u16 16) 32),Z5481,(R u32 (R Z1646 u16 16) 32),(R u32 (R Z1646 u16 16) 32)⟩,⟨(R u113 Z2507 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R Z7597 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7755,(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),(R Z4858 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1955,Z5978,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R Z7112 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4006 u8 8),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1305 u90 90),Z5023,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2098,Z6528,Z2098,Z2098⟩,⟨Z2868,(R Z7310 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z588 u16 16),Z4300,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1469,Z5302,Z1469,Z1469⟩,⟨(R u45 Z2300 45),(R Z6818 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3103 124),(R Z7454 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1744,Z5659,Z1744,Z1744⟩,⟨(R u49 Z2527 49),(R (R Z6958 u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3380,(R Z7647 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7783 u94 94),(R u65 Z118 65)⟩,⟨Z1103,(R Z4889 u8 8),Z1103,Z1103⟩,⟨Z2012,(R Z6070 u70 70),Z2012,Z2012⟩,⟨(R u126 Z2775 126),(R Z7177 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z341,(R Z4046 u8 8),Z341,Z341⟩,⟨(R u26 Z1322 26),Z5050,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2202 u110 110),(R (R Z6600 u64 64) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2921 113),(R Z7354 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z614,Z4368,Z614,Z614⟩,⟨(R Z1516 u94 94),Z5356,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6850 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3189 126),(R Z7478 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4745 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨Z2575,(R (R Z6978 u70 70) u88 88),Z2575,Z2575⟩,⟨Z3467,(R (R Z7666 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z174,Z3843,Z7805,Z174⟩,⟨(R (R Z1144 u70 70) u88 88),Z4936,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2049,(R Z6314 u94 94),Z2049,Z2049⟩,⟨(R Z2812 u23 23),(R Z7228 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5217,Z1387,Z1387⟩,⟨(R u107 Z2227 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2989 126),(R (R Z7391 u16 16) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4528,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,Z5398,Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3258,(R Z7556 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z994,(R Z4787 u8 8),Z994,Z994⟩,⟨Z1858,Z5789,Z1858,Z1858⟩,⟨Z2647,(R (R Z7004 u70 70) u94 94),Z2647,Z2647⟩,⟨Z3545,(R (R Z7684 u64 64) u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7696 u64 64),(R u1 Z4 1)⟩,⟨Z1001,(R Z4793 u8 8),Z1001,Z1001⟩,⟨Z1866,Z5796,Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R Z7010 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z179,Z3875,(R Z7814 u64 64),Z179⟩,⟨(R u87 Z1186 87),Z4947,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2055,Z6344,Z2055,Z2055⟩,⟨(R u87 Z2820 87),Z7244,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4120,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1392,Z5250,Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z6742,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7406,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4538,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1613 87),Z5443,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2482 u110 110),(R (R Z6892 u70 70) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7570 u88 88),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R Z7737 u94 94),(R u65 Z31 65)⟩,⟨Z1035,(R Z4842 u8 8),Z1035,Z1035⟩,⟨Z1890,Z5828,Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z7068,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3976 u8 8),(R Z7845 u64 64),(R u1 Z206 1)⟩,⟨(R u32 Z1219 32),Z4998,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2087,(R Z6450 u88 88),Z2087,Z2087⟩,⟨Z2846,(R (R Z7295 u16 16) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),Z4238,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 (R u26 Z1425 26) 32),Z5284,(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨(R u107 Z2269 107),(R Z6792 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3091 124),(R Z7435 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z807 78),Z4632,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R u32 (R Z1651 u16 16) 32) u64 64),Z5489,(R (R u32 (R Z1651 u16 16) 32) u64 64),(R (R u32 (R Z1651 u16 16) 32) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6936 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7603 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7765 u64 64),(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),(R Z4872 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨Z2757,(R (R Z7144 u64 64) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4016 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1311 26),Z5030,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6568 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2877,(R (R Z7335 u16 16) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z594,Z4327,Z594,Z594⟩,⟨Z1487,Z5316,Z1487,Z1487⟩,⟨(R u45 Z2311 45),(R Z6823 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3125 45),(R (R Z7460 u64 64) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z906,Z4708,Z906,Z906⟩,⟨Z1768,Z5679,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z6964 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3432,(R (R Z7652 u88 88) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R Z7788 u94 94),(R u65 Z130 65)⟩,⟨Z1108,(R Z4900 u8 8),Z1108,Z1108⟩,⟨Z2021,(R Z6262 u16 16),Z2021,Z2021⟩,⟨(R u126 Z2780 126),Z7191,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4060,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1327 26),Z5201,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2212 43),(R Z6670 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R Z7364 u16 16) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z631 45),Z4492,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5366,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6857,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7506 u88 88),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z970,(R Z4769 u8 8),Z970,Z970⟩,⟨(R u107 Z1827 107),Z5726,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6990 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,(R Z7671 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7704 u64 64) u94 94),(R u65 Z19 65)⟩,⟨Z1005,(R Z4801 u8 8),Z1005,Z1005⟩,⟨Z1874,Z5802,Z1874,Z1874⟩,⟨(R u124 Z2662 124),(R (R Z7015 u64 64) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z185,Z3883,(R Z7822 u64 64),Z185⟩,⟨(R u87 Z1190 87),Z4955,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z6372,Z2063,Z2063⟩,⟨Z2827,Z7253,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z498 78),Z4206,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1398,Z5259,Z1398,Z1398⟩,⟨(R u107 Z2237 107),(R Z6752 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),Z7419,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1617,Z5458,Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R Z6906 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3298,(R Z7574 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z7746,(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),(R Z4848 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1925 109),Z5843,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z7079,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3986 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1258 26),Z5005,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2091,(R (R Z6458 u88 88) u94 94),Z2091,Z2091⟩,⟨Z2853,(R Z7299 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z557 107),Z4256,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1448 124),Z5291,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2273 107),Z6798,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3095 124),(R Z7443 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z818 78),Z4652,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5498,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6941 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3353,(R (R Z7634 u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7775 u64 64) u94 94),Z88⟩,⟨Z1096,(R Z4878 u8 8),Z1096,Z1096⟩,⟨(R Z1990 u110 110),(R Z6044 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2764,(R Z7157 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z330,(R Z4024 u8 8),Z330,Z330⟩,⟨(R u26 Z1315 26),Z5037,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z603,Z4338,Z603,Z603⟩,⟨Z1503,Z5321,Z1503,Z1503⟩,⟨(R u109 Z2321 109),(R Z6827 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7467 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4735 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1772,Z5693,Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,(R (R Z7656 u88 88) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3817,(R (R Z7793 u64 64) u94 94),Z161⟩,⟨Z1112,Z4926,Z1112,Z1112⟩,⟨Z2028,(R Z6272 u16 16),Z2028,Z2028⟩,⟨Z2792,(R Z7201 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z388,Z4064,Z388,Z388⟩,⟨Z1366,Z5207,Z1366,Z1366⟩,⟨(R u43 Z2218 43),(R Z6718 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7371 u16 16),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4500,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u32 Z1576 32),Z5372,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6863,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7534 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4776 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6997 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3505,(R Z7675 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7711 u64 64),(R u65 Z23 65)⟩,⟨Z1009,(R Z4806 u8 8),Z1009,Z1009⟩,⟨Z1879,Z5810,Z1879,Z1879⟩,⟨(R u124 Z2668 124),(R Z7024 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z189,(R Z3895 u8 8),(R Z7831 u64 64),Z189⟩,⟨(R u87 Z1194 87),Z4960,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2078,Z6406,Z2078,Z2078⟩,⟨(R u87 Z2831 87),(R Z7261 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4220,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨(R u107 Z2241 107),(R Z6781 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),(R Z7427 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z756,Z4602,Z756,Z756⟩,⟨(R u32 Z1627 32),Z5473,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2499 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3307 124),Z7584,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7751,(R u1 Z40 1)⟩,⟨(R Z1064 u23 23),(R Z4853 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1939,Z5865,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3992 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1301 u90 90),Z5011,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2095,(R Z6478 u88 88),Z2095,Z2095⟩,⟨(R Z2864 u64 64),(R Z7305 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z579,Z4280,Z579,Z579⟩,⟨Z1466,Z5297,Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R Z6806 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3100 124),Z7451,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5654,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z7643 u88 88) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7779 u94 94),(R u65 Z115 65)⟩,⟨Z1100,(R Z4884 u8 8),Z1100,Z1100⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6056 u70 70) u88 88),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2771 126),(R Z7166 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4032 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1319 26),Z5043,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2177,(R (R Z6597 u64 64) u94 94),Z2177,Z2177⟩,⟨(R Z2891 u88 88),(R Z7351 u16 16),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z610,Z4352,Z610,Z610⟩,⟨(R Z1513 u94 94),Z5352,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3150 109),Z7475,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z936,(R Z4742 u8 8),Z936,Z936⟩,⟨Z1779,Z5701,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7661 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3829,(R Z7802 u64 64),(R Z167 u8 8)⟩,⟨Z1128,Z4931,Z1128,Z1128⟩,⟨Z2046,(R Z6304 u88 88),Z2046,Z2046⟩,⟨(R Z2809 u23 23),(R Z7218 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4088,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1382,Z5214,Z1382,Z1382⟩,⟨(R u43 Z2224 43),(R Z6724 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7382 u16 16) u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4519,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,Z5391,Z1584,Z1584⟩,⟨(R Z2456 u64 64),Z6871,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3238,Z7541,Z3238,Z3238⟩⟩,⟨⟨Z991,(R Z4780 u8 8),Z991,Z991⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨Z2626,(R (R Z7001 u70 70) u94 94),Z2626,Z2626⟩,⟨Z3521,(R Z7679 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7732 u64 64),(R u65 Z27 65)⟩,⟨Z1025,(R Z4812 u8 8),Z1025,Z1025⟩,⟨Z1886,Z5819,Z1886,Z1886⟩,⟨Z2673,(R (R Z7033 u64 64) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z193,Z3926,(R Z7836 u64 64),Z193⟩,⟨(R (R u87 Z1198 87) u88 88),Z4991,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2082,Z6422,Z2082,Z2082⟩,⟨Z2840,Z7280,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z531 43),Z4230,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1416 26),Z5278,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2246 43),Z6786,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3085 124),(R Z7431 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z774,Z4620,Z774,Z774⟩,⟨(R (R u32 Z1647 32) u64 64),Z5482,(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,(R Z7598 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7756,(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R Z4868 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1956,(R Z5984 u88 88),Z1956,Z1956⟩,⟨Z2734,(R Z7113 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4007 u8 8),Z300,Z300⟩,⟨Z1306,Z5024,Z1306,Z1306⟩,⟨Z2099,(R Z6536 u94 94),Z2099,Z2099⟩,⟨Z2869,(R (R Z7320 u16 16) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z590 u16 16),Z4312,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1470,Z5303,Z1470,Z1470⟩,⟨(R u45 Z2301 45),(R Z6819 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3104 124),(R Z7455 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4693,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1745,Z5662,Z1745,Z1745⟩,⟨(R u49 Z2528 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,(R Z7648 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R Z7784 u94 94),(R u65 Z125 65)⟩,⟨Z1104,(R Z4890 u8 8),Z1104,Z1104⟩,⟨Z2015,(R Z6072 u70 70),Z2015,Z2015⟩,⟨Z2776,(R Z7178 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z342 87),(R Z4047 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1323 26),Z5053,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2203 u110 110),Z6608,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2924 113),(R Z7356 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z615,Z4472,Z615,Z615⟩,⟨(R Z1517 u94 94),Z5357,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6851 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3195 126),(R Z7488 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z960,(R Z4746 u8 8),Z960,Z960⟩,⟨(R u43 Z1789 43),Z5719,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z6979 u70 70) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z7667 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z7806,Z175⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4937,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2050,(R Z6316 u94 94),Z2050,Z2050⟩,⟨Z2815,(R (R Z7229 u88 88) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z7399 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),Z4530,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1609 87),Z5399,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3260,(R Z7560 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z995,(R Z4788 u8 8),Z995,Z995⟩,⟨Z1859,Z5790,Z1859,Z1859⟩,⟨(R Z2649 u60 60),(R (R Z7005 u70 70) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3546,(R (R Z7686 u64 64) u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7697 u94 94),(R u1 Z8 1)⟩,⟨Z1002,(R Z4794 u8 8),Z1002,Z1002⟩,⟨Z1867,Z5797,Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R Z7011 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z180,Z3880,(R Z7816 u64 64),Z180⟩,⟨(R u87 Z1187 87),Z4948,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2057,Z6350,Z2057,Z2057⟩,⟨Z2821,Z7246,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z486 78),Z4192,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z6745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7410 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4540,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨(R Z2483 u110 110),(R Z6898 u70 70),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 Z3292 126),(R Z7571 u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R Z7739 u94 94),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R Z4843 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1892 45),Z5831,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R Z7070 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u8 8),(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5001,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2088,(R Z6452 u88 88),Z2088,Z2088⟩,⟨Z2847,(R Z7296 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4240,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1427 26),Z5286,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2270 107),(R Z6794 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3092 124),Z7436,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z810,Z4636,Z810,Z810⟩,⟨Z1678,Z5493,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R (R Z7604 u64 64) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7770 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),(R Z4875 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R Z2758 u62 62),Z7148,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4019 u8 8),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u26 Z1312 26),Z5031,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6572 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,(R (R Z7336 u16 16) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z597,Z4328,Z597,Z597⟩,⟨Z1488,Z5318,Z1488,Z1488⟩,⟨(R u45 Z2312 45),(R Z6824 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7462,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z921,Z4718,Z921,Z921⟩,⟨Z1769,Z5681,Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R Z6966 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3433,(R (R Z7653 u88 88) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R (R Z7790 u64 64) u94 94),Z139⟩,⟨Z1109,Z4921,Z1109,Z1109⟩,⟨Z2022,(R Z6264 u16 16),Z2022,Z2022⟩,⟨Z2783,Z7192,Z2783,Z2783⟩⟩,⟨⟨Z348,Z4061,Z348,Z348⟩,⟨Z1360,Z5202,Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6672 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R (R Z7366 u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z633 45),Z4494,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,Z5367,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6858,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7507 u88 88),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z971,(R Z4772 u8 8),Z971,Z971⟩,⟨(R u107 Z1828 107),Z5727,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R (R Z7672 u64 64) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7706,(R u65 Z20 65)⟩,⟨Z1006,(R Z4802 u8 8),Z1006,Z1006⟩,⟨Z1875,Z5803,Z1875,Z1875⟩,⟨(R u124 Z2663 124),(R Z7018 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z186,Z3884,Z7824,Z186⟩,⟨(R u87 Z1191 87),Z4957,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2066,Z6384,Z2066,Z2066⟩,⟨(R u87 Z2828 87),Z7255,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4208,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,Z5260,Z1407,Z1407⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7422 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4594,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1618 87),Z5459,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2491 49),(R Z6907 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u126 (R u124 Z3301 124) 126),(R Z7576 u88 88),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R Z7747 u64 64),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),(R Z4850 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1930 109),Z5853,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z7087,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3987 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1293,Z5006,Z1293,Z1293⟩,⟨Z2092,(R (R Z6460 u88 88) u94 94),Z2092,Z2092⟩,⟨Z2856,(R Z7300 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z558 107),Z4266,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1449 124),Z5292,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6800,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3096 124),(R Z7444 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z828 u96 96),Z4656,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5499,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6942 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R Z7635 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7776 u94 94),(R u1 Z89 1)⟩,⟨Z1097,(R Z4879 u8 8),Z1097,Z1097⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6050 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2768 126),Z7161,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z331,(R Z4026 u8 8),Z331,Z331⟩,⟨(R u26 Z1316 26),Z5038,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2155,(R Z6587 u94 94),Z2155,Z2155⟩,⟨(R Z2888 u88 88),(R Z7343 u16 16),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z605,Z4340,Z605,Z605⟩,⟨Z1506,Z5322,Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),Z7468,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z932,(R Z4736 u8 8),Z932,Z932⟩,⟨Z1774,Z5694,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,(R (R Z7657 u88 88) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3818,(R (R Z7795 u64 64) u94 94),(R Z162 u8 8)⟩,⟨Z1113,Z4928,Z1113,Z1113⟩,⟨Z2032,Z6296,Z2032,Z2032⟩,⟨Z2795,(R Z7215 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z397,Z4076,Z397,Z397⟩,⟨Z1367,Z5210,Z1367,Z1367⟩,⟨(R u43 Z2221 43),(R (R Z6719 u70 70) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7374 u16 16),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4512,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u32 Z1578 32),Z5382,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7535 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,(R Z4777 u8 8),Z986,Z986⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z6998 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3506,(R Z7676 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7721,(R u65 Z24 65)⟩,⟨Z1017,(R Z4807 u8 8),Z1017,Z1017⟩,⟨Z1882,Z5813,Z1882,Z1882⟩,⟨(R u124 Z2669 124),(R (R Z7026 u64 64) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z190,Z3898,Z7833,Z190⟩,⟨(R (R u87 Z1195 87) u88 88),Z4961,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,Z6410,Z2079,Z2079⟩,⟨(R u87 Z2832 87),(R Z7263 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z521 43),Z4222,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨Z2242,Z6783,Z2242,Z2242⟩,⟨(R u124 Z3079 124),(R Z7428 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨(R u32 Z1630 32),Z5474,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2505 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z7586,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7753 u64 64),(R u1 Z41 1)⟩,⟨(R Z1065 u23 23),(R Z4854 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,Z5970,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7110 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4003 u8 8),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1302 u90 90),Z5021,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2096,(R (R Z6490 u64 64) u88 88),Z2096,Z2096⟩,⟨(R Z2866 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4284,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1467,Z5298,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6809 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3101 124),(R Z7452 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4678,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z5657,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z6950 u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z7645 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R (R Z7781 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1101,(R Z4885 u8 8),Z1101,Z1101⟩,⟨Z1996,(R (R Z6066 u70 70) u94 94),Z1996,Z1996⟩,⟨Z2773,(R Z7169 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z336 87),(R Z4035 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1320 26),Z5046,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2178,(R (R Z6598 u64 64) u94 94),Z2178,Z2178⟩,⟨(R Z2892 u88 88),(R (R Z7352 u16 16) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z612,Z4356,Z612,Z612⟩,⟨(R Z1514 u94 94),Z5354,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6847 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3151 109),Z7476,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4743 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1780,Z5704,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R Z6976 u70 70) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R Z7663 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,Z3830,Z7803,Z172⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4932,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2047,Z6308,Z2047,Z2047⟩,⟨(R Z2810 u23 23),Z7225,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4090,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z6725 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7386 u16 16),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4520,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,Z5392,Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z6872,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3239,Z7542,Z3239,Z3239⟩⟩,⟨⟨Z992,(R Z4783 u8 8),Z992,Z992⟩,⟨Z1856,Z5746,Z1856,Z1856⟩,⟨Z2628,(R (R Z7002 u70 70) u94 94),Z2628,Z2628⟩,⟨Z3524,(R (R Z7681 u64 64) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7733 u94 94),(R u65 Z28 65)⟩,⟨Z1029,(R Z4838 u8 8),Z1029,Z1029⟩,⟨Z1887,Z5823,Z1887,Z1887⟩,⟨(R u124 Z2674 124),(R (R Z7035 u64 64) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z194,Z3930,Z7837,Z194⟩,⟨(R (R u87 Z1199 87) u88 88),Z4993,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,⟨Z2841,(R Z7282 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),Z4232,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1418 32),Z5279,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2247 43),Z6787,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3087 124),(R Z7432 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z776,Z4624,Z776,Z776⟩,⟨(R (R u32 (R Z1648 u16 16) 32) u64 64),Z5483,(R (R u32 (R Z1648 u16 16) 32) u64 64),(R (R u32 (R Z1648 u16 16) 32) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6932 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z7599 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7758 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1072 87),(R Z4869 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1959,Z5992,Z1959,Z1959⟩,⟨Z2750,(R (R Z7117 u64 64) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z315,(R Z4008 u8 8),Z315,Z315⟩,⟨(R u26 Z1308 26),Z5025,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2100,Z6540,Z2100,Z2100⟩,⟨Z2871,(R (R Z7323 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z591 u16 16),Z4322,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1471,Z5306,Z1471,Z1471⟩,⟨(R u45 Z2308 45),(R (R Z6820 u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,(R Z7456 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4694,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5672,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6961 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3384,(R Z7649 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R Z7785 u94 94),(R u65 Z126 65)⟩,⟨Z1105,(R Z4893 u8 8),Z1105,Z1105⟩,⟨Z2017,(R Z6086 u70 70),Z2017,Z2017⟩,⟨(R u126 Z2777 126),(R (R Z7179 u16 16) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4048 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1324 26),Z5193,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2204 u110 110),Z6610,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2928 113),(R Z7360 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z616,Z4480,Z616,Z616⟩,⟨Z1518,Z5358,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z6852 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7503 u88 88) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4747 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1815 107),Z5720,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z6980 u70 70) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R Z7668 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z176,Z3861,(R Z7807 u64 64),Z176⟩,⟨(R (R Z1146 u70 70) u94 94),Z4941,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2051,Z6328,Z2051,Z2051⟩,⟨(R u87 Z2817 87),(R Z7236 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z6734,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R Z7402 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4532,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1610,Z5404,Z1610,Z1610⟩,⟨Z2479,(R Z6886 u70 70),Z2479,Z2479⟩,⟨Z3261,(R Z7563 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z996,(R Z4790 u8 8),Z996,Z996⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R Z2650 u60 60),(R (R Z7006 u70 70) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3547,(R Z7688 u94 94),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R Z7701 u94 94),(R u1 Z11 1)⟩,⟨Z1003,(R Z4795 u8 8),Z1003,Z1003⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨Z2660,(R Z7012 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z182,Z3881,Z7818,Z182⟩,⟨(R u87 Z1188 87),Z4951,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(R Z6356 u88 88),Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R Z7247 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4194,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨(R u107 Z2235 107),Z6746,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7411 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R u87 Z1615 87),Z5449,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2484 u110 110),(R Z6904 u70 70),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 Z3293 126),(R Z7572 u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7740 u64 64) u94 94),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),(R Z4844 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1918 109),Z5834,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2699 49),Z7075,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3983 u8 8),(R Z7850 u64 64),(R u65 Z233 65)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨Z2089,(R Z6454 u88 88),Z2089,Z2089⟩,⟨Z2850,(R Z7297 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 Z1430 32),Z5287,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6796,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3093 124),Z7438,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z814 78),Z4646,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5494,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6939 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R Z7772 u94 94),(R u65 Z71 65)⟩,⟨Z1093,(R Z4876 u8 8),Z1093,Z1093⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨(R Z2760 u62 62),(R Z7151 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z328,(R Z4020 u8 8),Z328,Z328⟩,⟨(R u26 Z1313 26),Z5032,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2880,(R (R Z7337 u16 16) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z599,Z4336,Z599,Z599⟩,⟨Z1489,Z5319,Z1489,Z1489⟩,⟨(R u109 Z2319 109),(R Z6825 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7463,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z1770,Z5682,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z6967 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3434,(R (R Z7654 u88 88) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R Z7791 u94 94),Z141⟩,⟨Z1110,Z4922,Z1110,Z1110⟩,⟨Z2023,(R Z6268 u16 16),Z2023,Z2023⟩,⟨Z2787,(R Z7193 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z384,Z4062,Z384,Z384⟩,⟨Z1362,Z5203,Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z6713 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2956 26),(R (R Z7368 u16 16) u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4496,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6859,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z7510 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z972,(R Z4773 u8 8),Z972,Z972⟩,⟨(R u107 Z1830 107),Z5728,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R Z6994 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R Z7673 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7708,(R u65 Z21 65)⟩,⟨Z1007,(R Z4804 u8 8),Z1007,Z1007⟩,⟨Z1876,Z5806,Z1876,Z1876⟩,⟨(R u124 Z2665 124),(R (R Z7021 u64 64) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z187,Z3885,(R Z7826 u64 64),Z187⟩,⟨(R u87 Z1192 87),Z4958,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,(R Z6402 u88 88),Z2076,Z2076⟩,⟨(R u87 Z2829 87),(R Z7256 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4212,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),(R Z7424 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4596,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1621 u96 96),Z5460,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2495 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z7577 u64 64) u88 88),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7748,(R u1 Z38 1)⟩,⟨Z1042,(R Z4851 u8 8),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z5856,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z3988 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1296,Z5007,Z1296,Z1296⟩,⟨Z2093,(R Z6464 u88 88),Z2093,Z2093⟩,⟨Z2859,(R Z7301 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z559,Z4268,Z559,Z559⟩,⟨(R u124 Z1459 124),Z5293,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3098 124),Z7445,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4660,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5502,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6943 u70 70),Z2522,Z2522⟩,⟨Z3359,(R Z7641 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7777 u94 94),(R u1 Z91 1)⟩,⟨Z1098,(R Z4882 u8 8),Z1098,Z1098⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6052 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u126 Z2769 126),(R Z7162 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4028 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1317 26),Z5041,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2175,(R Z6588 u94 94),Z2175,Z2175⟩,⟨(R Z2889 u88 88),(R (R Z7344 u16 16) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z606,Z4344,Z606,Z606⟩,⟨Z1507,Z5323,Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),Z7471,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4739 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1775,Z5697,Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R (R Z7658 u88 88) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3825,(R (R Z7796 u64 64) u94 94),(R Z164 u8 8)⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨Z2043,Z6298,Z2043,Z2043⟩,⟨Z2801,Z7216,Z2801,Z2801⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4078,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1371,Z5211,Z1371,Z1371⟩,⟨(R u43 Z2222 43),(R Z6721 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),(R Z7375 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4517,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u32 Z1579 32),Z5386,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6869,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7538 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z989,(R Z4778 u8 8),Z989,Z989⟩,⟨Z1849,Z5739,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z6999 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3517,(R (R Z7677 u64 64) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7722 u64 64),(R u65 Z25 65)⟩,⟨Z1018,(R Z4808 u8 8),Z1018,Z1018⟩,⟨Z1884,Z5817,Z1884,Z1884⟩,⟨(R u124 Z2671 124),(R Z7027 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z191,Z3906,Z7834,Z191⟩,⟨(R (R u87 Z1196 87) u88 88),Z4962,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2080,(R Z6414 u94 94),Z2080,Z2080⟩,⟨(R u87 Z2833 87),(R (R Z7264 u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4224,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z6784 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3080 124),(R Z7429 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z772,Z4608,Z772,Z772⟩,⟨(R u32 Z1636 32),Z5476,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2506 113),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z7595,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7754,(R u1 Z42 1)⟩,⟨Z1067,(R Z4855 u8 8),Z1067,Z1067⟩,⟨Z1950,Z5972,Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z7111 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4004 u8 8),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1304 u90 90),Z5022,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2097,(R Z6500 u94 94),Z2097,Z2097⟩,⟨Z2867,(R (R Z7308 u16 16) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z587 u16 16),Z4296,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,Z5299,Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z6812,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3102 124),(R Z7453 u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4680,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1743,Z5658,Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R Z6951 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3378,(R Z7646 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R Z7782 u94 94),(R u65 Z117 65)⟩,⟨Z1102,(R Z4888 u8 8),Z1102,Z1102⟩,⟨Z2006,(R (R Z6068 u70 70) u94 94),Z2006,Z2006⟩,⟨(R u126 Z2774 126),(R Z7173 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4036 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1321 26),Z5047,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2201,(R (R Z6599 u64 64) u94 94),Z2201,Z2201⟩,⟨Z2893,(R (R Z7353 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z613,Z4366,Z613,Z613⟩,⟨(R Z1515 u94 94),Z5355,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6849 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 Z3186 126),Z7477,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4744 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1781,Z5717,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7665 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3831,Z7804,Z173⟩,⟨(R (R Z1143 u88 88) u94 94),Z4933,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2048,Z6312,Z2048,Z2048⟩,⟨(R Z2811 u23 23),(R Z7227 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z6727 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),(R (R Z7387 u16 16) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4524,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,Z5393,Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3246,(R Z7545 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z993,(R Z4784 u8 8),Z993,Z993⟩,⟨Z1857,Z5749,Z1857,Z1857⟩,⟨Z2634,(R (R Z7003 u70 70) u94 94),Z2634,Z2634⟩,⟨Z3525,(R Z7682 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7734 u94 94),(R u65 Z29 65)⟩,⟨Z1030,(R Z4840 u8 8),Z1030,Z1030⟩,⟨Z1888,Z5824,Z1888,Z1888⟩,⟨Z2677,(R Z7053 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),(R Z3974 u8 8),(R Z7839 u64 64),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z4994,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z6442,Z2084,Z2084⟩,⟨Z2843,Z7288,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z545 107),Z4234,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1419 32),Z5280,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2249 43),Z6788,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3089 124),(R (R Z7433 u64 64) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4628,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R u32 (R Z1649 u16 16) 32) u64 64),Z5484,(R (R u32 (R Z1649 u16 16) 32) u64 64),(R (R u32 (R Z1649 u16 16) 32) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6933 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,(R Z7600 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7760,(R u65 Z64 65)⟩,⟨Z1076,(R Z4870 u8 8),Z1076,Z1076⟩,⟨Z1962,Z6000,Z1962,Z1962⟩,⟨(R Z2755 u62 62),(R Z7139 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z318,(R Z4014 u8 8),Z318,Z318⟩,⟨(R u26 Z1309 26),Z5028,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2101,Z6548,Z2101,Z2101⟩,⟨Z2872,(R (R Z7333 u16 16) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z592,Z4325,Z592,Z592⟩,⟨Z1477,Z5309,Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R Z6821 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),(R Z7457 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z883,Z4695,Z883,Z883⟩,⟨Z1755,Z5674,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z6962 u70 70) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R Z7650 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R (R Z7786 u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1106,(R Z4894 u8 8),Z1106,Z1106⟩,⟨Z2018,Z6182,Z2018,Z2018⟩,⟨(R u126 Z2778 126),(R Z7186 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z344,Z4054,Z344,Z344⟩,⟨(R u26 Z1325 26),Z5196,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2205,Z6612,Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z617,Z4484,Z617,Z617⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5362,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u45 Z2334 45),(R Z6853 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7504 u88 88),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4750 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),Z5721,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,(R Z7669 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3866,Z7810,Z177⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z4944,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2052,Z6330,Z2052,Z2052⟩,⟨Z2818,Z7238,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5247,Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z6736 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3016 43),Z7404,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4534,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1611,Z5408,Z1611,Z1611⟩,⟨Z2480,(R Z6887 u70 70),Z2480,Z2480⟩,⟨Z3262,(R Z7568 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z999,(R Z4791 u8 8),Z999,Z999⟩,⟨Z1863,Z5792,Z1863,Z1863⟩,⟨Z2651,(R (R Z7007 u70 70) u94 94),Z2651,Z2651⟩,⟨Z3550,Z7693,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32530 ok32530)
