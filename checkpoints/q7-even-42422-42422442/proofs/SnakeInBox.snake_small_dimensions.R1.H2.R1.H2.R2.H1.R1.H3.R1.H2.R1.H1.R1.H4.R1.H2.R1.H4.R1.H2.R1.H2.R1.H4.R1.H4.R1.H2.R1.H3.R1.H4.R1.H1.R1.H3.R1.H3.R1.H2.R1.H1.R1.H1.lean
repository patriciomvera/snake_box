import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s27937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1071971067906097212) (lf 57349)) (node (lf 8560118005452542083208) (lf 864777994168942616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668971721) (lf 1080980466318344238) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 936842186350477324) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499207) (lf 107212987154456) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031319406406334308386) (lf 900825483422728216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843434513) (lf 7527172407557188288576) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014928) (lf 8560226076996030562318) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 105564055535674) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 140751649931332) (lf 1630359) (lf 1630359)) (node (lf 114852565098911132447113276) (lf 936838887815741476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 7600815242275805528080) (lf 303139) (lf 303139)) (node (lf 1144019871287656606) (lf 94561892679724) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1044928579018129450) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3309929) (lf 8707908142365311565886) (lf 1597579)) (node (lf 24741897609229) (lf 92367298560024) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 900825483422728244) (lf 13893197963) (lf 13893197963)) (node (lf 132507057627309) (lf 936853181466918924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 131954482479128) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 112158508154904) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 8855392031758801862734) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724936101521842143284) (lf 6789167512429386874900) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 1080950780309930014) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 1098953083653816328) (lf 614427) (lf 614427)) (node (lf 9445881521099733975230) (lf 9003074047650059616292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 774711505958748292) (lf 79173159075856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1153025967338799112) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 1153051258388316202) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 1153055660864077932) (lf 11074084997)) (node (lf 25841409253391) (lf 3892690968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 1144046255204073524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203907735783) (lf 140753461166092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 87420906365067) (lf 92369915904040) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930791) (lf 8855193846986918133790) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 116009482878988) (lf 1728707) (lf 1728707)) (node (lf 17249001717) (lf 1153055654958497812) (lf 17249001717) (lf 17249001717))) (node (node (lf 3959644179) (lf 79168327057424) (lf 3959644179) (lf 3959644179)) (node (lf 11658630518499585720364) (lf 927833887449923624) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9224371956932425629850) (lf 6125057697579801018376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1153022670817132582) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981128999074) (lf 9371765723749927010320) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412634141899923931268) (lf 864785694777147436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 747675606019325964) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1153055656971763762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 12953428113) (lf 139646432870424) (lf 12953428113) (lf 12953428113)) (node (lf 131405532717199) (lf 8855392018564662329398) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792527921232) (lf 8781415869095107444750) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1140973577) (lf 4496769070) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841239) (lf 86865311285278) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 1044957720103157796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913527000) (lf 1153014974101405732) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 105014032031887) (lf 711647909854298128) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 92367298707496) (lf 34638576082975) (lf 34638576082975)) (node (lf 876645) (lf 7674593206973476683784) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 1153052357631524902) (lf 3244303) (lf 3244303))) (node (node (lf 101716168335525) (lf 8855337954478412857360) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 954863182198259758) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 882795691481792524) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 1153049060304551992) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 1071984262045827132) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1080950779503951896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 1144046255204073518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930667) (lf 140748897206284) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900799099506311300) (lf 13086605336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089971177395601554) (lf 1080969471201902616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965261) (lf 900825486912454720) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 8707908115977032499214) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 131954482479162) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 1144001175226892318) (lf 31339638497305) (lf 31339638497305)) (node (lf 729173) (lf 738665108095467528) (lf 729173) (lf 729173)) (node (lf 1720444884832141422) (lf 1098968476816998436) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351843) (lf 774698303832293392) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 94566321864748) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 882780298319200264) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 140748897353770) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1153055657777070142) (lf 1089541)) (node (lf 59926403964941) (lf 819749693805658136) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1080969471201902644) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 140750239547404) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797105876965343236) (lf 878296495940796446) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 1144030862041055256) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 9372026969911710318676) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 801722101559345172) (lf 2023543) (lf 2023543))) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 774711498777133096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 6272532570977943535624) (lf 1810643) (lf 1810643)) (node (lf 17249067249) (lf 7231889380094826070054) (lf 17249067249) (lf 17249067249))) (node (node (lf 1026915284114751620) (lf 864770297587728400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 900814488306401324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1153022671622438962) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 116553870065688) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 100063880101942) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 7010501416418004992014) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124972175) (lf 819749701120606252) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 774706000816341022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 14965768204) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 7010510435711887654948) (lf 17249001657) (lf 17249001657))) (node (node (lf 10671579283) (lf 900799095143333904) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244527) (lf 819747494782468136) (lf 35738356244527) (lf 35738356244527)) (node (lf 1024093) (lf 738665109706276872) (lf 1024093) (lf 1024093)) (node (lf 3211529) (lf 1044926379994873894) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 1080943082922786832) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 8855364991469339918380) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 855761998686830604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244349) (lf 1044936275599523896) (lf 3244349) (lf 3244349)))) (node (node (node (lf 22541129293831) (lf 89619861536784) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174817449) (lf 927841584031383576) (lf 16174817449) (lf 16174817449)) (node (lf 8781650092566125265038) (lf 900825483422728250) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363561) (lf 936826793187835918) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361882121) (lf 131954482479150) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 819741997224329246) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 140752454975524) (lf 974919) (lf 974919)) (node (lf 1153056760108089528) (lf 9002812838871671652388) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 999903581552459918) (lf 7822131135164449013776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 7822284270745919422504) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 6789167505832317108232) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 8560090984400371990570) (lf 3178773) (lf 3178773))) (node (node (lf 11342766217) (lf 9371864802941729341456) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485861384) (lf 105557411708974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 1071946878649925644) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359055) (lf 936853181466918972) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 140753326932028) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 92362064068632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769480) (lf 918834384642424884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 104457765879820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900812294115631236) (lf 13086703640) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339638579237) (lf 927851479636181016) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 918839885421969472) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1153051256509267982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 900825489529700416) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511025036863824265240) (lf 7822284265248361283614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 729113) (lf 828737101985054728) (lf 729113) (lf 729113)) (node (lf 14093884496544902529086) (lf 8781505953182282924068) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 900814488306352172) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 1071931485487333384) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 8781505956480817807402) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 9003074071839315427408) (lf 4630585349)) (node (lf 59927477723149) (lf 918828887084204056) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 927853678659469364) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1044949469739221004) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 864780749256523806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64325524299813) (lf 6346436652957855711262) (lf 64325524299813) (lf 64325524299813)) (node (lf 8855378520966094717072) (lf 116007604027400) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 8707691946493453205524) (lf 2089207) (lf 2089207))) (node (node (lf 1677893641) (lf 927853686511222860) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311931) (lf 7600833269868454576168) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056415) (lf 8559928836122088685576) (lf 2056415) (lf 2056415)) (node (lf 141304291786944) (lf 7010564480006927826982) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 88859811120685952419553314) (lf 79173159125008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 112713432342661) (lf 1080958476085575724) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1153035862943596552) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1071954575231516722) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585039) (lf 100059182432280) (lf 61027123585039) (lf 61027123585039)) (node (lf 12322785372643846045710) (lf 7600923349557583544374) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 1153011674090078222) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 918841537910636588) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957911) (lf 7379472335485979164702) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 140751649488910) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985273) (lf 6567806592340562624548) (lf 17248985273) (lf 17248985273))) (node (node (lf 14765211796) (lf 1080943082922508304) (lf 14765211796) (lf 14765211796)) (node (lf 35738356211743) (lf 927833887449972776) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 8560027915313891016712) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 140748628918310) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174537) (lf 7527136352371890192400) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 3892740142) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040712) (lf 140747017928716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408193) (lf 140749836877880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 107212047761424) (lf 40134926082057) (lf 40134926082057)) (node (lf 131954281644200) (lf 1144014369366392856) (lf 131954281644200) (lf 131954281644200)) (node (lf 5436465229) (lf 1080973869248479290) (lf 5436465229) (lf 5436465229)) (node (lf 17248952559) (lf 140747018305550) (lf 17248952559) (lf 17248952559))) (node (node (lf 114908697059465) (lf 10939760692) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 918821190502875166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 116012436029500) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 7674674287159932289060) (lf 8523833403) (lf 8523833403))) (node (node (lf 253977) (lf 6346436645261274316816) (lf 253977) (lf 253977)) (node (lf 96114251527134608856891438) (lf 7527172394363048755240) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1876131) (lf 8560054936911655288840) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 828755793951522858) (lf 3375385) (lf 3375385))) (node (node (lf 11342749833) (lf 9372026932528314974224) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035271) (lf 139646432919598) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 91263491948556) (lf 7449960491) (lf 7449960491)) (node (lf 3490127) (lf 140750239547452) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 8560172060188781084734) (lf 1335431)) (node (lf 1053936882281627786) (lf 864783491727163416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 109955995090996) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873101) (lf 129749620326412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885804043) (lf 112163272884248) (lf 2885804043) (lf 2885804043)) (node (lf 33538661834773) (lf 1144024264971190296) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329169461) (lf 738671706776043540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408787) (lf 927847087293972544) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 7822338308443889827870) (lf 12953526441) (lf 12953526441)) (node (lf 1007709) (lf 936823494652559368) (lf 1007709) (lf 1007709)) (node (lf 141304358887615) (lf 1153035864822644772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044227608610) (lf 819734300642885648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1080958476085526572) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 7674701293364533772296) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 8560226092389193351210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 1153051262549065832) (lf 2483200005)) (node (lf 130303739125925) (lf 94566321848344) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 1080977167783411764) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438094895) (lf 1062977062656868364) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81604190059559036492267526) (lf 107212987924510) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 756691602709479454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 696403) (lf 1044957718224109576) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 1062930883168141332) (lf 16577880247) (lf 16577880247))) (node (node (lf 5973155865) (lf 711647907975200784) (lf 5973155865) (lf 5973155865)) (node (lf 35738221977645) (lf 9371720700947792756776) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 666607515668217864) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 7674674288259443916838) (lf 3227907) (lf 3227907))) (node (node (lf 100616656707719) (lf 7527091316375616405520) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 7527136367765052981292) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (node (lf 3178809) (lf 8707718984583891894322) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 113254932578328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 8855337975369133785142) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 8560036925811680657422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 10939170862) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 774706005648179230) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 1004393987374891044) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248887001) (lf 7674611236765148987428) (lf 17248887001) (lf 17248887001))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 819747495050919976) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 6272640657369000624136) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 8560226090190170095654) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999397) (lf 864770301614358544) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 8321925166) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 801730896981164044) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 1153029269094957112) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869319544422404) (lf 864780748316999696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 116553870163992) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434569) (lf 112158508154938) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177937) (lf 8781505941087655018510) (lf 16175177937) (lf 16175177937))) (node (node (lf 1204243) (lf 107214597996598) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1144001175226843166) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 17181597756) (lf 1728711) (lf 1728711)) (node (lf 68727329366077) (lf 9002839860469435924516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 532505) (lf 756683906128085008) (lf 532505) (lf 532505)) (node (lf 140200551833759) (lf 8855364989270316662824) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 7674647250169005228040) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1153022671085568042) (lf 3178789) (lf 3178789))) (node (node (lf 128104447385737) (lf 86864505847832) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 954875276826345518) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 801734195516096524) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 1071964470836232252) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1098992666072973372) (lf 90117)) (node (lf 1400875) (lf 900806791724777496) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 116556554731566) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 1044928579017981964) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111943) (lf 107213658325016) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031301390908245950482) (lf 918839882200645656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448841) (lf 7600959383852160712768) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 8707800029585975410702) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 107215269134394) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 864777994169171998) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 140753059340392) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 1044925280483246116) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 139650796011678) (lf 864785690750468140) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1062942977796046890) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1153049060707205182) (lf 1335443)) (node (lf 59926403964965) (lf 1144006672784883736) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 918839882200645684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307497500845) (lf 1044939574134423564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 909820593553129611) (lf 13087244312) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 33538930286629) (lf 1144026463994478616) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 9371900865823608832078) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662549) (lf 765693304540315668) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 105564056027200) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 774711497971826728) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 140746615259144) (lf 1007643) (lf 1007643)) (node (lf 9445881521099197104318) (lf 1153051257985663012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026915284316102818) (lf 1143993478645399568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 828760191998033970) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1153055660998295662) (lf 13221568645)) (node (lf 61026049810471) (lf 105557411610648) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815690) (lf 864791188308705334) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735759) (lf 140753863868428) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113809185431691) (lf 918841537642201128) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 756691607138664478) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 122606552645644) (lf 1990867) (lf 1990867)) (node (lf 16577896681) (lf 6272640672762163413028) (lf 16577896681) (lf 16577896681))) (node (node (lf 1302683) (lf 819734300642705424) (lf 1302683) (lf 1302683)) (node (lf 11658900736126696718380) (lf 1080956277062221864) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810525) (lf 6272631650169745866760) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 855775192826740774) (lf 3350935) (lf 3350935))) (node (node (lf 1035920284480454790) (lf 864770297587777552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 9371810775139363586092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 765690004797243404) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 855785088431390776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 16174817453) (lf 100059450884120) (lf 16174817453) (lf 16174817453)) (node (lf 8781650092566125297862) (lf 954863184882860086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 6789203537927871021070) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898505) (lf 13086703662) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322675) (lf 864777994169073694) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 1062965521542905892) (lf 729159) (lf 729159)) (node (lf 1153056760913526968) (lf 6789203550022498926628) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 105014031999119) (lf 7084261372214724771856) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 1144006672785031208) (lf 69823216705583) (lf 69823216705583)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3293455) (lf 6789203553321033809962) (lf 3293455) (lf 3293455))) (node (node (lf 92919941079177) (lf 7600977371862391160848) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1080963973643681838) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 936838887815544844) (lf 16175145161) (lf 16175145161)) (node (lf 3424585) (lf 9003074058645175894072) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 140753058463804) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 86869740339224) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7969930299079227113608) (lf 139646433460270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 97860561813516) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454313395251101828) (lf 10939170840) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 133052920774802) (lf 105561438289944) (lf 133052920774802) (lf 133052920774802)) (node (lf 5436448785) (lf 9371846814931498893376) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 8781695092272004923406) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 10939760698) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 7379562407478526738462) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 747672307484426248) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884832141374) (lf 140748494700580) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1368227) (lf 774698304234946576) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 1144008871808188460) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 936823494652952584) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 7674701312056231444522) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1153035866970128452) (lf 872488965)) (node (lf 33538124849165) (lf 94561892663320) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 105561438289972) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218401956012) (lf 936856480001851404) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 81000834017446539126980612) (lf 107212987285534) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 131949717749784) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178546321) (lf 1144046255204171888) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800631) (lf 9002812830075578630164) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 7084324435803647606824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 639585917903945736) (lf 1810635) (lf 1810635)) (node (lf 17249067201) (lf 8707628905994274553894) (lf 17249067201) (lf 17249067201))) (node (node (lf 1368103) (lf 918813493921480720) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 918828887084318764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 855781789896507442) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 131948911902744) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 1144014369366425654) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788374734) (lf 8560027918612425900046) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955787) (lf 94568939208748) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 129756532932620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577798329) (lf 8560036937906308562980) (lf 16577798329) (lf 16577798329))) (node (node (lf 10671579275) (lf 918813493921251344) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 92362869473320) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 7010501413119470108680) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 1062940778772791334) (lf 3227913) (lf 3227913))) (node (node (lf 31338833174565) (lf 79173159174160) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 9371900847131911159852) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 1044913185854963724) (lf 1908841) (lf 1908841)) (node (lf 3277119) (lf 1062950674377441336) (lf 3277119) (lf 3277119)))) (node (node (node (lf 22541666230281) (lf 107212047581200) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174620817) (lf 954863182198259736) (lf 16174620817) (lf 16174620817)) (node (lf 8781650092016033906830) (lf 105561438289978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 1044913185855340558) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 10939220020) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 86865311334430) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 1044957720237375526) (lf 581655) (lf 581655)) (node (lf 1153055660596461752) (lf 1153019372147982372) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 999903581552427150) (lf 8855148803294062952464) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672799) (lf 8855301938875533361192) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 765686707470549000) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 8707664936990316838954) (lf 3195157) (lf 3195157))) (node (node (lf 15637749927) (lf 8855364976076177129488) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614661) (lf 116553870164014) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 140748494503948) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 1044939574134423612) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 140753461166140) (lf 1597573)) (node (lf 94569476931722) (lf 92362466721816) (lf 94569476931722) (lf 94569476931722)) (node (lf 8560262142083443753096) (lf 1080963973643681844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824881924623630630956) (lf 107756703416332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 105564055535640) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 954873077803057176) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1080969472007602240) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 6272631656766815633428) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 900827140743299136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511056563710617518104) (lf 8855301933377975222302) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564368585) (lf 74770817318920) (lf 14564368585) (lf 14564368585)) (node (lf 141304358985967) (lf 1153025969217847332) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 29140078370853) (lf 7527046280379342618640) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 918828887084269612) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 1098953083654209544) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 1153025969620500522) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1153051260938453072) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 927836086473162776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 954875276826345524) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 1062963868517138444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 756691601904173086) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118928) (lf 122604673794056) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023655) (lf 9002839851673342902292) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1080976073842098252) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 7822194198753371848744) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826971) (lf 8707502788712033533960) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 1153019372282200102) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1143993478645448720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 94566321963052) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 1098976173398392882) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 3892740120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920481182758551566) (lf 7822284278442500816950) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946281) (lf 747675607495917582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394321764490) (lf 1080971124496269356) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 950349691261059092) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443580633) (lf 6789167521225479897124) (lf 16443580633) (lf 16443580633))) (node (node (lf 1802394) (lf 79173158895632) (lf 1802394) (lf 1802394)) (node (lf 69823350956087) (lf 1080956277062271016) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 8707601867903835865096) (lf 1810645) (lf 1810645)) (node (lf 3178765) (lf 8560145025396877279270) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999399) (lf 7600923328666862616592) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 105557411659822) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 81367887151116) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 8707718987882426777656) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 107212047810576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131952939434128) (lf 105557411708952) (lf 131952939434128) (lf 131952939434128)) (node (lf 62127843434573) (lf 109959484866618) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194321) (lf 7674701296663068655630) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940559) (lf 8322048052) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 927828389891833886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 122609505796156) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 8560118002699601379364) (lf 17114816755) (lf 17114816755))) (node (node (lf 253969) (lf 756683905322778640) (lf 253969) (lf 253969)) (node (lf 106115691372703) (lf 7600959370658021179432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 8707628889501600137224) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 7010591503803715354666) (lf 3424537) (lf 3424537))) (node (node (lf 15637749925) (lf 1143993478646038544) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147913) (lf 900825483422728238) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 855775192826560524) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 936856480001851452) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 8707746012778725933118) (lf 1597575)) (node (lf 128654337392778) (lf 918826688060915736) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772262603) (lf 113254932627508) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 130849266171916) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 113262784528408) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 927853678659469336) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 8855365009061525962828) (lf 132505178595533) (lf 132505178595533)) (node (lf 13724936101522781798452) (lf 9002749779680795328532) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14295408773) (lf 954868685058244672) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897448) (lf 8855355976573503766558) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 1044909887320064008) (lf 761883) (lf 761883)) (node (lf 140204578824383) (lf 8707908128071660404772) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274378863047984037892) (lf 79168729890832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 94566321913900) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8560145008904202862600) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 8707800044979138199594) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 1153052362060709992) (lf 4630683653)) (node (lf 15906218149) (lf 1144008871808172056) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629957) (lf 113258019799092) (lf 130306960629957) (lf 130306960629957)) (node (lf 110620845065368920025317422) (lf 140753058463756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370651179753903570950) (lf 1144021518340046878) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 1062924286098563080) (lf 942163) (lf 942163)) (node (lf 17114783975) (lf 1098959680723976212) (lf 17114783975) (lf 17114783975))) (node (node (lf 84628054252196339615170568) (lf 756683904919994384) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311925) (lf 819747494782418984) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056395) (lf 7010429355525432049672) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 8560118003799113007142) (lf 3252619) (lf 3252619))) (node (node (lf 127005875314855) (lf 7822239221555506102288) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 7600923344060025405484) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375)) (node (lf 3211577) (lf 1153025970157371442) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 12953428137) (lf 116553870114840) (lf 12953428137) (lf 12953428137)) (node (lf 131405666967751) (lf 7822338321638029361206) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 765690006005432334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9346855575561) (lf 100066497314862) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 9371720695450234617886) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 950357388916310052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248886969) (lf 8560054952304818077732) (lf 17248886969) (lf 17248886969))) (node (node (lf 4228112407) (lf 711647909048991760) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 7084369471799921393704) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 6789149491433807593480) (lf 1826975) (lf 1826975)) (node (lf 3326221) (lf 1153035864956862502) (lf 3326221) (lf 3326221))) (node (node (lf 57727112224777) (lf 9371810759746200797200) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 139646432870446) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 828752495148040204) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 8560226100085774745656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014209030) (lf 878307490117713936) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32439150206995) (lf 131948912001048) (lf 32439150206995) (lf 32439150206995)) (node (lf 44535523123217) (lf 1080977167783411770) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248952553) (lf 1153025967741452302) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 864791194952532022) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 819741997492781086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 17181696060) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675347548) (lf 1153022670682914852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 532497) (lf 7084306408210998558736) (lf 532497) (lf 532497)) (node (lf 105565935550622) (lf 1144006672785571880) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 9002812823478508863496) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 855777391849996330) (lf 3195173) (lf 3195173))) (node (node (lf 12416524425) (lf 86864908501016) (lf 12416524425) (lf 12416524425)) (node (lf 128107668906181) (lf 1080976068271767598) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 828755793682972684) (lf 16846282987) (lf 16846282987)) (node (lf 3473749) (lf 140750642249788) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 140751447654460) (lf 90119)) (node (lf 32438747504683) (lf 918821190502694936) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 1144030862041055278) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1062942977795899404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 94568939094040) (lf 110512261177481) (lf 110512261177481)) (node (lf 100067571941522) (lf 927847081589604376) (lf 100067571941522) (lf 100067571941522)) (node (lf 62127843418185) (lf 7822320312737077985344) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 8781587005880947834894) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 109964249595962) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 1080950779504181278) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 140753059438696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 69827243663423) (lf 1062939679261163556) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 352291) (lf 756683910557270032) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 927836086473179180) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1153022668803866632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1071950177185005610) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1153051259730493502) (lf 1597587)) (node (lf 33538124898317) (lf 94561087356952) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 927847081589604404) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 1062953972912341004) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42334217707533) (lf 139651063988248) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538930286613) (lf 1080977167783411736) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 1080977168588996686) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443547861) (lf 7231889370199221420052) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546515) (lf 107215269625920) (lf 10671546515) (lf 10671546515)) (node (lf 94902964506261946789871642) (lf 774711498374479912) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12765696388744587329562) (lf 6051171642093026263048) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9445881518900173848766) (lf 1153055656032239652) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412490009117514285188) (lf 819734300642934800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 819749698503360556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 8781478939281100046386) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743823) (lf 109955994992664) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062970472097464516) (lf 954863182198292534) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 8781316789903305113614) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87420906365063) (lf 94568939110444) (lf 87420906365063) (lf 87420906365063)) (node (lf 93694038668630720082395158) (lf 9371702681051725103134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 116010422517772) (lf 1728659) (lf 1728659)) (node (lf 16577896633) (lf 6789149506826970382372) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269907) (lf 79168729710608) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 92367298609192) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 6567779555349635563528) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 882796790993616934) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 918813493921529872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 828740400519954444) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 882806686598266936) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174653585) (lf 864791188308672536) (lf 16174653585) (lf 16174653585)) (node (lf 8191291231262545068174) (lf 1080963974449463350) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 8781478919489890746382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957263) (lf 105564055535662) (lf 5435957263) (lf 5435957263)) (node (lf 100617327796375) (lf 927828389891784734) (lf 100617327796375) (lf 100617327796375)) (node (lf 974937) (lf 1062972118612672548) (lf 974937) (lf 974937)) (node (lf 1153056760913395896) (lf 801730897652367396) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 999886538786652302) (lf 7379409277394614468624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705567) (lf 7379562412976084877352) (lf 69823216705567) (lf 69823216705567)) (node (lf 876647) (lf 8707610875103090622472) (lf 876647) (lf 876647)) (node (lf 3326223) (lf 801734196187250730) (lf 3326223) (lf 3326223))) (node (node (lf 128104447402149) (lf 8855355968876922372112) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 100063880069166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145129) (lf 1044925280483049484) (lf 16175145129) (lf 16175145129)) (node (lf 3391821) (lf 1153051259327840312) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1071986461069115452) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1144001175226662936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 100059450884148) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 101159096745996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 13086654488) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 1144019866924613656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418129) (lf 7822338327135587500096) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880243) (lf 1153049057485979662) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 13087244346) (lf 46730922074131) (lf 46730922074131)) (node (lf 94298575369917379513745432) (lf 7527136360068471586846) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 765686706262343688) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884832075838) (lf 8560145024297365651492) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 819749693805723692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1044909887320457224) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 8560145027595900534826) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1153051260133146692) (lf 1409359877)) (node (lf 59927477723173) (lf 864785690750451736) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 1144019866924613684) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1062957271447273484) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270329483274) (lf 107212987334686) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864341) (lf 1144046255204073496) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080978823360118984) (lf 1004392885984198664) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7986798647) (lf 1153019371074240532) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 7379472340983537303592) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056413) (lf 7010402333927667777544) (lf 2056413) (lf 2056413)) (node (lf 141304358904001) (lf 1153014974235623462) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 30239724216359) (lf 954842291477315600) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 927836086473277484) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 1044932977064640562) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585063) (lf 8321875992) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 7379562420672666271798) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788341966) (lf 8707601871202370748430) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124955783) (lf 864785697394393132) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 774706001218994206) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 129757338238988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985321) (lf 8707610890496253411364) (lf 17248985321) (lf 17248985321))) (node (node (lf 1261716) (lf 927820693310210064) (lf 1261716) (lf 1261716)) (node (lf 69823350956091) (lf 864783491727261736) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 1071947978161750054) (lf 3260681) (lf 3260681))) (node (node (lf 22542605918217) (lf 1143993478645497872) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 1144008871808827436) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227529) (lf 1062927584632881164) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 1071957873766400056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 734173610343907344) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174817425) (lf 1080963973643681816) (lf 16174817425) (lf 16174817425)) (node (lf 1712209) (lf 1144019866924613690) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 1062927584633257998) (lf 16175194345) (lf 16175194345))) (node (node (lf 5435957257) (lf 105564055535668) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 864777994169122846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 122606955495466) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 828752495416639524) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 711647914283483152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 864783495753891880) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 7231889363602151653384) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 8781451913285289263146) (lf 3277077) (lf 3277077))) (node (node (lf 128104447402121) (lf 9371900831738748370960) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 131948912001070) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 765703198936973324) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 1062953972912341052) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 140753863868476) (lf 1138823)) (node (lf 128654404575394) (lf 819747494782369816) (lf 128654404575394) (lf 128654404575394)) (node (lf 1663051) (lf 100063880069172) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 114354578489356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739467) (lf 107215269134360) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 1080973869248479256) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 7600977402648716738632) (lf 7583965201) (lf 7583965201)) (node (lf 68727329415221) (lf 6567779561946705330196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840614172431630340) (lf 918839888039215168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 864777998195752990) (lf 12953526455) (lf 12953526455)) (node (lf 1777877) (lf 855758700151930888) (lf 1777877) (lf 1777877)) (node (lf 141304358985919) (lf 8707800041680603316260) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528894341157) (lf 9371720687753653223440) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559289) (lf 927836086473228332) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 140746615652360) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 7674728333653995716650) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 1153052360450097232) (lf 2483134469)) (node (lf 11611234469) (lf 954857684640038936) (lf 11611234469) (lf 11611234469)) (node (lf 121510062301381) (lf 1080976068271767604) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 1071971067906097164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863553039) (lf 927848736225869854) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 756691602306826270) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823360086160) (lf 950373879711924232) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023607) (lf 855765297222090772) (lf 2023607) (lf 2023607))) (node (node (lf 31337759285257) (lf 112163273277516) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 8855211866882985787432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728715) (lf 8781289765007005958152) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 828753594928267302) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 819734300911386640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 1144008871808286764) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1153049057083326472) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 140749434224690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 105557411659800) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920481182758518798) (lf 8855301946572114755638) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946257) (lf 7010510423617259749390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394321764486) (lf 107213927448620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091751) (lf 7822194193255813709854) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 950357387842568212) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443580601) (lf 765702100633337892) (lf 16443580601) (lf 16443580601))) (node (node (lf 14765211796) (lf 1143993478645219344) (lf 14765211796) (lf 14765211796)) (node (lf 35738356146207) (lf 92367298658344) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810637) (lf 9002749773083725561864) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 8781505954281794551846) (lf 3195149) (lf 3195149))) (node (node (lf 57727112241161) (lf 7822284257551779889168) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 112155286732846) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 747687700647411724) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506497) (lf 8781505964177399201848) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 878301992559493136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131954281644176) (lf 109955995090968) (lf 131954281644176) (lf 131954281644176)) (node (lf 44535523155985) (lf 954875276826345530) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177961) (lf 8560145012202737745934) (lf 16175177961) (lf 16175177961))) (node (node (lf 14026940553) (lf 13087244340) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1080950779504132126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 129756532932668) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 8707691955289546227748) (lf 17114816747) (lf 17114816747))) (node (node (lf 532511) (lf 756683905725431824) (lf 532511) (lf 532511)) (node (lf 140200686117047) (lf 8855337967672552390696) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 801715504489578504) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 8707691958588081111082) (lf 3490079) (lf 3490079))) (node (node (lf 101716168319113) (lf 756691601501437976) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 1144019866924613678) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846266603) (lf 1062940778772611084) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 1044942872669356092) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 8560226103384309628990) (lf 1204363)) (node (lf 1417261) (lf 954855485616750616) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 131948912001076) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 134148203708428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 116561319460888) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 954875276826345496) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 954875279510765644) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724904574675183108148) (lf 1153011674492731412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 116558232961156) (lf 954870336271843392) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638710399027) (lf 918821193724297246) (lf 34638710399027) (lf 34638710399027)) (node (lf 680011) (lf 1062924286097981448) (lf 680011) (lf 680011)) (node (lf 140204310388927) (lf 1153049058962374692) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88255274414891845003001860) (lf 864770297587679248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 1144008871808237612) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707718961494147710984) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 1153035865225297962) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 1153055660595642472) (lf 4630814725)) (node (lf 129753983303844) (lf 3490037784) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854109071898132676) (lf 1144027563506122804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 1071986461069115404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723237347941498886) (lf 774711505823563816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638441930803) (lf 7527028273677414498334) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 140751649439752) (lf 679955) (lf 679955)) (node (lf 17114783927) (lf 140747420958740) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 774698303697911824) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 92362869424168) (lf 68723839311917) (lf 68723839311917)) (node (lf 1663131) (lf 7674512142180183867400) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 8707691956389057855526) (lf 3285391) (lf 3285391))) (node (node (lf 127005875298439) (lf 8855256889685120040976) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 7822284272944942678060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 1153055654153191432) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 8707800049377184710706) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 11611218065) (lf 131948911951896) (lf 11611218065) (lf 11611218065)) (node (lf 114912858267791) (lf 8855355989767643299894) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657386792662171728) (lf 7674611224670521081870) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140973581) (lf 107214597963822) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 86864908632094) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 116009483075620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248755897) (lf 8707628904894762926116) (lf 17248755897) (lf 17248755897))) (node (node (lf 4228112399) (lf 711647909451644944) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148511) (lf 9371765736944066543656) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520221225040) (lf 747672308961034248) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383))) (node (node (lf 57728185999369) (lf 7527172381168909221904) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 100059450884142) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 90163980304396) (lf 15638257833) (lf 15638257833)) (node (lf 3227973) (lf 9002947957855609290808) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014209028) (lf 1144021517400522768) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 32439284424723) (lf 8321974296) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965263) (lf 131949717749818) (lf 7583965263) (lf 7583965263)) (node (lf 16175145169) (lf 7674728318260832927758) (lf 16175145169) (lf 16175145169))) (node (node (lf 82814444134824463330082835) (lf 878307492667850806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813353) (lf 7084369466302363254814) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 140751649882174) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675216444) (lf 855774093315112996) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297071879068254224) (lf 7379454313390888255504) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 139650863194294) (lf 94561490026540) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 828737102253850632) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 882798990016872490) (lf 3227941) (lf 3227941))) (node (node (lf 15637881001) (lf 819741997224149016) (lf 15637881001) (lf 15637881001)) (node (lf 119310502109321) (lf 954876376337989678) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 93462515236876) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 1044949469739221052) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 1062977062656868412) (lf 155655)) (node (lf 32438747488267) (lf 954849988058529816) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107668906121) (lf 131949717749806) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1071950177184858124) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 107213926793240) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133053122240674) (lf 954868679756480536) (lf 133053122240674) (lf 133053122240674)) (node (lf 44535388905489) (lf 8855337980866691924032) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 1153035863346249742) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013756563) (lf 112163272884282) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 86869740568606) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 639585914816921608) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 1071946878650122276) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 417827) (lf 9371702673355143708688) (lf 417827) (lf 417827)) (node (lf 35738356260921) (lf 1080958476085477420) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 855758700152324104) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1098971775351881770) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 1153052359242137662) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 94561490010136) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162629) (lf 954868679756480564) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152620) (lf 1071961172301299724) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652990688889487364) (lf 774708756708950046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325524332597) (lf 1080980466318344216) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912724066449) (lf 1144027563506499662) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615636) (lf 8781415872393642328084) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282159251) (lf 1144019869408149568) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 6715389554328785485864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 765703200144965670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026913085091496068) (lf 79168729939984) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 864785690750566444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 8781532959386884407304) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 9002839868166017318962) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585067) (lf 112155286683672) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815684) (lf 1080963973643714614) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1144046262788374758) (lf 738668408241160206) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113809185431687) (lf 94568939159596) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855654) (lf 774706000413687838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 14160461836) (lf 1744981) (lf 1744981)) (node (lf 17249001705) (lf 747687702123823140) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269899) (lf 864770297587499024) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 1144006672784932904) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 6789140484234552836104) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 936839987327369254) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 954842291477364752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8855337969871575646252) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 78069352218636) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 936849882932019256) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 105564055560256) (lf 1122313) (lf 1122313)) (node (lf 12953395345) (lf 918834384642424856) (lf 12953395345) (lf 12953395345)) (node (lf 8781650092566125297806) (lf 9372026953419035902006) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194349) (lf 882783596854083598) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 107215269134382) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 1144001175226794014) (lf 135801968418983) (lf 135801968418983)) (node (lf 729111) (lf 140751649669156) (lf 729111) (lf 729111)) (node (lf 1108019664322756792) (lf 8781451909986754379812) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638307647519) (lf 7600923341861002149928) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 1153012773199069192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424531) (lf 7010564482205951082538) (lf 3424531) (lf 3424531))) (node (node (lf 12416524455) (lf 918813497142902800) (lf 12416524455) (lf 12416524455)) (node (lf 99135754527527676485877768) (lf 1144014369366392878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 1062939679260966924) (lf 15638012073) (lf 15638012073)) (node (lf 3457357) (lf 882809985133166652) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1099008059235991612) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 774711497837576216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 864791188308672564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 1062950674377408524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900812294115631238) (lf 107214597963800) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 33538930286643) (lf 918844280247222296) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583965257) (lf 8855355995265201438784) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 8781713106670514438158) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801122323) (lf 139651063988282) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511056563710617616424) (lf 7600923336363444011038) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 729161) (lf 801715503818178568) (lf 729161) (lf 729161)) (node (lf 1720444884563640382) (lf 8707718976887310499876) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1466531) (lf 774698304637599760) (lf 1466531) (lf 1466531)) (node (lf 12953575609) (lf 864785690750517292) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 1062924286098374664) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 8707718980185845383210) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 1153049061915164752) (lf 2483101701)) (node (lf 59926403915789) (lf 900814488306286616) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 927851479636181044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994217999302828) (lf 140750642249740) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797121270128132100) (lf 107212987383838) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538661720085) (lf 139646433460248) (lf 33538661720085) (lf 33538661720085)) (node (lf 941365585509941392) (lf 1004393985495842824) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023667) (lf 828743699323617300) (lf 2023667) (lf 2023667))) (node (node (lf 819742003734659206) (lf 1080973874818842696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738222026797) (lf 7527046293573482151976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810587) (lf 7674485120582419595272) (lf 1810587) (lf 1810587)) (node (lf 17248952513) (lf 801731997163995174) (lf 17248952513) (lf 17248952513))) (node (node (lf 88858040197222780681601030) (lf 1080943082922737680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 954857684640153644) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 9002947931467330224136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 1062947375842558002) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 139646432821272) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920481182758551622) (lf 7527136373262611120182) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1144045712696983758) (lf 8781388847497343172622) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 711647915559436422) (lf 878307491996762156) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 7084324430306089467934) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 17181597708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985305) (lf 1153012775078117412) (lf 17248985305) (lf 17248985305))) (node (node (lf 14765211796) (lf 954842291477086224) (lf 14765211796) (lf 14765211796)) (node (lf 35738356211759) (lf 918826688061014056) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 7674584199774221926408) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1098969576328626214) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241189) (lf 7379562399781945344016) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 100059182432302) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1071934784021839884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 1098979471933276216) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 878288798419763216) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564660367504) (lf 100063880069144) (lf 105564660367504) (lf 105564660367504)) (node (lf 44535523156041) (lf 927851479636181050) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419363537) (lf 1071934784022216718) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956873) (lf 107215269134388) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 900806791724957726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557378146326) (lf 116010422599730) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8389615675) (lf 7010591500505180471332) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362330137) (lf 9371657637358869921808) (lf 4362330137) (lf 4362330137)) (node (lf 96111964126363120197550110) (lf 9371810772940340330536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876163) (lf 7674611221371986198536) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 1153019372550635562) (lf 3293461) (lf 3293461))) (node (node (lf 12416524453) (lf 1080943083728535568) (lf 12416524453) (lf 12416524453)) (node (lf 110514274869385) (lf 8321974318) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 828753594659684364) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 1098982770468175932) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 7674728344649111994430) (lf 1204359)) (node (lf 1053936882281627786) (lf 92362869375000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 105557411708980) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 127550328635404) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2885787659) (lf 109964249595928) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 109959484866584) (lf 33538661834789) (lf 33538661834789)) (node (lf 101553901283135817486237712) (lf 8855355999663247949896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727329300533) (lf 6789140490831622602772) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182981059645083369476) (lf 918841539252813888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 9371810767442782191646) (lf 12416639145) (lf 12416639145)) (node (lf 1777865) (lf 882780298318807048) (lf 1777865) (lf 1777865)) (node (lf 141304358953199) (lf 9002947946860493013028) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88253503491431971867082756) (lf 79168327237648) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 954857684640104492) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 7231979435594699227144) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 9002893906963499352106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 1153055658985029712) (lf 4630618117)) (node (lf 15906218155) (lf 1080958476085461016) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323589) (lf 112158508154932) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 140751447654412) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 89620801880094) (lf 43433863667727) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 6715371534432717832222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080978823225868432) (lf 1004417075240370184) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783987) (lf 882786895388966932) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410057) (lf 131954482577520) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 774711503206318120) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056403) (lf 6272559592575707807752) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 7010591501604692099110) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 7084369458605781860368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 7379562415175108132908) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 8781713103371979554824) (lf 7449927719) (lf 7449927719)) (node (lf 3522871) (lf 7674701316454277955634) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 112155286732824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920480632667160590) (lf 864791192335286326) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856913489) (lf 7674593210272011567118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927828394254614662) (lf 1144008874291871788) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 8855211861385427648542) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206549) (lf 116008409333780) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443449529) (lf 7010528450110397169700) (lf 16443449529) (lf 16443449529))) (node (node (lf 1802388) (lf 6198817656675055681552) (lf 1802388) (lf 1802388)) (node (lf 69823350956079) (lf 1144006672784982056) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 1153011673687425032) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1153025969352065062) (lf 3244301) (lf 3244301))) (node (node (lf 31338833158153) (lf 8855301925681393827856) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 131948911951918) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 765702099425329164) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 107212047859728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131954281611408) (lf 112155286781976) (lf 131954281611408) (lf 131954281611408)) (node (lf 5436465225) (lf 1080976068271767610) (lf 5436465225) (lf 5436465225)) (node (lf 17248952557) (lf 8707718964792682594318) (lf 17248952557) (lf 17248952557))) (node (node (lf 114358941237384) (lf 100066497347638) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653868811560468630) (lf 86869740519454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 129757338239036) (lf 1777815) (lf 1777815)) (node (lf 139654823035114) (lf 8781478931584518651940) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 204817) (lf 6715371526736136437776) (lf 204817) (lf 204817)) (node (lf 140200686117023) (lf 8855355982071061905448) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 7010564463514253410312) (lf 1892547) (lf 1892547)) (node (lf 3277089) (lf 8781478934883053535274) (lf 3277089) (lf 3277089))) (node (node (lf 128105521160357) (lf 774706000279355416) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 927851479636181038) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 140748628738060) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 1062957271447273532) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 1153035866567475262) (lf 1335435)) (node (lf 33538124898341) (lf 1080956277062172696) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 8321974324) (lf 15772278987) (lf 15772278987)) (node (lf 132507057823917) (lf 17180360716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 131952334995480) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 1080976068271767576) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595529) (lf 9371900864724097204300) (lf 132505178595529) (lf 132505178595529)) (node (lf 112434676543674628493180980) (lf 747678906030800916) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 8855364983772758523934) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 1071931485486940168) (lf 1007691) (lf 1007691)) (node (lf 9445881521099734106334) (lf 8781713118765142343716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 1080943082922688528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 819749694074175532) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002866866674037407752) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 8707908131370195288106) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 1153052362329145452) (lf 10000343173)) (node (lf 34637770743847) (lf 100059182383128) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769924) (lf 131949717749812) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192090831) (lf 140753326931980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044522893318) (lf 878296496611885096) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 31339772796967) (lf 7822176178857304195102) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 140752454746120) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 1153035863748902932) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959676955) (lf 79167924404240) (lf 3959676955) (lf 3959676955)) (node (lf 68723570810925) (lf 864783491727212584) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056347) (lf 8707529810309797806088) (lf 2056347) (lf 2056347)) (node (lf 3293443) (lf 8781478932684030279718) (lf 3293443) (lf 3293443))) (node (node (lf 819747502366670982) (lf 819734305340571664) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7822338331541218279556) (lf 8855301941074556616748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 738668406630367244) (lf 15638257831) (lf 15638257831)) (node (lf 3309881) (lf 1153035865762168882) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 16174653609) (lf 8321925144) (lf 16174653609) (lf 16174653609)) (node (lf 131405666967695) (lf 8855364996966898057270) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657386792662138960) (lf 8560054940210190172174) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 44531361898509) (lf 10939220014) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642841255) (lf 819741997224280094) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 122606552842276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15638143161) (lf 8781415881189735350308) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551816850382935736334) (lf 6715326490739862650896) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705591) (lf 864783491727310888) (lf 69823216705591) (lf 69823216705591)) (node (lf 843877) (lf 7010510420318724866056) (lf 843877) (lf 843877)) (node (lf 3211535) (lf 1153051258119880742) (lf 3211535) (lf 3211535))) (node (node (lf 11342766245) (lf 7600959357463881646096) (lf 11342766245) (lf 11342766245)) (node (lf 57730333745221) (lf 864791188308672558) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 855774093314916364) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 1153035866164822072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92918464454791) (lf 89620801110040) (lf 92918464454791) (lf 92918464454791)) (node (lf 92484965266054652776169490) (lf 139646432919576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436465169) (lf 139646433460282) (lf 5436465169) (lf 5436465169)) (node (lf 17248952529) (lf 8781532962685419290638) (lf 17248952529) (lf 17248952529))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 8855256897381701435422) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023623) (lf 140752455188542) (lf 2023623) (lf 2023623)) (node (lf 14020088513050138345532) (lf 882795691481989156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1335331) (lf 7527028265980833103888) (lf 1335331) (lf 1335331)) (node (lf 139650863194270) (lf 819749693805674540) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 936842186350624810) (lf 3260709) (lf 3260709))) (node (node (lf 15637749897) (lf 86865311154200) (lf 15637749897) (lf 15637749897)) (node (lf 128106595131529) (lf 113258019799086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 855777391849848844) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 1062963868517138492) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p27937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c84e81a08c5708fc3158d6e8e7b19dc31341a9831200340d4462b849a092c3154447831206a208ac1151b5e111c6d585ab020e06240d4800d009234646d1820f085a2e4c11482131add111e2238d8a822741340894447888e041c0c4873d1ade1d062fc82148e7b089468c444784fe041c84c904d144d04566b084470229162e3178752888f041c2238d790576121e0c4848689c30e6c02485ad0781104e20b845086230e6c02485ad078504566b0827f1a7a041c84c8115039207cc6d4858b0b6a104c26384c91b460e6c02485ad07860f5c2eb881f0e7a1ef418844139ac2041c0c484131b4601248374413822a07cc6d485b50b1607240c1827f1a7a00ec27086510ba6206440d87350e6e1e143b58413000e045a270c27f1a7a00ec1d08399022a07cc6d485b5020e42642c581c903061d0439a878503620c443dd87bd0e6e1cf43ed883d103e0ea435084e10ba50c461888d7e89c3041c349827f196a1d646d5860d09c22e5a3acc5a70c4e17cc2fc8da68e830e642c587d9103220ec1d585d30d4210943a0411584fe34f408390991afe42546d183990b2a00ec26487591b5216d40e987690d4204543c287350fb220641d585d3084a19443a0c60b090236aa08acd7f03a616d40c18d3d0826001c3a086510ba6206c39b876b209a04523a0cd3d1afe09c41c2830f209a1efc08a87410edd1da60e985b5107a1cdc3dd881b061e174c1c2865104e11d66083869d831216840d144e18aa61382317c8470f21111e0c1827f1a7a041c84c8d7f01f61a1415f82830f461cd441d8447212a368c2ca84c90d39111e08390991afe0afc0c1868504fe34f407d82830f461cd43dc81c906234134188427f820e0624022827f1b56169c0d4427f9a32181c02281072132062413f8d6f03520684846856d0b4216b42d581df1b46083c21690851afe35846bc82bf18221ad417984f70dcd11060e18015042d09fe1148607008a041c84c8d7f031206a42b685ad0b56368c6d7842d041e422c5c9420f888e14ac22041078312087411d82351b56362c68c8d6f0bde025c84f862f1b4616b40d381c903be07bc0f9825b1ac235fc6d485b5020e34f4107875909a609fa3acc5890736131c26c8daf0df20a9c350883d107e1cdc39d881b104e175c30b83d7084a0f0213fc39b0eb20f12107c18501f2040c6bc8321057e083c3ca8843051e1e9413f4759804e155420e844289a7005c08e41079b5216246bf839b0bde34646c5821d021600cc1528769214635e4083842507820f1428984d308220f3c8368154820f1a2c04b85ef030a02bc3a987590e6a1d043c88829041e185c198828b0d4e308c083855102a9428e6d786f91a7a00cc04b85ef043a32d485190ab8c2e42a605790a7905242964028758a1470e6c21283c1078a144c26fc55309bd1da6019839b012e061419080fb041e1e4439a87530ed202bc08b8425098e0f12409c7570fbb210c3ee462f9a3200dc11d8dab085a16441cc8d8b046a35bc84f80970bde061410e81890c5e069c2b685ab1b5e1be430b8825104e1cd439d87910fba083c1d58321099235e48428d3c8c5f346401b823b1b5610b411a8d6f012e08740c481df03e635846d485b510261cd431748139b5634642c88399012e17bc0c28d8b0f22204c107856706421a0c6bc828b2143040c083814ca13f025c2f78185043a06240078029009201146d18d3d0732164421680af0ea61d5c39a873b0f221f7410783ab064213246bc908f1b5d42660f78189212a368c84c81a3213b011469e8d19005200341cc81890ad6161c2d385ab1b5636bc21684c907561f7439d8757042e35bc84dc097045202ba84cc1ef212f06240d05095831201242d681a4a127209c848c8430ef9086630180a10431423e345828aa11b423469e82931afe07bc0d181a10ad6003410c429385260ab46bc8daf0b561a2c145800f0351423602281a1035207bc2b685ab1afe36bc845c2951af24216081828a93bf17e4316462f8ea602ba315cd2f1b5a026c2ff8216890f0a14143800f0ada06a2240c62b0ad618ba06ac18500a209040d940d381a6005406a44759a9e362c1578d3c88e711cc2439085090a11bc4f5447388ea42144f0847313bd11d62408c9708ea3262240c48d09023252844c18f210f051414544878926121c23d8c9aa083410481e508593c6279423c89dca087013c2da81b2a08341043299042a10702842a05081813617e410d507f818a41826d3d07f048636b41ed8da6a0ff35bc1ed8d6ca0fb19fc13b507b823a053a830c14302c90fee2ab906087db0fec1f68504a0f317fc3245077851a15ec10d5059a0b205b483ac14b004d104e2da81b4881b104c279840ca0e70e6c26c85a9078941c60c4906f8b5a06a22fdc5fd0bf61502836c145028e009a835c80920d3213c3fb50678296028a832c84f10111fc6210846a8e8b1d143f850638aae0f2c20c849908c941861e584688c9b17fc10d464b8c9a15cc325505f8eea2044431505d813e08623f9c7db10921fca82dc5b30be218ea82cc125029205b282bc2fb068e09e4164505584f20cb415c50538732123c24483a6a0a3195c32a9006a09f050c0b3504d9a7a04cc6bf504b8afe15ac824c0450351411e0c28247063e082a822c103051137860c0819a9a9b353401a802f1a2d35366f0802b1a99) (ReplayFast.packedGroup 6 0xdea39bc05b0a091a860818285831e0a1234fc16106f51a6e41e8d7f020e353c0e5825b04c2362c1518a13107a35fc0838d4f1b160a8c0e5868382ee25d230bc5b90c8d045608a8d188ac70264120820c868320f46bf838b020e353c1518340878b090c1e2411381f2040c08943c58b6e42fa089c1071a9e34f401c8d7f0546044a170c671072609da08bc18f05be070208ac5eb000e35bc10e883d1afe041c6a78181006a025c08a8dab0be6362c6d682a3022e1de44238791041a411c1218d991ac20b7c8674117843a20f46bf81071a9e06040cf81970b1e072c6d485631ac104560838d4f0b2600d42bd821d107a35fc0c78181022a131c14580f9020634f4154876f022d04560038d6f012e15f42bd856b043a20f46bf818f022a0b84007828a822b041c6a78593006a15ec2b58181015e1d5c421877d033e0aac85a4007843a063c11b8d8b1b56346434d8d3d022a001c14342e1884a10b41e24115820e353c0c08593006a20f46bf82a3033e1dfc41588410efa210c3ab818f0ada15ec2c086830d16086c6d7800d01261be434f9099015d001e0c78115057634646c5883d1afe041c6a78181043a08dc6d58593006a0a8c0cf8779108e1e143bf882b0eda1dec42487bb031e086c326856b0afa17ac6d682e10df236bc6d880071b320e1c30b81d90d9a36a230bc83d217635fa171c0630385001e15d8d3d020e353c01a883d1afe060416f8d61039616dc0da800702250b860838d4f0302164c01a883d1afe362c151819f0efe20ac420877d10861f244138cb5196e0d0c30b8737070e36c4212842d1b5236646d182e105c60fb41de84c70d9a1a846d75077831e0b7c14690770aea00540e3508f8302072c12681b08d37040c10e8d8b046e36ac68c81071a9e06042c98035107a35fc151819f0efe20ac420818f0516423c3418daf0df21a6a878c11d21df154c0a94281908e0a0468c50ed8136085a0dbc7850f2206da872d0e504e943ae31787788fbf20143ef50e98bf2085a873c6470e3236c2872c0d9014d438e2cd8624a1c320ec3bc50dd814614ac0a94289831e15b414450a18ada15ec3164da7844234623b7c76f033e20143c0483d907a0c540c790a1050920f686e818f020e353c0c090e105760b341678d991ac2207c41e8da90b1e16d40e7819b0ef2211c3c281b50362014411f824d1a5e35bc6d38dac8f4b1e940cf50e1a1ba063c0838d4f03020a1c142856d0b021a2c00780f9020636bc69e859700720ad40cf877b0efe2124415881b0eda045c26384c91b460c6c1e181c903fa079c1eb8da91ac2437e2da85d6a1bb362c86dc1071a9e08ac68c41b7847e0c7c10582090aca00140db50d9871e09da39bc6530e6d434e0838d4f0b2e1944338867721a5435e1e78026a1ab025c05750d39b5a36ac37c8736a1a30e6426483a8a19b063c86650cf831e15cc2bd81c7219b005c14650cb9b5a3664823c5f1208d432600a801d038e15d414650c7820643160c7828a903f041c6a787a5806a346239dc1810b2e0ac40cc47378bda184a23ac6510c490a0604b81071a9e36640c0828104120c7c6c542818ef2041c6a7803503021e5439d87a50502358423a819f032e165c2c781cb103e36ba23ac7950e761e941408d610f261cdc3c38779020e353c01a84751b3120f636d8db088eb041c6a7818108ea36bc41e8de10abe163c0d88da90582431a41ec1071a9e072c0e7881f903e35fa30dc5130a0911d608390c51a9d0a063bc81071a9e00d46cc84751b520a046bc85630c3637840e4818b020e353c8648daf0daa35fc154883d1a7943262df818b020e353c1558d7f059e0702862c2b11b151b0e33185e88c37041c6a785870b2e16646d78da30d161a9c36a84d91afe0aa469e45638b7e062c0838d4f030232d465b819f032e161c2c985970b3207246d58daf1b461a2c1cd85850c3617a436183ed05ca01840e2428188ea36a43bc81071a9e00d40c08323218a067c2b18597050236bc15e90c78daa35fa862c4751b52041c6a78291053e35fc36a8dae88eb1de40838d4f006a06042c78de1033e076423a8d7ea187018c0e250738b8e1412375c04720e511d60c581071a9e362c23a8297056235e46d782cf0d164112371c6e309ea1baa40ec843103943062f986268e6b1cd43c250bf830a1e143c881b3000a08323dcc7870e6e1e4c3dc475590921d523dcc20d012e346239ac7350f720c3a85ec7950f12035285dd04d06191cce3998008a1171cdc3aa80a68cd316e4334908aa173169c31350b790861f2285ac6a71b5d42ce0b180cea16318042a050af8732165426483aaa093062482450ad887610cc2a047a3908e1e8a851c31f0681427e29d8442a133109484c41a7831216840d3509d8312069a84cc4c709920f161e28da2a11b0e6c1e2508b8e32191a842c5b90bd141be02e81c29b4f026c3264c118b7e36a241fc5ab034706240d1483d8206423a41dc8470f09207e36a8da8902f062402485ad034d1e2639d87888e87159c3a188168eef20ac3bb47bf8c4a1dae2fa85f70a810a4e2f9864684ff161401381bd0b0a009c35f812d05e9045600e828a820f062408390991afe09fc69e829302291da63c381a190921e4a08ac11503be0682220c1df03121d640d285690ad611023acc00b001a070c2b982168343041c84a8da30312)) (q (ReplayFast.packedGroup 6 0x217c42287b5059209e459450bf85623baa69ec2c9165721143da48cf908a1dca45fc6b30d5e1612426c84f109a1bfa048c6890d6234f4595872b01221b9427b8a0f217e22f62ac88bc812334f4595872b0d6215643448a0f01221b8427b8171156222f61bb87210a7e059a048cb25141e1b7c85f8d3d16562ca439586b10d1222f445f837701222ccc59b83350d32233a864c55906ee413a861cb350bc62cb285fc171156142ee37a86f30b0942de26186f30d2142d62cd85e8a147032423244db875a136a84cc555093a106421f508f8b36189a407c4bf09b5177e408880e812312fc2ac87210e4a14b437a86f30b72136c2cf8584811f023c00580908bb3177c2ec46c38b72166c36150598222133a344c689068a416459c8d3d16561cac1cb8b29062a2c9c1ad8b228d132e1c55886891ac1421e37783310df91a2682c8b390d62156445e872b06ee2ca439083970d120c5459b8b27164a0a1c19a864184f23eaa31ec63d0c82161282cd059166d41fe31a870ca0cb0bfc16450598d262ca482c8b330de2153483286fd066a2c9283bc55b06e641ce0958166a0cb1a4c82c8b330a12153425c884d10aa213c40888090ffa157426784cb02163044236855b028605442958555165e122c1d1847112e22cb459880c90796119282cca0f0aa605c4558904d8286054a823c12920fd36be0a580c102c91ede3eb87b69b5b145c2f186e89b57201c6d4c85b10b1369e355836b0e15368e18d86e8903f0d6c7dd43538d560d4c40f4d61965634f60bc8a0e996f213c4264c1195622e1e0b88a0e919f283c28486ef0a9a12e408884cf10831ff440888550df920f613c82b88ff321143fc481f8dda1e9438587c9909a1eee427885c8f73419442645d98d6215642ec85850dea18f438f477590221dd23d2c6ed0df91e4628a86e4833700f40cd47858a26154c26e477f8aa20eb426e477d80ee1e1442387468d3f17fc323462b8d7a1c821e2c18b0b8e430a171c18b078a0b7428285c705c50f160c581c1070f1acc83943018af615fc843428d8afe15cc02b81c28503166c31441b7843a189a08ac2c10b6e423a003c2811b16436c08a83010ef2211c3c280071ade0e1c6d84007822a06dc003818f020e353c0c08213042a007404d857b0bfe0a3483b8d2f1b5a0aec6b0824f00a206ba1c3c1b7072604546c590db06021df442188270ef2211c3c881071a9e06041c390d30ce236bc6d6869b0be20f1405f8d611a5e0b7c34f814c870f346404b81b7072604546c590db06021df44218757020e353c01a800721c90d0604f854085cb063c8644115836e20f46bf81071a9e072c0ec8d61022a36a2170d0b70ef90a2e28b8504836f3664003883d1afe063c0838cb7051606dc1008d8b070e436c1708ba7119e0c7c6b7821504262e0c8678015001a026c1b082e520b22b3a170c2810392063c86d83010efa210c3e4883d1afe0e1c00382e11b561d048518d6e85c30a040e490db06021df442187c905c235bc18f834085c309a40db8da9000e063c10a82130bfe026c6d68d2f0ca609445c3417d871205740be41b7839207ac6b08d8b031e001c315883d1afe0b0414081071a9e060486d83010ef2211c3c281b7036235bc2db8dad0bfe0852145cd99051620f46bf81071a9e07646d48007196a32dc1708dab0cea166c3bf47938aaa10fa3bfc627090215ec2fb85f50aaa42242a0476f8af6189a145c1071a9e0a2c6b78da70edd0a2e0c78007050220f4509904d02060a2c2bd82148edf0a040038b248edb1ac437342e1820e353c2c98281000e20f46bf818f030207240e58d610b7e045c69782e10eda35bc2f78099048a08343ca88430efa1e923b6c213002a070a170c1071a9e08bc68c4281907a35fc083876f1a9d04560c782df0b7e07ac0e041138be608f205fc5f1049202641064007831e0b846b080bf00ba04540038d6f043a20f46bf81071a9e362c15183010efa210c3e48113038e0b7c6cc83872145044e02e8281022a20f46bf81071a9e0a8c180877f10561db42ba81bb022619a60c7828c8503045441e8d7f020e353c15183010ef2211c3c8818f038606fc2e182df2195045e2df81eb20dd045641e8d7f031e041c6a781c903b230440e140bf85c2358408a80071ade34bc05f8245049236646d685c3022e097c87340bf800e35bc04c82e11ac2045410e883d1afe063c0838d4f0302362c151866905020b7c1808779108e1e443ae820d0bde17c46d58dad0cce170c3248117038e112412d804b017e05641bd4301820e353c0c08300850308740838d4f03020a02334c83d1afe041c6a78d8b05c235840038d6f043a06040e481d91b5216fc08b82819b320c7c10482810f210b860038d6f043a20f46bf81071a9e072c33482e11a5e157c3b7c2a9055634f46d7869b8d16431a2afc0510482060434d81b30abe15940cc90eb0ac51a6e0c087850f0e211c42487790f2606642b085628cd3041c6a781cb043a06046cc82c11b160a8c0db88470ef20c0640f819685c3001c6b7869b05c20c046d68db1071719c438c8730860320f46bf81071a9e072c10e81810be2090c2db87b903610b8634d81ab022a20f408382bb1b621dbc1808dad0cd219c438c82010c9603241704301907a35fc0038d6f04860c04521838b1b150c0641e8d7f05fe0c045e9476f8d36) (ReplayFast.packedGroup 6 0xf02827c7f705222162823c0b301ed2f0620c8462977b163c6f04acf945a05c45678143178243bc5de50458276233c405855ca087050c7ecc553029d35e60928108978328b46bc8bc10a9214442ae880920d243a42674d79a1fa28b239fc5fb0c91159e39f856698231af4390485b8b3e0f02427c04920e1212620b844e908f011c1e048458c6a0da438748438bce103241cc6ed141d20d60048756905b1ad4373482b87961022411c0590a090ee61dc880e902b049c01348118d5630422ecc7290bb1201617d905490070acc87b48018aae434a0cdc59903351d060c587408fff06343a045638306158a3ebc1d520851d660c68758835f060c0d74283830e0a0a0d9c183036506c60c181b0841b06141064209830a0822105c185041508460c28210874f0e641d343a987320ea21d2c39907490eae1cc83aa833306040cc419f8302067a267c4b9099d132e25c84ca833b06040ce41978302065a3e3c7d70f8d1ebe3eb87ae89df20442774009908600223a5c8430e951f6e42487da8ef721243bd47e7906a1f9a3cec8350f3903f642280fc8f5721143d54687909e1a1a292c84f0a491f9642787e48f53213c3d4479b909e1e6a3e0c85b0f811e7e42d879e8f9b1f3441647e18f9a208a3e5c7cd0fc11d8e40287628e9f20143a747bd90561f2a3b3c82b0f791cce42387328ebb211c3ae468790721a1a2b3c8150acd1496401852489df200427747398ffe13ba07ec76701f9002639c80089a9f16d40dac18303692f0e10a857b0426007486244db8a26154426d4785897e1e125ddc03b215d02fe0c280be977306348764bb7831641ba5d3c55b208d2e862ad90609707063484047f18aae1fc2326c18d0c990ef61cd83bc87870e6c1e1469189861a42466c18d20b904262628108834b06240d241c5831607120e3c18b038d084e0c682128387062c0e141c1831607020dfc18b037d137625f84dc88470e7c21143bf87360efa1e0c39b078111962ab84648437063410d4215831a085210bc18d042d119e2ab846688c7155c23144698aae11a2235c55708d51c9e2ac87268e3f156438f47238ab21c8a42cc1071a9d1fde0038d78850f063c14347e3831e41120b5c55b02d505962ad816482cf156c0b347218ab21c82392c5590e491ec635b90b6822f062c08b4219831a0862220c23508811dc61d8843e87cf0f9c1388a2d02e22b3c0bb899101221fdc2ad9047028628b404887710f6236b45db80710fc51ec62ad90470122233435a86b3174207147a081ad17051dc60a1855b0a221ca45e08bc30a921bb43b88ba10256413c830834501922e0c5dd86390e1a216442d88070aba11dc5d38bb68ee31ca45e18bc10a92050c28881210f62216c3b888070aba41645db8071090644325d3d10102a52e3e085814e8fef0c245c747e39b0a023401f804321f644248618fd882db156c0b647738ab6413a1f3ca2d02e205dc567899122162ef43fb8bb707ce120c5dc83e98aaa41321f3c091145a0be45e085490286442c5de83e7177e01c4288855d101621143f18ba7094612a45dd8bb907920e8c1f243e780e2144424785cf0d12202c42287e30ee60fa41f383a309d644365dc813b02164422885c55320991fde5168177132205c456787f709562e9c82cd10120992e9e5e09059171e2e9c19a9004a0b32f043688b8f174e1a6419a90028f631ec409086ab18222e0a3fbc4b9145a05c4567817713222f042a48511177e41cc2ae8809109e1fdc5c7869920b144262aa814ea1cb12243059032a0e711f48729072a20f1064221510582e22b3a881c5e30dc105a62ad8168a1ff156487f51018a5615548518bb908e22eea87fc12b06f2413a87ec111171d43ee2a9811b029d43e62ab83cb0a0943de15682b51dd936be2ad8daea1eb0fcc28250f38ffa2152875c5a10bd143a634c8b8e818b03040628026a1cf21143f147c38de20d7c355870a8f771eec3e150a38ab60f2c25090a2a1cb03245dd462b8ab60de431544cd897213323d0c8350f42095a86dc6b10dc9430e5dc83a3177941ce244848f08fa2ee45db906317751cfe00488050e7d369e0ee8d568ffb20443fe47e990b61fa26b0c18d21d130461b48b38970f36a441744db897e136a3bfc4bf0efd20ce41a8832967306b41654b37893e0fea59ac8350f410bbe65b87d085db0bb428182ee96670cd437e4b3188be034a597c52f0a4e41ca596c84f0f852ca63768da6964f216c3d84b238d6e1aec2c244df897e137a558c8610fdf20d43f74a0f86da41fa048cd6101222c9c6088971828641da048cb8701222ac2344c50f091e1572048c6891ac22cdc2a4809116721bb43978b351646216442d8807141e14440bb855d12e211f4247848916622cb459780c920c51ed62df85e88d5341b40a946899822283c344817712e11a266b08a0f0a22024459c814320ee2c9c355855b0f6a1a2435486e509ee145428b9061209e2ccc5968b2901920d142a286f116621c2c23b8b248d53283c288855b0d121ed437185030d52418442c80c910b62cc44038b370a92157423e84772185434e251846896471aac591870a8d53024459c86a90d6a2c9c59486f106be1c2a865c47d1b571c2c592cdab0ab91ed66b08315164e024459c87b516470da459147b581222ce46b08315141e2cdc3768b2702421aac59282f90e16))) (q (q (ReplayFast.packedGroup 6 0x8c467252358ab219fc39852338ab219dc39852318b1602fa917d213033d48b62f7820ca45705cc58a4bff8c662ffa652c639194948a62e181c0a44f01740df522586da31b2911c5ed0c2948162ac855b22aa2b9c9028be6a0b7113482d522180ae070a90fc057037d48762df81c2a437036c0268072956f2adc562836716b92ade1b68369156d48661eb84aca42f438490352158a1e3212909d161014d484685280a6a41f013c8ff520d8b86070a905c245013208320dac04f036948262d985d4a40f014412791fea40b0d745f85203967a2d1c1b28ab2a40304dc03951ff8b6e06ca8aac5590ab645528fec651239947ee30e8584a3f301442da81b2a3ef026c32651f58baa1f843c751f3a3e627d40bb8956a3e705c40b9893aa3e32ae40b88a16a3df170c5db51ed806a065a163c2a505523c22162c2c709da0b128f5c517011947a601b83a7102602a28f3c02f1bc14796031805d08c9478e2c991dd212618528f0c5b30b1e46248ee51df8be6170c332845f0c91477601a8de0a3b70fe427051d980ee475e3e58750a3ab18e438651d382e205d454351d18a061c7c39085c305d2071a64ccc99192e11dc64d51cf891211f42478c94993311c42418c98a39b17cc31251cb80aa37e2833c0cb20cd47261ff859f00860f0a8e3c59b0b461b828e2c50f08ee15728e1c50f238315242ae507f8de241fa8dfc12b06e605aa8dec47d0c661fbc38484e509d21574880844e8fdf218443187ef0bbe113c271855c9e77143c2478daa9d97010c2cf83ff078136060b989fc9ac706b41b48f369aa3358c7798ecb03a235426b1cd810396075c6b14d819b02073479d51b390662032768c3db192d37e601f808c9bb337647688f65045637e2768c21f0442382a6ecced11dca08946ec4edd9dba3c041108e149dbb089410f8de29db33dfc700822b1db138167028edd1bfa088c6ee4edd845246ca702ce191e0a08847c14de79bce08941158edc9bcf381410f8de6a37708a47ff51b9a37246ec7c782251c4946ee11382311bfd46e67f68f7b04523842560ca1f02e22b02497d1b9125e122449551b9891e120c49951b7918e232413c88caa36b387c1108f88a2ff45fc0bb817112c146ce1178ed4a3630d741ad8adca35f17fc10a51ad83e2425a8d5c5a7034546a68d4848b092a2a7a8d4c9510912252a8d3c7230e4a1aec85d51a58a8e15728d1c547091215728d0c0cd0196009a8cfc69309b54676022804909b9466e2bb857d0c9146662b58648a32f154c4074c37986e18343058b92986f30dc3078b9aa32b0a1c347868d0e41464e280812908ca464621080268eff144c3bf41578aa6046c0ab40c582ce03128c7d06d21dd0316062907582ce05ac0b4812920e946365918724829b053429781568dfb1bbc37e518b82ee26928c4c5d5230f1f843c15185828644228c1c6f11b55460627b8501081d45fe4ff81731289059e0a4812502cd448e89183a69af305246bc483d828605423d6c4cf0f5a20f28beca6f04f229f28bdc5d522f301dc8bbc74f104145d622f84b2a0df04a48374ca3994618dc60248bd89ea13dc45e50d38a5e14b41bb90d322e70ddc39051718dde182c37f516f84f20d7419a8faaa2db05140a8516b941625b60bb896ca2d30d6c1028f92a2cf1bd4393516582ee26c28b1c4cf0f5a0ae27b3c2791ecd45868488756a2bf184437f515d8f5a1e127b3c35b040a3d9a8adc0ff025d134e00584d2a2b301148abc5ab088d45568a89153a2a60db41b18afaa2a72b7c1b28bdca2a345341af836b15c1453e31a9026a29b0d9c1ad83691611452e5eb8c1d040a2e628a4c00d003a0472592c047211916f6595885f0f851006592870e87e310041f885048b7716f42dd8504a28f1514267483d866620f285fc173068705c44a042e183320b841a14fc19f82451c85f8fb4a28f0a6c14f8f0a9f833c947e09014a28b05dc4f8514382e229728a0c103023913361d184cca1e743cc3d2513f82e22bda7e0c2971f8121962aa81528f6f1edc43247ad8ffa1eb23c2c33510790ed61da811b0f0944f618a86b51b5944ee28b85e308111f9e28587e6a27318d438751378136009a89ac5ff042d42e62fc90b88e171bc41b1870aa2670e7c2a05131874210fa6d6c72f1b5944be3218462a25b1a64599512b8b7242ea893c3150e421c9489386e90dea1bcc2dc859d0b0941fe1b1907ea25342ec38f51278e56436a599c6ef166544962f386e8a2471f2c3c151218bca1b8a88fc5a5078144760a580cb02c9446e19487c78f8e215a88cc3cb08c5445e25484428d231abc34851158a7a110a889c3c9109141c62a28509090641c2888c0c7004d443e358871ea21b1aac83051058b5a4232880c7ef101943f62388848945b17cc314499186f2059a1f3c3e7132205dc516413b82420bfc09d50f7a1e61bea876c1210d5613bc4318708a1d320cc32e50d38a06059a861c54d02221a6426750b78d6a1ba2857c6bd06f21c9a840c6ed0e1117ee28f870888c3181c32e44238bf611842115073879611925dfc41d087d205602183be8ff704b440a43e787ce09ac3fd4acfa0d6132a3fdca2d159e2efc83991048fcf0e8c266842f0fce1fea558c45515621c32838c3a3099a41a4404855c8e8b1d1441b506f824a009a830c6ed0e154176305865ca0b3172c37350558b52) (ReplayFast.packedGroup 6 0xc0c408530788324a12982c5e308194af623892bca607036c6d0530189ee0bda621c361188544ce2609132a5ff152437f52fd939e11fc64152fb892211dc4e94c6b866631aa3d2c5490f494be620c8466a5ef294419d8a6ea5b31ee437f4fe58dde183496c4f799fa23f941138f78a5eb401437c9032a5e713fc03251d9a3b20e9a978c7db1035118620c849925d6110c3188460a5d7106424c9118a56714ec22184a50a7e14ec9758154a25f1af41ba8724a1cf128c897505fa56610fa3f6d05f02bd1c3e2a3870e87cb1fb487383e48cb7172c32d46b78d6e1c82977c5a521194bb60b88a80919b233484152eb888a0c9e0238326a59b06e4032435186a24b32974c7cd0f1d43f63f490fca5cf011484b52e5831e062c17b52e3a366197a970c04525110f961e4846f07c92ce6091836716711d162d285a3101d11e623c83c9016e18dc3a251318b4a189a5fac36117e931ee0b88a8298e315cc3134c6f98de123c23b8c7a98df31bc23e8c708ffb177c3fe855d099611b489852df8a7a054a96ec57f0c4d4b6e40b8444a5b30cdc37f52b58a9a4ad296bc4a7075a10fa39bc05f0e6d499e86b9266a5ab00bc0ce52d38952083a968d0a70c294b3e2b78026a59b0d545ee52cb8832127422152c98b1e067a963c599033d4b1602e80cea22711bc88952c3875a144c86b808108154ab61da92ad24c94b0631084428e8b197c3a2845488b7116c282442f8a9e1bfc28f842e882711c420945258b4a0ef2177c2ef0719105620a85248fa71e243ab479d8f3a1f4a168c2d10a094afe2b48648a57b13a442450d7873a435a95dc7550e914ae635e871ea56f011c88f52b582222102636c6ed0dde31b2841d0830425457e2a7915e8efb1f5c027877ca56714f40aa47c78dde153c3e352b18c9a0284957c1470a814ab63fd8eb0a5573f3c1578ef8a237446c599529b8ad24a6a92fc5810afa0e7c92f52558aee0e742be839f24a94aa611b84808d730bd417686b9218944160249104a54f0efc023814ca54b17e410d52a3808a4272888c04522214a860df81c100c20e1a050c0a104353ac61e7861a9a7f34fc75846bb8d76214a42dc3f710b54a7e7b5917ea53b16942fb8624a53715cc3125299808a047294bc6f920714a561e78083081d4a4e02980869a7f04cc09b8d3ea52308ec240412785da0bd409390c4a51f15b42bd86249d633ac40988d828e1f105c23886390fde1c3a946c17712bd4a2e23891a4a223169c22340c381864442944c5ab21394a1e8628fc0a50b0f4c23552838aa61502940c17712b91f1e8af8337040a1f1a8afc6ef22bd49fe0bb896e8f8f1f1c195527d82ee256a8afc33722bd49ee93d895f02e2250a93dc17302ee27f293cc0c9174126f60bb89bca4ef1bb46d552758b4a2c92939c1e924e3015c0454acf89060e8c567855ca4df119c23583cb096d49b68e691670c4949ae24189e0a4d30814195526781021042932c1190236009a931c60f0c2231f27dcc14702a53dae7b58f8f1f720c847f64f6ba4c63e0c18e8f6aa4c70c8c18f8faea4c30e742608504a40b275486189a8a3c70f4c25644219b42408c0ed8f128147051c21080a291733e747df8321200901f642e8b2d065101ee03d800100f922de45b88b9004d473e2509072899b152c266517182ea05ec49c5153845e478a8a8c54f22e1445e04d82129def17e477b4c99a39e3262422c6ab10890b1e0928164855b0ab41634687a2a61c0c8a844bd8aaa445a07ec4bd01f912ee25d8686a3a3151490243278b520c9a8d6c06123a1456e02a915aa0cf10848335197808246b25dfc555177d26460958990a1871434861419b8302066a3a0c2370e81464611b87fe9fc711a423383d323213c86344848f101a1aee41986608d6f1aec35b90bb0c7a1c8a30dc4bf0c35113e23b83c9089d108e2a0809d084524de3588504926b0cc48b848d59e42235415382b11de923567e5900f05563c12468c8d111aa24d430789369e433f8c79082a3201d24ce1cd839f0aaa12a421f48418d32210426748d38a2a465a468c8d10c16184446948d19266183446852598aaa496292fc6f70a8143a68748860a4bb3b742be856f04c2189a92dc6f10dda243292cc39b073e111292bc4a7087d4956323846aa4a707c40d24edd82e205cc4354ed99dba3b62498c1911c0a08b46f3492d926211c4241892c926324c423b892aa4a3128c927c39f073a44ba89dc39b073a44ea7e6c17111653bde11b86289dcf3b9c9278ef7052e3f32927c291051e3c1a773cee71f4a0a8c7d8524d8e52443a923d1cd0c4a17d438f52058a12157287bc54d21ee133a82ec48d20b9148e24f882a864f13641e14325864e148c1925155813644d2675c17102e624f2672c17712b133860b88a38989705cc4a34a8582e22a12580c5590ab645549028b01229a0d846254cd98b7e077c2d081a50016070a580c5590ab648148a691551601333658a81711515330e1098215001a491a65ccabb02e22862657cce51992330c1168ccc8faf060c3eb4cad995e336467081d5195932be6758caf039e32e2675c1cd03b633aa925c057010d174e8c385d2a49305e44fa52478ad60692922c17913ed490e2df81c0a48316840fc923f80820692672cce5045e08ac67b523d8f021d3c039523b80ee48e63a78780a46f15cc3144ce599be)) (q (ReplayFast.packedGroup 6 0x4e762968152a7370b54914539982e22b229cbc03f02394e560bc83e6a2e705ac0b485030a7e45ca9c9c1c1244e06fc2bb800b20e93cc61ad8f30a72310ac8a94641868e19029c7c17115b12b6e51d817115b53b462cd86630c4d0a562148ed085070a5414152f181721d8c3c645d1a5e21742314c5f30cce18a29c6c5b30baa206441d82430fad1d9632a85b7089a02f431d87cd0ec94e2e0c28099009a1cca8fac1d50b6a0f8401885911f4e1f5c30791f4a7131f842ea50d180764342929c055010d1ed60f587b4a1f31f2c3a88078850319d414050898082494a633d0c72112053a632c043223d318601584292641317e21480e913b931761eb80889827304c1634c55a0de1412558c6391561114e22991d08bf717ec2274c138fea1fa48894be38bce4e0a57fc3570e1d21062a6850b108129b657f8c5502f229b257fca6d137a05c457f49bd94da26f45f1932f14da14440a18865019243bc62e8c5f18c2151c2388c130aba3194404906921853166088931497c729b45f189bc988f145c87c4be382860ddc63383e921de318462e8c470de22f8c1a2935b18be41340a6852b0216428c8388c58a6b7151c238935aa70f0e4c7c447718a7a14bc2538770a70b0d8c31c86f10e214e0e28b8410a703117c325537f8aaa4b7c2224ac5a6fe0d841b18ac4a6ff2ae41b68b62942325cc0bb8a10a6fb4df41b1836d06d22ae44b88b58a6fb2d1c4c38b6302e60d6c562897116b90bb60c7818b05d94c862c69320a2e3039c05345bb8b6e17c4121917089fb20ec31780d50aca158a1f9c4fd09e6140427c85bb03fe0fcc2f4537b83fa17a273fc47b1cfe19cc73ece7d1d0139fe7458e7f07c234d273ecd2f07c239f27cacf9507c235ba6a6c0311a994d569aa8680a6f3404c7c482431ea14dde9bb8af706622baa9bbc32d06762c1a88dd161015d2bee2c5820c85df0bbc49a4adf86ba446a1a8c35126ee2bec1a48adea6ef0d1c1a78ae09027204c057537587c247a29b9c143116622c4836435186960d429b8c09501ba48ba9b7c42d23d148be1178593245d31c62b48c70a5ab165c96a536d97d22b8c1ae8bdea6d719fc13a5369a65a46bc38f53678a2a0f0a145c5e90d6a0a2a9b2d36520a23ff43298ffea6cb4004804865920194aae7e88f0b03963d4287bc50b21ed4a5e3369354a07b4a5c81e4e9783ae074476348039d2e200c9554ee385623b8a9b1c29b1df14d869b0829505563b929b0ceed053e3e8a9afc1f30d3918fe31f9118a6a719ac9aa50e1805e06d48708de0967300fc0fd89ed81de4a4a171d2a105b60b8a4eac593045e47724e3c7e91b522124274870893770bf459c49ad83d648723ddc7c922a11c2e1b192690f761c2a4b4c85d165a49a24a7c50f0906457c2dec7b923490b26164935313aa16f44b8896885930b244b485bd82e2253a164c9bb129e04844d682ff138e09e49af89ed06be1aac2de82c8a6bf050c9a989d50e564d76869815280fb09e403e87c299fb33f49508f56a4d31bbc19b9268a6b718e420b87ef23a94d66315853f13214d5e03181c2a6ab1764379924ca6a705e44a7511b8dde09e419a911a88a7114c403535186760bec1c6521782561dca85ed0bd0ac5482e35887249f671c643254f098b7e2eda774c5ef24153aae21383dd074d3aa610e8628838b13dc16d81c4878b15cc2f441c5878a071403085049d2b485c0ce42a185423ecc75482b1052e3aaa150ce951dd23c241508ee49dd30a641598ee89d2b3a5474c829b1d353aa67d98ea9053e3aea7d9c2b5055e0a747d94de7802a00340434dd79c0a379c11882271bad1a1632a922285071a14141534180624d0403b534f813202fc05e87630f2d4d362c7819ca587072c0ce5171836600141064bbf8a7e05b21dac4a7076a1dfc1d68bbf02324b0c9324b8fa0d22e3a775c94102f62952625d17118962802756d34d1d5a3a7414c8eea9d5b0abc14b8eaca69b3c2c75e829d1f694d2e6ca83e11ff54d2628b84b6a68f107c2355345885a454a9a1c33526294d0691c819aa67f026c10d533da3ae0e9a99dc021003e00548c75339835a3d5a99bc8550bbe4742967c189259e427299ac041034d1e8643081ad0f414b063458286971f2e3c163449b8aaa106424d92c09f9f013401580db00ed3e9e2c687d7074e1f6c3c34ef99df23ba47d982a31f4d3be677c8f0905223f3a77cc28f052e3be2899c55b028644ca229c7e91b52114a893c3750d7a1cac28a9126a66706b412b52bd9b521fa431c92bd0e114cc600a81c2a65f050c0b4532d8c020852261c4bf09861a9a995c6bd0e4d114e22a845309d217ea994c6bd0436180438f53278a020592992c369035a3d5298fc2d5263d4c8e0158589085a4c861f083a6a63f07840df531d8a2a134a759c285050e005c2ba81c69d2f3abc75982b11d2d4a760ba83e6a28f015c0f481c2970b05cc4c445e181922e122edc5e10bb642ea867c5491fc90ee635285150771180e2849146899b10cc94e42c78a1613320a4c149058d028630180a085cb0b7c17290cf0435463e0ab918ea32704948c949358a9e24d2898d131087d4c6e20d8604a63307ac13b504fa09e35fa98bc5ab0d4d3c862e78f20a62b15242848840a6270094009811ca533040c94c53118b461a9a987c6ed0dfd4c3626284c30cd14c2e1e88464a613) (ReplayFast.packedGroup 6 0x156c26087ea90e30df43b9464f8de204ac526851712260f2423b877317420d140598ab111cd096628680b702e2225205bc0b70c9e0964455897111b9096605b825910e20d7c35585110de2226c13688e921962e242a488f490af4964499925c8c9f05c412cc889016f1c0c44d857d0aee18e4327887310ae02dc45480b304b20c5452742598c720d8c2c080250cd2223c355938510c22cd443a857d0042086c12c8f6d035a0afc44183191eed22a62be80210436160401291bf0cd2223c43a8f6d04f2223205bc5770afa193c010821b1136006c44080d7016e398443ac20504c2221a42bc7030aee15f43278021113618e41b1801b10ea035c42b857d0042086c2bb801b038e0e0c73c8f5504823e4242bc6390afa008410d831510ae04cc7328f77048222d479f48578c7221d42be80210436215c7538e45040a02dc13088a890af21d498983630de20e6c0b888570a92234c8ea88ad0d262e9442e487592e2230c090887491870d8c37888750d564e1442f88631656177c83293090a22156c38184c1028623d492f85490aaa0e6c1ce935b238a36ac49588c308da145c2f3840890eb0d8c378935b07d223fa439cedd10de25c44358363113621d4355938510be2cac8328872926324c46eb48b79df222dc7719360916f3be4153936091431cac905485780260094010801b116d1fae2aa925e86a71a641a9450d8a1a05e43d7c175110114360bc889b1146156c286888f025629345f28517113a225c23b8a47111914362a4850d113a1ebc4048cb7225a22323d7d1c523a2225c236847d22762282286c39b0a2a234c2a9869309ba22340859087100a11463d7885687cb105c1e4846f07460f94318924d0a5a2e3c3f584510492093c79443e587461434609911302620f925f5c4ab22752f9628a86b524c122d62bb801b1169226e44d8bdda62605325edc1f92669293e2bb801b0d6a04ac1b982f5116b099c0e1489b9136154c0b8904d1169293635a855b025649823e6c5370a621412309c5ed0b26184c84991e68f331f343cc47658bda1d92524c76b211d236e15592d480f703b41f1807a8f5b08d484441f583ea4a223d2c4810be6189c2b485a521321922088c11106e60ddc1a287a517a22f6c5e787ad14791e963d2837306ee0d1446d8a6d17da30245c48a4a91b704441b988db17ba2662523c549266e44b246dca4d02220ddc1a288db0a92293c520893f0de244343558335092a217479d8dab196e1424599915114921a4c52348db82222f940888377068a2e2446d4be78d5649da5f2c1771335291e52384db1489293608889a102ee29325f0c23b26bd268e94486e08f4b1e9452681110f4a05dc4d047a582220dcc1bb83450f4a26644d1899b0f5a24fa3d2c7a502ee29025d9c6990c051e965d9872f06e60d145ee910d02ee217465b8be10f4a1a4c51e82790d323ed452486a109bd2f8619a8a3c97bb05dc51f4bcda4824aaa5d9c37702ee293a5d2ccb71665236e0bb89a28f5b2e243a1c177132d04463a1826704c204423a1c373147e14441bb8be717ba1bc446e88db179e1d0c19a92b517c21ea65d3918e8e870dcc5f24183830616dc3a1411182860d1416587ad174a1aac5d990fb17de29345ec8b4518060ccc13c82ff20ca064c08887a9056d2ece3d68bef212e1eb40a182cb21de2ecc5268bd9168a300c199819302223a625d9c14321de425c3d682bb05964524350821317b209e46ec4ba586ee302a3d6c14306ee0d14165886521de2e943d68bf0974b1aac830885d20d22e945208beb21862f425d2c6ab20c2217465b915f148e2e245ea47ad980a293c5ed854d0a1a044434c82ff0f592e762848daa918b231475781371a71231609981311af90b2e16588c517171cac24348c5918a4ea45c548c5944a2e2c5c08b8916f90b2e462809105760b2c9c98ba5176606b45ce83951e6d2ece5d2835b06d21cac5da4ba581220b2c15d88c5272606b47ab835b06d22ed4243d0d320990b2e048834506ee121c1658b9d86060bf4513448794562ed409093091656217c8868a3885970ddc1658a39012206b415d8ba50576121c5ce4ba5974e06fa165c345012206b435587c310be2cac16282cb04f2048451348d7835a3ccc79683211ea1231604882bb11ae23140d68ba491af1cac46b88850242232c3e1885f16564c244624ba58316063c8db8f3288a711f4319845297370d7c5c4c6ab17361f0a387c3690e1d2b6635a85e5062e1ba22edc3750d7a0c5439585db0e4128e65c48ba51472338456c817912e20f9a5c4ca3917124e3a5cdc7b720c92e2651c817907ce2e249d88bcd06ee059c5cd8bb305760d6c14282790e563eea9d8cb8914721aac1b48bb30f86217c5958b9b20cb048413c906490b7011c42d4835906a029a26fc51509bd4afe2f992bf145946768ce9156a75f1ad42824257835a0da431c80b504ad4eb609093088f67042c0a647a98f521eca9d5cb2720ad4ea61b4835f17014e9e04a91708d7f15d435f90c5a18a0bc2675c171146933966758ce513ed4e960b88a36a64300c499053a386ee0e5a9d0c01b004a04bc930515d8d32044486182ff22b94e6628a86e88bb71ac428b85db0dd144ae74b8d5c9e9f1ac4905912b0e413a7e9cc8a26890f09e419a8f2f050e1a84243868b1d3e3b1c15a8f4e9e6306b4798539f8a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc35e8127225e170c0e18017025a431274dc2ad218e22da73ccf89047e3d4237acff11cf23ed231ec6f30dea18f48c64e7f86ba0d845e74e7986463e226ebc60b1f5d16f624485bd22a133866708d5c8d4b14546eb86a50dc1399696c855c9caf0d6c7d54e4585fe1e1240fc279103d1ee63dc86fa9baf167c2ce880e9a9b003c0454d3986920d3c6064ce199c23d220d3c045034d34be898848099c3076c76346bb8c161aec49a4c5f85f60cc413c8fa298272d1c1b58ab298134b440584c0583c24e6a601c7670f1513c625f84f909e24bbc292804308212fb633291cc97cb165c0cf4bbfa14a45c25d2d2110f2d2e3e0fb81a6971307bc0f986e6959f010c9774a4f8b1e073c2da85d4949b0f5c04748ad87c222b24f5c667138f17cc32449bd826e22aa499c5390a52053a497c179144d24b629c852902a51fce0e6802f055204d491e92c2892f0e9c3f984969257155422149298eaa02a23b2c0df0ec924962db92070c774ba431d4921889a2476903878d0ec602f248bc5b3005e076c1f1890fa3123782486c67f096d24262b4856b0c8d241e2488495192d241625f92829207006c01080ce91ff13fc38e8462884f109c717902b085640b247ec3dd18bd23e67ef9005054e40da213c427206610a471f4427884e10b471b48f58136033a401c37b25720dfa156c80311ea0ab474c82ab1d7522de45b93611df122de9b188b68227191c34f811291eb200c15682a3054e3a6a477c3d7223d1da62f882430ed123a635a86b10701239e2f88243012e1da690787690419238e01580e900ed1d9602887648e4b07a43924765849e02543b248dd85be3aca46dc3e10751230e3399174838b140c0e248bb84924d3a45ac35126d922ce01a922e915f00d49b848ad80623e9a3f5c03d0fd522ae015921a91530ddc8b948a58d7a4da21dac5911d55096612c83b489bb151c26e48778b3221da44ec2392171226e0eb88da913317cc768463f80ce353220fc41f0c7d225e2ca90d09123495405b41f5808207d21dcc5510771223e92780b6911b494405b4889976e15cc5dc47fd8a121ff213fc2ed04fd1f9e2ff92b08a97152c3f348838a9a44b243ec55125ad21de01e83aa90eb26bc0bb8a5c90af197c8d991d083db16fc0f6922090934e6435347ef8aaa154c84647eb8b32448c0cd472580ae4832384c70922c22752384c0350856037c05546b99de60754762468388e227aa315c57b0ad61a9a0a5d1170426052c0b445fb8b26479a260c6831425105e09586b887cb13fc9c143c9a05e40cc329903486a7130492f42b98a9a0cec1a940b787ca17ec1e480b7121e105c48183770e560ae4905441782f222421e4c89b07920f9431580b7082e1c2431c88e28e131c0457f88e2882f226c05b847112061c2492d84168e1318cc13689088e0311c42a384e509d2157488088488c5702dc48345fb816e22bc0b88890882f151c20b87ef138e1c2440384e50ab9147628b840e88ab151c20b86ed2379113e35585fa87930f241f2c0b710ee05dc44843c9926602dc1e4825912090f2644d80b7121211f4315889107ca243c1e487e9100e470c48643c987921c0423e851108aa113c059851f0a3a43b447c91bf10ae22ba380c63711c518ae05b889102f2240a2fdc6330bf517960bd886a8a1b24cc44c4451825605aa097c3790c5604ac5df40b78a1a02dc380889b016e11fc06c839b002615f4010857700361fac0448875112e04bc441806f043603440e18889016a34bc6948d27096a090c33e8e7e825f21d409780b701b2006c3f5889b08fe11442be80210aee086c4448725016a071c2f2487582ee02da392c3190d621604012837521891796010801b01a215f42bb8269096a192472e8e5704863a12097c4510fd61ac43958725025e13dc374857d0aee21d42f2864890eb15dc2b7866d0bd104be05b801b08a21ac42ac8581098200942bb831506320714334812f06ee05dc441888f111a09e479888888fd7114439586b10ab2145c93087eb0e4b009400d912f0e4a0ddc09747eb88a21ac42ac851724c202dc06c87eb233521ce28b831922491fae28b839b00260e746d685e30632494c207470182ee2252327c971137913762848ace88a3226c05b857d0b02114437b80d908fe3b740bb888d1102291c89985531139114605b817711450ae62be857704da192205bc2b9016e114443e886b0042006c0b8886f06ee03449974451857202dc22888a5002600940a690f102e2050c45d445184c20f94136857d0ade18b4358872b0ab215dc32488d1225e1c941bb93a10a2e24bc256903287cb24cc8cd872b221e14fc43242b9816e1434009801b112a21ec49482b902e24dcc43242b98a1a22547e6850d124a245c2a3889b0c9e244c44a857d004215dc00d90ff028623f43f588e70436071c15c861104ca0f9a15cc91707360ae41f2891c85731bbc1cd851511a6154c26e88ef0d26042c19a827905fe0ae422887008fd7143447e80250b0219a449289171136244c23b857d0ade248431284ad0c163ef413c88ee8c9f143444a851111362fac490847d124a15242ae8809196e096448b9151066a23ba12cc39b073e155492b40b78a1a226c37880b7112a21ec28882591166193c47e86ab06be22cc381889b0026006c9b987eb122e151c865892117d624b42a38daa8fd7) (ReplayFast.packedGroup 6 0x153c9874fe3814242c27eacfd11e164aac0eb87251b291dbe2b6876e9f7b383477682211ee13e167068eed045e3f2a649c7c9221932461b4910c991f323c5558611153d323e306860f15412d9678282911f5d26ee4dd860d0c1e32424ddcc930c22323a4bdcc870746323a038cf071c3608847c2406d8d5621143db89ba80d701ac4bd8071139d01ae036806b16c9204642f8b2b102130e631a86391871329e2728ca710953e9e5ed8d948847156c2114985816e03244c28890882702cc2094eb1897e3ac48f185048fe31fc43c04fa5885a40427d1c357069a2b827b1d1ad0401398e7318fa504923d8a75fc7291d7d3ad63108eb49eef0734870407d8de201f27b6ca1b1fc53cfe2c48f3e91b7163446d4709812a1c22461c0f31185399632b8e64838b13ec0e24f2d805e3cb279dc42d1e750ed601883b499ff017498f441f893e107a598c0f3166133f667f8cfc8ffb15143fe4f1b83aa4e3275fca1b26a93ad629692b280fb0d7c03e4ea183164e4a732c24920b52496226824f1249395e22e850497f30e741cf8bf89bcf117c80f4ca5994a301a6d1c67320092bfe321924c85e31ad428a84bf1b460bc2380c6390e022bfa3a2c4bf0e8a1efa6d1c2f7062e0b8a618c47d1861356e23280b69803182c6004d37981a2f440d68b4a99531dac3134ca79b5241822f1c53902d9148e2f185170a45328e282838726ad328682c8660993f166c3da43298a3e0ca264ec62323f5323610b800d0349312e5ab809090d705e443548058aea312a161cfa31e6a0b0c7e147a784f220148b187a709ce13949d54c7581ea083a62dc4771529312e2bd864898670f8c50f4c0189121972426c7d10c0e21325fec7c920fd18ce6008633194218d45fe4c01994632a2319c6390c6630022bcc5790afe1922609c6b1238e491a387c6ab0e1d1fb693784b28d6f04fc37883650fd918f631e86b69823152437783351cc9049e18a872b06ea099c0934c0b8a5a14ec21f4bf988d602da5f3c6b10e4d2c660b98a06953b2f9c54e8bf9193e31d46088b1912e2302c62d4bff86ca04fc3788bfe97cf2f9c64648f991f240147ef82a3054a3c649708ebe982305c454e4bf9953a2fe40b88b1897f32f9c646897118b62f9c64683770e56327463a8c33232a0cd413c8e5717f1302e5cd8c3297ff0cd403e4be782f22a725e7cbcf17ce3c0c1188de497cf08b41178e16979f38e478d822b200d2dee0e78d5a96c72d8c653863718152d8e31a8bfe96bb063c0c482a096b3073c79a4b579b2a3c2c0ed900a969f387c80882291f112d2601f80f6967708a46c14ab995720c1c17d8a1495732d6c17f8a18944709b40648a2304d619b43388ba109ee140c0958da2944703242518467100214f49934a1f809e16d48bd4985873e26122afc2a30abd286e1ce839f08c602da50bcacf081126161ce8985016d284650981711569261625184648267261409881331ad1261669b81371d41203e1099117013e05920d4c215042615ac0d44663a33a203a30bc5f30cc6185a4bfc97917a20d7c5e7497986c60da460649778082425a4abc287050a15ec00e821692770dcc04847f18e9e22aa388c0531bce034235fc38724410dce12d826106e647ca20bc0cb0fe10dce4bf841702220ddc1b9826104c6096c1f4893b12ae25e451189850d7e0d1431a86f10d561c44430883320ba25da4bcc177142d25de5cd8a20927725e44c38977173624ea4bfc25b04c62d4c20b837716ae0dcc088826112ea18d45a586f1068a2d24355871110c220cc5aa905d07d22d3a4abc177143d1afe0bb8a1a898314f429792da890f2b0c5a2836d16f5105e130825b23e6096c13084c1082e059c0a1814d008a43c220bc6bf090e096c4ab872b158a105c4bf498582ee28524abc6bf090e0984131825b16b2260c5088b5d12ae05cc55c83351585260e7e18efd16760aac1548fef0d363ad24abc98312ae25e44c2813f10721bc419a885d1f863bf4596829106512d760b38417050a2cec5ae8979066a26125aec17714420cd450b4b598e56261c511c17714452d1e19a8fc296773f0c77e82911f551afe2438396824f049c608441782ce04ac0b584170d7e2eda390c6b10e412b16562920292ff25fc59d8b3d06be2d1a4bfc97f06c60d6c5ae497f96b20da45b1448792fe0e54130825b142247cc243937c92ff0c54609838f072a0984131825b07d24cbc7b68a11189625fc51191a90c6a407c8ba902692ff05dc4bb898512fe261c288854909122f9a5c3cb8720b93db66098395090d304e130825b23e52ade55b8c131675312e50f81771305310e29d871b08d51fb623184650c6202cc3f6871092c703140a190fa916b312c0bb89628e1308bc384435186a222d4621835b06ce2c0a621cc4315f9108e211816c9eab145c35887292205258e625817902e2258a078c05308be03c479b4f3f8ca6488a79dc591006e0e9a79bc09b01a13cc62d3823b211210dc7984f3392521d22798c23b062242540f984109e5b163c0ed8de09e53013c0e680769df317c4121820c9de715a491b4ee3812e073411087689da315642ab864a8efb00ac3be44c389861b82762c59f07da4d9c28245fd8bfa110a75dc555220d3ace28a85049d5f154488342d785ae1412755c5a103e617a273fc05b21652ba68d88e7f15d13a9e9148fd4824f)) (q (ReplayFast.packedGroup 6 0x448c3429005080a402c3ef821d232d1f7e79d87df105216444098f3f012a404c4618e708d0b1a1410e8229211249047c4856b20162ee47388b71812a2dc2342cf3b0fbe20a42c888130d0a025c04a90131f1239c44c9c23522a90e1e70f810d0756264c8088f0b0a4a0e1c10e82211f1217e45c182811ce2402c5b890050cf24aa25b8c0df0ba10e1e70f810d0756264c80885251e16166401b83d7102610a48028679080a100c80592a91f122dc480983871ce243145d280be870f33e467d805316ea07240ec81cf1fa23d445db81bf05b60e1a5bac5f119f233ec0cd8779107618bc2dd820d1ea2091c0f48bb7244e3fc4174838696e3230c3928e711ea2073c27e87790335204e01b8813074d264e785803707ae448c79d822f0fbe1f2c414875b016202bc04b80951f1239c44c980eb2009264e20280f120163cfc80943ab821a0eac4c98b710cf24a425b8c23b07424d7c20649938756365470f8037021a0f5c8088591085a3cec3ef87cb10421d6c3a88847043a08a47c484411ea24d7c80581d50b6a3f3c2ea8e710ca64554809497b808a0532423c0e701610eae6ca8e1f006e04341eb8f0b0b320eac808852507e6401433c89e107e314941f8900b1e5a2efc3c043f18cf2149467c8cfb0b363bdc7c48847014e1d5c84891e7039207340eb8f511fa216fc0e286cb07e1211e06c80db096639c422f811722050fce074842923d10eae7858d95006e10b479d822f0fd61f2c5ab81cd0eb63d449d381171ce107e62dc81f921d5001600288e2852b44bc244926a821b387c0868295075619d433c8525201640146328ffb0ba203640868e1f052a0eac33c9005225a19d480585250cce00dc2e883db0b1a037c23f83a71ce232543e58b83108e1d6c7c48f0b044202ba1d5c2950ca2043470f90110756401407a8673095e404c2f688471e160fcc7fd804320aa023c0fd9120908f07c4020808b00b2014c23588158a564b7a1f9ce1f268a072404743aba02211b489683ab01b209940778e71012a0fcc80586810e4a3d442e88ffb09c23c2c0e787088ba30f6c5ba43f38cda3b2c92090131ff63c2c01b8591045e0e921d5d12d20220eac80580eb13ba0f6c7fd84e11e16023c117825f13250eae896866d1d96404c7fd80370b2203ac1d2821d045e490478543a58162429c3424295821a387c1d29005193244b414a8907202244bc29280ef029a4a4401f8f0b223e3fec2cc91e907b6402c0ff859b0d860fcc23443a581ea12da14ac10d1c3e10ac483912f01de05347388095074a402c32c82951ff6138440a88470dd63c2c08c856d250e22ca1d2c42b120e44bc0778e71012a07fc7658ffb006e16448e58ba1015247a43ab848f0fba2ddc58d83ab02ea05744bd8ff104c20e3c0f68bcc821b387c6ca810d074a404433a86790a4a402c80283e301d22dc4132826b16ea3fec270911f1e16312c00685d096eb10a42c691e896e3365433c900501d219d480583e30cce404c32889dd08523fec270911f1e162d5c00691e1043a174611082131f110e963288d95074a401433e86730ba2404a42dc589085a4dd22e8d00b0b6616246ca85d11ff613847858b57045e174c2fd45d18b6616241f085d126450e96074842b074a2774132826b178a2dc411782291e163e242208f5103aa4d7c80543a5885603a4328802b07c60f748058ffb0cda13848098f0b0bda08bc2c98c08821b365470f885b021a402c1d29005096e03cc06c814d1ce201345ba92b71ff52dd69488d9507c2365478591012682278610e8480874b387c42d8525021a402c6ca89e1085241641d28ffa93c30f8c074802b192e02a432b8757202642443ee8c611ff613842d28f0b145a08747964525812e02548688f88821b3654015859b1dee1ed47c48f51012e013c0869005096e12b407980d9089239c412080bd0ebe1d549d3821d04423bcc7558f0a821b166c77b8f891b2a03a40868489090610a44f08ffb09c23c2c880822116ea09745e3410d9b2a03a42cd87b51ea2013c77b8f89012e061401580a90eae1d4c3ee874b021a3fec29283a582ae447a086cd9507320f741d28733074e01dc03a810d0b2a440475e90150476456242dcd951c3e404489880d92162401425680f308920534738885b19b210b47fd84e1254e1bac4238f0b023215b494388ae99b3402c04a8d95009a00ac05487570ea61f743a5875d264202ec7fd817109c22d5c455485b9b2a44c40798e71095a112466c842d10b63fea66cc0951b2a013406c802b01521d5c3a9874b0eba02ec0ba815d02e23fc44558a8304c20e3c7e881d703a23c2c66c8f50a163404421590b1201619641f18c96a163326423690112162087411782291e163e24755911704324c2a858c42b2262036401580b10eae42443ee83b51ff613842cf8f0b0f6a164c85891dca26312dc80280e9085644be4f2848f13b944b62158429202231947fd512581ba39c2891c42b085a4014889c3f91ff5440e8098ee31ea144066ca8f0b16ae07342cd87b51ea143ee1608d4ea1db0b3c7e05059885610a482c50e1a5ce0532868cb831ce1432e22f9078a18b39c406e8e1ea1734d2c8054fa59ff63e9470f50b38c024cfa858c1cd1ea101be4a38a8100de2862849c2211c3d421e3928f50a0c31a6480a505b940a281c1d18a02a0b340442928ffaa03f) (ReplayFast.packedGroup 6 0x387c01a9011045e07242dc866d084a41e44238e7120c6014404a85e9015e167c3ab810f1ff5211e83c84190d3e03bc02990cb013609dc06790d3088520960868181074a3d4470f85b90cda40444128f0b0b4207cc75588771f12211c0fccd9503f20ffc1074847821a1094027802b108e1d5c84d4877846a17fc646484787ae1f743a58f3b11c63fec1fb9004904b04340c08e1f0b7219b48088425045e00d44ea8781214a167405880af1f12025483c8e7108be3abc802820f01d247246ca410f807a043a3e9c02f23ce1e043a786848d5307f449d82768d0b013c1f9c0ed24010e960c085b90cda043467c8cfb03d648a40e1801500c60184145856b0b42192420c91e50c9a127411e8272830304342129013074a06044098d950d0a402c1f98f5103aa387c292802b0d5239c45c19379115a483c7fd8787086e1d5480280e901511aa601580db0fa50fce342900b074a06044098d950476043421281df212a387c7fd934b0a4a16348f483f301b2401433c82728d0b0e945f081819e1606048da8f0b0d0a0e940868d610d3b027c4324387a01604342128d9516ae036c35483e3269610dc80241819e16043421281812016163c34e8f89070e3d440e78e1f0ecb16748b091dc870f0e940cf8d95202617c4342810d084a07a404881d91fa2387c292859d0ea618bc05f820d1ce2091c1c39226833f04342128f2d033e1e0234ecf0b0302402c2c783a520262e0c73887411ea2073c90387870ef6477470f41819e160e94809810d084a06047c485f10d3a4de470f852515f6167234ed013021a109408b8e71017e1e5c0cfd0a50d3906061d286751e161a142fc908e821f1f7484881810732166443b8009033e131c07c810f272e3af2342c3a520260434212821d046e188470f8f890a4a17c42ce87570ea64244317820d017e4de41238e711fe2045c805858f1e5a47746ca81c903b203bc86c8fd0874b0e94342821d232e1d92342c3a5043a404c80888250d0a3e241148e1e90530f8c78d46859b2a043421284411ea24d7c80581d51c3e00ac3428e7101b602543e94825874a1d968088f0b0b2708bc70f43a5a02640440868425074a402c79f8825104e18bc3ee85930eca36544148f51108e3e2477c80971c3d211e0f887ad046a16ac2d690151ff62eec9738ebc905301040f884411f1202fc4f68e708ecb164c809810d084a3cfc41490a5104a20ec3b28f5103aa1f5c90393790d0a39c23b2c10d084a11047c48e1f012e00ac05745938b26404a34ece1f0b3b00d486a4593821a109479f882721223c2c41490a50ca617b42c98f51039e275470f45939e163cb46ca810d084a07a490f8e1f006a454c96480af03b202547e88e71059e2ce475643a5a0220e947d38e1f20260434212802b0b2607cc11a869c874b4044809810d084a3c2c70f8035074a164e7c48097015e1d4c31780bf245a39c408b9378874b04348099011074a365470f81ff03da3d442c98e710eca401407a8405011d164e0ff80ef00a63cdc975808e874b3c2c2c990131c3e16741d28f508b3b00bc0868425039a479c3c090a5108d0e96785802f0b2604342128cf919f6045c0f585bf1ce2070c92193a7012a036c03180610eae22cc1d29091200a275433e81d705163f442ce90ec8fa7481c3e980a8920f205c7fd47df843a425a0fcc40503f11aa601580951e663f3a341c02f24263cb2335c08b00a64492332c59126dd07e633581f88c53163c2da8a4f1032206c41d877b036600046f043f18cca28b21c3c2d51fe10b7616e8504852b0a542458906838b1a0c4f241138ca64822086c3871ff607142d281130fbe0e1c7fd81c50b4a387c785810d043a08844ef8f88821b0e1c7fd81131d96402c08683f9200a0714567855300860e6c2c78e1f006a14941408757212237840e78f510316015c3544281814e122c0574113870e3fec08981c50476213a089c3871ff60714089810c800b00ac852874f000a029a089cf0b1c3e365401585a507360f5c140811301d240141f883f70b1e402a140cf0b1b2a087411086291f12404c2fc8b831dee0a04738865120162d5c2c785b307573f3c8bb85d48227387c2928f0b0056029c3ab875321221d2c3178f2d2016044c73881171e523d42089c6751dee3e247858e1f1f9e02fc0e481cd03ae404c7a88fd10b7218a40c5939b1e9e044a0e2c3871ff604341eb8e1f202207141fc80431d96448c1d581f1102d1c2604b85ef1d7a185401990a88757402c80890050cb2387c78586cb1ea20eac73880ef03d24a4a365c1cf149e461c4ea43ab845e00d42c480df0e120e940e7908720250716808810d070e3fec70f81c507560fb610e884e87570e1c7fd8e1f021a07146ca83d7075640141fb900b0b120fb473888c32026194c3428f891e363d440ef88168d0b08d488b43ed870e3fec2d680491c3e00ac08683d7274e1d5c3a58fcf039242721d5c3871ff6387c08681c50b5a01246ca802b07ae03a421580b10eae1d2c84e81c903be238c0278f50838b3c2c1178d9500560f5c0e2900507ee402c5ab8f2d0f0242949d38e711186404c32991e0838b3c2c11785931b2a00ac67c8cfb01d210ac1d280b120261d5c8488de103922d5c0e68fd50b723d440e286cb07d90e1e1c383ab0d0a4044409c5a70fbf08ec8444685870e0eac08683d71c3e))) (q (q (ReplayFast.packedGroup 6 0x4b1404e84629d5f277c75742dd85b60b72054c42501513ca67838e4704923b52781ce5b0442391a756cead1a25236e01888da9de7147425644ff89e613fc8e34eb3812a1a0a619ceb301d630ca774d08b0e91265e164899b133224fc4d0915d132d041608282849d6738540738d8a9d5f3ff46c583e11fe53ab66b582211a913a5e7c082211e05356e2aa905e873b0e741cf8d5a80b300fc6fc91cb09a6005c02c88470a6643c24d1c041134539c611d91aa91ff118c47f83d12251399600880230239368e7818e1704423e0267ccefd1ef6088470845bb807e16ea4f9c17713e516fe2d0828ba48616fc90e8063051533862e19331226919ae2b4856b0cd6070a4d1d1eb13451e663cc8e6499b3140c9794c979efe46ec70a4c9587ae12da646d2070f1a26f63a789bc98cb03b47ff482380aa208a62ac00103651676027859c91c7238c6e380e11a25312e0e88fca959f0864325869f22aa2b3a619c0ed1a253026296909e980b14bc88a428b80c20a2a5e6c55525952f162d09084977f35ac5ddcd8f174b08a46894b778aaa2dd67dc864c96af254457dc17314112b3e2e0846495773d1c7bf824320010aae1559002949329248958f34949329240e68e971dd929266a481cb1af91a162b48684945b16b4024909d04be111a4f6c555120f4b7c2214827904e241c7e481cb1e05279600585690385277e4ef8ff507c636224efc3db07ba36324eac505132703fc08e4907920e209a49dc93b1e0635240ee8eec927724ec0eb81d91b1924ee7e481db1af924968048f81049239aa483c1d3039e3bb2471c0dd01ce34aa459c26904c64382424c84919c122667368dc7045e391a44bc22f1c2121de996871e8e474cb439148499092073c0ea8d4890b7163c0ed85d31e5921267818d8d039a3d22423c4bf1d65209e7a48ec703b23cd2412cfff1e0208bc70a400981f6002240ec4e11d5e0c423adc6a30f211d2e34c82c8842b087410a4741909e4dfa38dc55b18a91c468378ba08e131a3c143416da0de05b2361c17315751a1626981c28cd7005410b46498fba225a31dc317216d1496020924a81631fec17940ad815a000c05841f783ee149230ac4d323d516ee26980868b3b00ac03b4563813639fa292d2a3029907e60a2811c833f1b8c88786b10de621220cdc5ed1249060631785ba821f0f5c1e040cf81b2033a086c5b70c76483a04cc1810132043c409823b0b4e36549af900b021a07240ea81a51ea2002c906410d83020264087823b26be402c4098d95021a109470f8525005607e47a8804f033610dc80280e907c602a495d8076833704342128099021e08ec4098d9526be402c70f85251ff64d2c2c680e723d1043e0c08099021a1094785810f0392066c6ca87251ea2073c80586c307ae0ffc7fd819f007a16641d38f890f961d6c70f8387844216720cdcf0b0be6199c03381cd16ae44047a885b9022e418c324410f9e1602640c0810d084a043c6ca819f1f12387c01a82210b3a1d5c8488de10336163c7fd900b03fe0ffc361419fa3220262087cf0b03020264333810d084a019c017810f1ea2013c2b19005070e3e2470f82210b3a067c3ab900b0e96166c2dc88e307ae1a149bd8fd0870f02640c08237170639c470f8899070d158e0338f0b0132043421284371ff6387c2cc85631f1208842ce858ba2c2479a2b1c099021a387c21c81810cce33e467d823717063584738809f14920e1a087cf0b00ce060404c810d0b8627ac20c810f23ca070c0f5900b0e823e24849819e821f02640c085c313d6199c08691df0932387c7388c9f070d026608684252022043c80585891c3e158c04c81c90b16365430a9005041e19642d690950f5a4a8c10e87091f1118560c0858b1b2a1c947a88563008202640e4810d2022387c21280f50ce605843888e711f1202541208229245a1e5c852909b015a00dc889866a8b1702640e48563021a0604808810f2016387c212802b03aa07747a88fd123de11046028e711f123fc4114909b0b163ba204cc563021a0604808810f2016387c2c484250132365439281f100823d442da871b200a083c32c85ad212a1eb410e8f890bde42f430a8e71104e03bc029881d01160f5c2ea471b8e4a3d440f880f50ce6058473887111f1217bc11490bc8e2308d4139416181ea117c3884099a022043c8058e1f0b1200ac04c8f5102c2401432c80e918650586087900b01323d442da810d0302387c0158563084a0584738809501b602a43ab878901aa3e24218c235235d05860c08673021a4044087900b1c3e00ac2b1842519f233ec598938113263e2484d87570f121f743eb9321047e3fec7f88431086a058438d854081330604808810f2016387c2b181df23de11047388f890132036c42d89068ac7043c80581811e16158c5ab81cf210d158e08681812022387c01a822f084a27543c090a50b3a02bc7c483a5812619320fcc0670b86077c8f781c3212a39c40258ffb26964c8401887cb0ea201dc06c80e31b4609ca087d0110302043433685b91c3e20940878eab03f206040e485a110ee3e242dc866d1d560f5c08684250056426c3ab87dd1e76241a087c825039204340c083a51ea2387c3369011084a3c2c11781cd1b2a043c7c4823d0bde16743a9862f0ac639c40778272821f0e947a888251e1607346ca810d0302) (ReplayFast.packedGroup 6 0x96e1f491a922161bb42a4825b066a1f0c523885d153a32dc8a88aa684b71aac5208a79210e2e7212bc9410a9225144a58951127e0cd430587c880fb1304036828700fa15240d5868706e6443412d8861166a20cc1c18add15ea2ad431a87a104ae41740598af320c62bc21c1c38305fa2d1c46b407d92c225744b583350f8601f442e813d196e21948a889668983098c0368287141a156c1f4814314c213042a985150e8a432c53f8aad15460cd413c8dd68983298453f91a9148e2aa2181c635170e44e2036c17102e60dcc0ac8287035601b41c1839680db0a1c3978955128224fc036899e850f06ac39593a324f606ac39593a3050e25b40d5872b27460c0a143c1ab0e5613049d186af050e425c395917f098643b2260c1ab0e564e8c93d81ab0e564e8c260896d060706ac1b983031fa245fc0b88177066a2572260c4c103561cac9d1826304b6425c8d490ed11f24d248bf86e5098513062aa872b0356432c12d8865029a0dcc26084d30b7606fc04c8a77035a2a840bb899695431cac0d68a3d05fa3bec14b8fa894ef3d046b381d71d9d29be79c8fdb03aa35fa3dcc60b0f72468a535cfe304351b9614392c10d1a1b924dac8b70d420ab24d7c491148d26ae0e58d5692f33c747f081d71b691e861b486350f41257e947931091af2c145708b09216e18d47538d629173257c5cd895c905326bc4d589b30912151c8c1464782ee29ba0d5c26306e606ac130864707d20c5417c882909ce429c17c831503560fa413086471052139c18c9165173627cc1bb872b232a22e440f8c0691730ddc39588a9232a228445c91f723de125446b89a089cf29bc52f8aa1235245f42a388b9155e1aac3e1835f09cd20a64148a7c92071cac86946478356050c1f4855b062a191c536890312f226d419a918a936b14442de8177137125e618a8a6d14a2299c53583350c16154c28a8745072a4042481c9b502ee298a323c1ab07d2240c4bc8647171645145cd88748c8f14442a48177171627a44d989ab0d560d7c32349e98a222e6c19a85bd13d125e61f491a91206152418c831505f222e44bc8aad14ba1aac3e1835f04f2139e8c1885f09ce34f24bcc38f02ce4cbc14283951d42130c51e8c3914c225e46f3908a91730ddc39588a9232a22848fb88c31171240e1f489030a22423c0bb90c5101241a4861910b0591240e1f48a7b235229dc3058b8b14fe290431a90e9108920462a48511208906ae13090d1071e06aa261c279066a3ed20d5c319062a36041ca8b191206154c28a90cb102206ac2618b0119f92c661ca939f0e41240e58c890314d52c6658c8177059245fc0b8915d12b92c668d4917f21da291c58c82c8a1db27ec0b9894094d746a45358a51148e298a6c0c319062a155443290cb029a14cc29f83950e422044261931d037d204617c881102e2240c876927c902320446c090ed148228f48b789f8a1db453499c4a2182e2288285ec6ef217943ae0bb896aa1ab05dc8d18966a1a345ac0b990cd92da254a865c6a122da0a12862c9c92346271285ec33518b139160858e449f773eec1908f92a16f45343438bf0a0c30cd483050b19eb6075481746b388ca119c1e8869e8987070492192a10ad21acc261481192aa254c4088942933f29b44a8899f13de1edc4f850a9838206fc2ba90cca14f05dc4df4e439c7e1be4721496d82e225b284bc95302e6282a481c1712519204649f881112711ede9d683690f6e4432408c12310222ca2448c9031121353633488b695f3005c6a64aef93fe27e4506907f1411196e34986f90cb61b9a55acaf515de2be456e8ab50c6a425a84fc3931fa1191e24491828aef15dc2be864714351e863d08844a1374bec97e46c78d8e43d284bc689091e173c971508f82ee269a62dd08f08fa316a847caa5091e2a42652d08f09123292847ca9f08fa2a6a845c369229d30f631b8c3ca10f0da41ad8a7e9873192c5098a3d14c230e49924ba9901a20cc60047c98f922112414c177139518a65d68bab25d62ea22dfc657105107960f285be873b073c3144141873a464a07ec14101f93cc601593a682271624089412d825a4b323adc1e30a491abe357875a8f4f0cb43d34a1f83aa287a3bec1d50ef932ae7989104898308ec2604641865a19023f9c04f0fe532962388aa48597098413382ca96c72d8c6528caaa0bf120c4e750598c6202cc97c500182ea4002649c36919253f560ba92449f1f05e40b88b168fcb18447c7427d869a1f9207ec27d01f93d3e5d08f4f265d35a66b481791fa935a66b48a8aa0ab05e4537500182f227fa7f9c5092429215e23e863710ad0d8609f83609fab05dc4ec4fa382f2282a6b4c17b12a521de8d7880f0a0621da228c37908a12596344896486c30d849344723a14628ca2a7d1af0e45132e2a784ca8a17073c6b344cb8746142c34c90f309952c6e2a68d688ff318343088b1a8a970d647d1451f8a9e0b1c2a587f90a3e214437f4c21a18630823f2c3650fc903860708d1501ba34b2070c0e701c237223e4c7c9261d1f961b18ae2885f1f9465b842e9f4f430c1644f4f82560df279fc60b203d0b5e16c82d69ad3153c54e4b3b9a222cec6b44f379e6e373c0748e849e6f038c06d8e349807300c70080e31b85300e06d80e91cb92cde3a783f292fb25f459b8980861b300c186409d81a6)) (q (ReplayFast.packedGroup 6 0x291c29584710e4512e61b582fb02f21e9c515444f85960f9c0bc8a2f0cb628e41b5869905960f9c0bc817509ba27dc1f48a30882b024451d42cb94720dac32d86990a921054093844f145228ac37282cb13ed113e32d836b02e242f426182cb173d10561b58091147642f45da436b925e0f9c74f8a2712e205dc5c682cb13150c564428887012228ec09391270bb624f432d89af145d048e48291488123024418a817702e2048c1f389591316050c83b84e91319024651c831502e21054566831502e2024432d84151592229c2a4851102460f9c5cd8335159609b45638ad70b7a0dac569886304b2177c3448ad0882b024432d812307ce4cec18a85530e06050c83b8ba702a2261493288c711962e6c464431594721054048865b02460f9c2a985150736056474f8a2b06ca2ffc19a8a29062a260c1c98098882b024432d910b13ed048e0bc817b02ea024432d8887110a27dc3d4893c82230f9c0bc817b1279024604883e702f228ac04883e7069a1bc40bd8179022227dc49e8a2714720ae44418a29144a212c0958da924f247545194111a53a02460488111024628ba048c0910d6a0c546d68123144e28dc20a810b14721bb434c844b14621554515888310aa442429e87fc889714242a287b8882b28e437693431455048e0b8809112e227dc091885d20d228e48618ac8824702444b8811115a2048c1b5913d15ad0dae4b885e0824702444b88ac681230dac048844f0a12151425c86ab082a09b45d887c306be218c8c181230a4110562848545082a15744038da90f8609b45d844158222151425c846d04da2f1c5d88bc90f860f2c42e841505962b5a20ac6f10d561052048c091131e05dc51540918c521aac1b585090a8a0d7c8c1809108fe1d12091c775024604fc0af844b09dd02460488744882b048c09f84150d6d02460bb8a330a8a1424355835f2306122c0bb8111146228bc51b85450a121aac1af918301ca05dc3e18861166a4bac3188a25266609a40484629931a05dc514436b86d6113e5cf8a39145242f45c6436b8ca2044428485450d56113c51c86ed0efe263c1658acd06d636ac244847d175618a43238bac8eff1aac28484952752198a227c6ab0ca2044428485450f860d7c42e9183196e1254244847d089e28e23a2c93d1736262a227c88313162e4c5ca8b910c8e4baa088c1110a8a1d1434488071b52113c42287c31701113e5cf907f16fd044622785450e8a1a240888807170a36a441c8a38889f15143a28689101241a44b88ac91472430c4fb41118a8a1d1434488071b52123c51c811112e2113c41c85e1a0fe2b32227cb81148e2df2088ca390a8a1d1434488071b521fa4088844f0bc22ca456345e18a8a1a244038da916fe113e41c884515950446088907f108a2e7a088cb7f0222113c2f0932e8e8b1d14672814320ee1dfc0bb898d09d2262a3bfc74519ca050c83b85090a8a24f451484910aba201c6d487c314551d1613693a50a432b5c51b864f14722ec48ae8b9889d32e6c4c744c3959a42f45644457a196130a194c27905fe2c9c3e087e920ca0b1419284e90486115c29083288dcb04fc56f46af8d261be465046638a9249da32dcceb15aa2ebc32d82c90cc643fc5d186af05960f9a357c1791469198e51a9395179628d46758ad512e22e8c5cd8b968cb705dc51a46478f4a2f322ddcdb5039a3d72273cce91a0a076c65f44c1898236fc1188e4c898308b41158dcc8837106c2214133826634fc11388c48803213c969439b909e198a130cca50efe316a036c26100d90dd628891c086e7297453d9343154d0a1e2b5821a84c70e6c84c80b683570e6c05b845f087901b61ba806d12e245ac1318373050e0dd420081770a22152403686b512e206ac4b5895b12ce25bc86a84890c161bb431a8809101a41a465b88331e7e1bec32d85151f4e2572200c373050e0dd40bb806d12e222444b5896f00da25c44ad86b512ba21b42aa854910ca05347dc89610a6641fc85e88630592177c9568964850f0dd41b9840100da25c45048a0d140a27e431a8287105e20dc6d485df210213948d14401880201b44b88a09092a1ad44fd887f110228242aa854910ca05347dc8aef13fe14cc4318a470bbe281c34492ad14051006036897112710e0e397809886eb0dd40b9806d12e243321bac17306e605c4434826306ea25544a0894b12a224fc4a286ed066a1eec50743758a92053408588650a6615547dc806d12e2098c44886b512aa25044a8893f128a1bb4507833510c64c542ef82c90d124ab44a4437380da06ac1ba872b072d0c0e5ab817121d501f63d982c680db01b403e8647137d0a1e31a8c0080fb01f4036826314da0a1c1f4830302ee098c536849507d229c4533860b147e298c31a90e920fd0c0e4e08999137218d44a1851104b72ea48d142579e7e329c2de407da4f601b612b826307d201b4288807d050e27cc0bb86ab134227bc4f383690c6a151c244840084af01b403e896c80db01f403683e904c6297c53e84e705fa0dca036c07d00da282a03ec54900da0a1c03e825704c6096c1f481770d5614441818b9b06be20a2181c6ab138a27244cd84890c6a0da4200425b82ee22e44b0425780fa01b4143927f07d2098c0bb89b3139a27a44f8407d84c61304355828700fa0fa412b825b147a25fc52b830314b9) (ReplayFast.packedGroup 6 0x3fb234aca6f03a207747ac465ba0423e341138fea830320ec0c043298652294a323d23b033918f62ff850c85eb1ad42c082f48a3718f41b1907f0a3625a231ecbfd1fc9004e00989628c5b004c3d4462980264682313c01311fd183e00991a68163004c058460980261c6a2f4c0130e2105b6009816c8bcb004c64e45e1802622fa2edc0130c79030e00980c28bb3004c837459380264a5a2c2c01326a5160e00992648b03004c3fd457d8026463a062c013018915de00990748adf004c2ec456780262c8a2a2c01321751486009906c8a1b004c2c240278026009a277c14d22221d0217fc2ff1f1238241158ee080fb41a403e44e9867e0cdc5a544c38ae24b7225cc4b9045a130c6c181cb1ac9130e0eb81cd1e7912e626184b903a20c1477a44b989723b32261cd53097308c46848dd503a2376a240c06d21c111fe0e98dd4889f07640e78dee882b10540ec8b58882b3b1c0e98eec857b209415e822d0462378a1f3c97907ce07640ed8d8487cf369c77d439f8e322422184cc5110ae2f7a182c22d0462376a155c30505563c02182c2a3054e3c5a17ecab905fa0c141848a6486d70f5c2f4427d84fa2fd458b435982e2294a1abca7706ae07444d543579b0a073477d4355a2fe0ccc1a5d0bf250227ea194c33714bd0c8e76f822b1c0d0bfe17f821f21250bfe78582251bd50b161628f0b1bd608c479142c5858a164c80842c5845a08ac71f42bd9e2a08ac71941218ff2048215bc06d035109fe49f89431ece2512131c3e10ef9081e89f8a5e838b07ac145417f82e2323a09dd26318ee183463c41219642183c58e40fd824203f423f81c5024311f4244849513c503f60e2848b1935024635886b506f9008e0098ba71b5e4992008c0230122224c15e8023012223b4449832311620064008937301fa04ec28889232212245448083350b7a247c5118121123104ee49187f521863f6448d40fd81220064008802306464dcc45888930a22248c476810b1cca05dc43c80fd1446246409088072516219448a4121964e1f046d4813b11f60bfc0908901066a09e44728329058a0904192413b8d6a098c095892725ca2394636827e81fb248c0bb8879123e05fc403880b1b5203f447d86b504c604ac49392e524f22394636834523aa246207ec8cf0a2203f409d417f923e1444491854906ea1a248d1847d1222245448c841910f903f63d5812105fe14442a480fd10aa177c480868923461e14488919f12290486472835b120103f63e08b2b0f56048417f886702fe24043778335166609e407e906511ca1bfc34a8697058a0c9415b86ad0c12013c103802f0acd0c8e048802302e2224a161d1d120d62eca15ec17710f109fe1a291d4812309fc0ba82bd028643bc04842bd82f221fa13fc1791115098e35e818b031e0de409582f6844719e411e40918b0615c43538e6516b9008e036809104c606340c7835706b215fc0c4857100460d2c19186f51dca088c39e8f6a8047004c0c785830afe06240118011003e062c2b8835511be0dac1ca898304fe23dc15e82c286d706340c58e791fe10d5e131806d01220e4c1ab8359867e0ccc48543578312063c7858fb505220e3c84f4355831a063c0c58fab1eca3cbc11f88de86470d2c131806d01220ccc0c4832313060e547f8434b84c601b40488333031a06240c78f651daa0a447b883950de9098e131806d0afe06340c485710c4e08f2131c8f104da23ac036809111b206340c480110316006419b82051e4e3b5413488c1039a021c6b5412384324cb40918212835715a48cc40b7835602dc61441aba2862bd45eb864f028630fc0368091183a452c1ad81ab0296054c2aa8c3509021f920d5d14315ea21d45eb864f187e29741bb8c410f6e099c5a940b782f22972012c17913f50086009818d226d006e1158eda80272f742b781ab04c602dc2be86250026154c1a58b750479004e0d58013004a00842b7801b088e0974967434b8356286c0798bf8816f02dc1a581ab111a26147e6826d035502de0d5826306aa0d2c05b84a30afa15bc2868895090601b4048872f0c5a228c308903286ab0d2c0d58beb04da244a1a5c179035622344c287ae83570d2c0d585e511290d4e1ed8d9a869706ac0bb886b10f506ae036857d0b020d540d586f7069619f413988910bce44cc2aa84b68697286c336857683570d54036839f0afa15bc358872b06ae189c139887306a622a41bb890311420d2c0d588d1052a40ca1abc67d111d0d56036835306aa1ac43958903117a0d2c374888f063209ca1aac353028602dc2ab839f0afa160437b890517b90d4e76e886f02ee22021a5c0b70aae050c1a988a906ee117c45043159f863bbc10f8f72847b08f4498811085970b2c5708bf106b22fa2165c2cb06aa4892165cb0906ae2c0a142c34b06922b9a088c2cb022202460488285059626540bb8a3a850b0c544b8836b21920ddc092828507ce05dc5148a2b0e56207c51243e7862a0dac4b890c9024a0a141bb82cb131a263c395881f13110c5667282cb882a0b2c7ea83e685971054165844f097228ac2a98a3906d60c543958457145112e60b88415159a113c165855314720dac395812708ae2b2a227c09115b5105688582cb947215241b5865b0d320b2c1f3817902ea105422789f7028643fc51484b9021644245188a2b107a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc460d4025870a009417d4347867a0cbc60f42fb868e3baa012c2fb02f2009229dc3311819009601280110c5a190c1928a2314a629649458809196e14ea321c02507d205e452b402582ea0092251c26d1856142400884a3184a4a2c4048cb7182e14ee8af826489ff28f427f817917a513fe03684ff15ba2f641f48a3d17aa144429d80b72346202465b90cf17a114ee51e826d0e8513fe0b88a3c88df2bfc29d87290c863afc237846289472bfc29d87290c86128c8738ebf08df13fc23744ed844213b234ac0670d290bd6110876485db0bb417a46ad80221ab2438c1ef0901008e01880228d17074c87d403d807a4b1a31ec18d0c79189e2908152831f063c345850c8a4b1ff403641bb83761492237c6270c1d0016074800487470e8c23746818b4e1684340485f802245242f4482f839e357a3e3c67704791cd639a81b08f8b019401340858c42083a037c745010901ae035806e8f8736546de86f91b751ede1fd8af91ed91e460ff80ef04ed13d627a93008573250c4aa82b912a518f62dc863c88df11bc81547758eaa3cc2055c0eb01551c8e32693288e1b0c6c371408d87ae023224bc3db006e163421484968e17151439346f7853e343a241c3e107b635fa23bc17909062a3c23b8a9a8907120c2388a9086c7270c4ed8363133912be62184ae8dcb484c6f0464f859e42a22b0c06d116913b601a84ec88b7155c22d44ed812e0e1c3ab8753212218bc6f085610419139635e82f689c7122c82f44dd891612244eb445795020f1e0bd8948872305c4009437382f2281a1b6c17913f90d968c58a5086c3046c25f85830bd2017c304434782f20d1a048c50301221dca1afc7b704d225d21aec6f1257a2f4a1a3c17713510c96284851114b50bee0bc8a5e84c3138c87e882e843b05c452a415f94aa05c4576413f82f2004a093c5d902c904462f08846810b1e9c10740238b1a0f8450f4013810a01b4544826114f6004c2aa8a9f0aa62a9c2958aab024e282405b8699148e137412c8ca5239e2a52009c08500da2a2455581271412050c09f8aad113e04444a890ff149629b40a78a7b02161bbc05b86a106e60bec13c8023002608747d44111810a01b408840859556057c09f8aad024e28241a38a7b149608145448143064a156404c871502f625444328a9f13c2323c4a78cf51f062a54138880f042a084c3fc80850bce15ac00687ef23010d1e0af8a89064a049c504813f155a43fc1f48a6d14f6278464783471fd9057e1928127141204fc55683e902bd0c961928aab066e29ea192caab00da2a2419d80b6824f049c0ba8a88824f2aac2a48127016d057e4f08c8f0e564042093ca7b02be049c5368aab027e2ab437286930d321cac3588791154d057e0938a6d00da2aac19b835d02be27846478fed072240420afc555024e29b4555813f155a1cac22b80b6824f05cc4a8813f024e2ab209fc13f1512057c0ba8a0882bf29ec09f8a890286057c0b2811f025629b435587c310be2cac82b80b682bf057c54f813f15120d343788325154a4d6c5254325827e2a24064826084b346a40648ca482bf02dc0a1825914da057c09f8a890de20cb4884810b262a2aaa12cc13f15121c0c15d86ab0f86217c5958259016d09860bd895084b3415c08f8870827f2aac05b806d14f60cdc09f8a6d0f862174596835f04f20c941028a4a827f29ec09f897114120d94036833710ca051c5258213040a4e1c7bd413f80da2a7c12c864f1412292c1b68a7b027e1f1a12cc06d191e2a7c5258a7b066e1c8a0afcaa71556227c37686f712a2057c54486b502ea28242ad812b24f21dcc5d08847154a292c011834501660f1c1308ab082bf2aac37b895112e2282403686ed113e292c1b68a7b027e0d8438587c70f8a2cb427684e5153e177c3ba885d04b247040af870d08da416462d46f7822225c457d411182f62a22009c0130221087637b811082470874091487f843a430243ec21d2141130e10e84c289df08742774401843a10021cdc21d073501b603681108a9f08742a74877843a21da43dc21d18e121d610e8ace90e70874670466b843a19aa437c21d247d21b610e90e08edf08743b743f1843a0fc22f2c5e5022121ae10e8ca890cf08744bb41a9843a06a2431c21d1199203e10e880e90c308744ab414b843a052a42bc21d1a5d213e10e8888909708746b047a5843a1e92422c21d25cd20fe10e92be907b087484448399d6a0442414c21d26bd209610e883e903f0874452480b843a4daa3ffc21d2659126e24d81108ffb087488b47fb843a455a3fcc21d21051fd610e91108fcb08743ff47c9843a49023ddc21d19851ee610e91ae8f5f08748aa47a9843a30da3d3c21d23551e8610e91588f0b08745e1477f843a41223acc21d17711d1610e90948433087410c4741843a1d6230ec61d02211cf610e904a847708ec0884447843a111a11cc239022108d611a8110846f08dc08841a3843a068a0d2c21d034909be10e826e84e308741384273843a09ca132c2650221097e12f81108c4318840884217843a085a311c6230221187e30f811084270874109425d84ba0442391cc93203d1c6e0988eb88e230ccc04c4013828604142ac80130e321c540b189050142398c37bc25d063509d610e82748d6f0ccc19f8c7c8d5b178437346979e86361c7f38feb23ea) (ReplayFast.packedGroup 6 0x99c136806d13c221940a385330a721e940a6887b0ede130c139815f03060b040bf8a211585060e43d876f0fc60a546ec8183062a0a3c10341838d0e0c7463f415f90ca051c0a6881501de03d4910803f08ce0bb45b187e303063b9c0af427390ca051c15b82c1003609cc56291f1066e33e2160c5330a7242d42cd877105160bb215bc865028a14cc29c814d052a0cdc15b91f102fe42d436684db0ee2047215bc81501de03d43ff84671db202046374295838233e455b8827149242d436c915b0d8d09ce0bf92210829052e136806d047a0fa44f04139872601b40a5806d0fca1cac07e826704da000c1c9839500da0c14446812108e606bc14a82b701e60a240ae82731582121c4fa8ab3157a04e4128825a84e732bc13942b7911a04840d782950ffa03da14ac21901de03d4359828910ea0af40ae84b9089a0944572427382b60ca4335828a82ff006c49d817f03b2087c260417f82fe08940d881dd1a1105fe26081dd1a8504860bf812084b3398472f86571cb9060e7c88e2704423c4207ec06d03061554826829501fa1cbc13990d122fe0c0c1aa90cf10aa214c2ef883300da130c2aa8865028e053444680030bce1cac28b801b056e11b432b825900e10ade2aa86071db211848e8865d086e18cc94a8582852b060c07e860700da1cbc14a83e90e5643448bf83030a92433c42a88530bbe20cc1ba86890cba2a6431a8a44854b059c3148576852b11b4001806d030603f439783950ede053440a83e90aaa10fc1938e9b0695096643d85f313d6106442b41b186ba38320c1c0fd00da1cbc4f040fd80da1cbc001823d043203f40c1888d0ffa1fb20d7cf0f1c4a08ac7f6418380da000c11e85ff094503f60368003047a086439782bd03061ebc446829520e603f20c1c0030e5e01b415e823d111a1494445415b860a2f3c0ec81dd1a1224ec1188d52800722cc001413380ce08c421580e913be2772001c39500da0adc24081f10e5a096459d806d056e12040f88395072604cc3968259000635cc6b582311a19000e0d7806d03e2077c0f9826703922eec03682a50b6a0e141138d9d058208fc18f81b10f161ef41b7815902ba34cc069855508320fb4160831f047e16d40d8878b0f7a0dbc0ae8d3302b60dc4381878f0ece1e1c3ed81a1197610946d2843d073216349c08db70be2060c38287070422000c1d383df07b20c4c187873907360a3c25d42a59aca35741138d5884b30e541c982b7090204cc39681af03be07c40e4806d04b20a9411382251bea01b41128227084a013c24184b1047e22b471644b1910212c480d42a584b20e54396806d054a141e7e582291c190a96396806d056e09641ca8393090204cc0d781df03920a947a582291be10a9609b842500da013c25883ed070a3f9c16087350d1509661ca8393056e120409984250e5a06bc0ef806d04b23dc47938f7b009e1a2c3c383ed0fb64c847be425980da1cb415b839504b23dd41188dfa84b301b439682b7072a0e4c2408133084a06bc0e48137054a09648dc44b187c24c8401890f8854b01b439682b70902077c79582311bd9096603683850b6a013c16081b504b21e1c15282a70fb60fb49908ea50f423e5a0d7c1df03e207cc0e4806d0cb612c40d7835f1f0106be1c285071f923d2409b82c1009e08fc0d787358f161d9c189450786be01b2258cdb31b1a089c6b8448387da01b2186c3e309063f5a12cc2c1061a1a2a080c4c5020242b2099c72d0902077c0f881f303920adc1c9839500da096409987a10962141c11382311bf604dc68645078a0e3f0c09b8d868a0f141c79a8fc91afa3dc411f91f507da3f12283c137174a35aa258c8810a0e12c47e5450780da141c39a81371b7122067e981371b391cd603683850a0e04dc1cd8d73047e3592283cf75044a383a1cdc137054e36cc6b282c10b6a1cd212cc48104ce0adc0c4839300da25ec1cd8167265e18a412c8c8f096638cc4408ffe87371204133806d111e154c8d48c8f21a245fc1a5839b0a0e3042447c06d029a0e4c15b897b0902099c8a08c8f253d223643281470425222e23680fd07f60a52444c48f08fa30ba23fc5f9036d113e43d90b4882b1054227822b044a13040e98ec2889f0d74227847e910f3f2c0e98f4a8f8b13ec27c84c50f89019627984f700c922168038d8f03ba3f2a441ce33110308947cd47ff829a219401f852086cb3c0c1b247658aaa189a1afc35f1c0608c47cf435f844e089471c4305860a3e1200dcda3003608941af44c19da637ec1158f70897338f4806822b1e3d12c609b8d8e8947085411e436789620d9a239ccf5199608ac671436788e60af21b2cdc31b7e087c6e3435f843e3792182c3051c1e08ac77a435d9bf6087c6ed434184321ffc1a08212865312e4524401b8036380a144c4c1113108163ef81a3001e0a220afc4ff15d22bac1b38c0c804b0d740af806d0ab6050c1af815f00da009427f84a301b21cbc1b2817714a60ca48b48205270d1cb603684e98fea0532251c15f12e20d7601280d906950d0e2748b5482bf009406c82fa804b1cb40128c1702be1cb41a18025002218b41f48a23184e0c946118c2509464a2c616835d100d1cb6136834286bf048c0a64343804a26a41a1895d09fe25c44d2872d136625041af89b08e5b050c396935c8e87076c67346439876)) (q (ReplayFast.packedGroup 6 0x8c25ec3ed1fed0f061eb83e107823fda200c40104ca08f410c84bc8803100413244cb8cce19dc38f44c186761a6480144738022143210fcf19200a087c7ce430780620ed48eb83f286074bb4585422d8afa046400a9266827311cc1168231198104ce25d8caf047a0b14394872f0cf609bc01284c105ee0c5c4308139042e4e7409942178a5e14e41a04133979e0af409283e304de08f410c8caf120a452410b856b060e1fe422184f9060611cc5928be302650c1e13782bd0aaa2c94183884308ae05e400344c1804a08f43c288b6897711b41c182c4844f19ec1624225844a3e841188e08844b08941138e3e887b00fc21e41d383a6354425d8b7b1a8d12ee0ed86b8896313f43a98f3089471e6405f4301806a1b9204fc09f0601121e12e806d167e4cbc0ba8ab282831f940a0439b873603420fcc14d03f2054a241c73d042d120664b88830462089c70044618d2a041a225c7bb1ce20c3a21ec5150c2910ae6f580e71aad0556390852d0d62176c352920b02aa19b43398f550b5e08f4604864d001a0efa0aac6b10e421bcc29f852d241606242ed856f0d4a097c2d586e10e1a055486384d3241a13d220fc17700250a6614c8c17066e30aa1efc6b7016d0d4e1a983df1b3110561a9810707bf405c1f0901c86a70d4c6cb83e320310d4e1ee835287b3222405b43b3950a2c3a1d3c1751f450e6e2ab8e56872b086c32691668727149c29482e287231b741714373a4623cc21b8cd6d0452345a183c30701d603b437b8d0886df05dc0bd8a1883a735440ec81d2860f03ac0768d20801f003c183827886d338cc71886531c690c06180821a86c70904131436184661e741c642f783f609ba167c37316210b260a190dd0bd1053e290814e840b00dc2c8842d215502de01280b683c30b3c0f08204854b004c1c8817916250a7e2c084e48537160417b428f98f62c320bfc76b1d51059e1a2932b06a1058e0318061275e4a820a0c17f19f104960928d491aaa0a6c6a24125824a35ec1588d74824b0a5c14f8d9282130dc41b740cd8b32013c32340899352003e45a89c3136e09e44ec854922ba0b2400789b713b209e48ae82c90aa60e5428a80070d6221e426f8361002a189a007c3350d261bf442890430f563912003c8b5000e0e5409289db136e042413c85110d5621e4007814102c618a406689d9098a276c1ca810904f2144435588790112198c42e906902ce274426e84e3083e148c62385e1076648120b3c8790ec9050643c8ba1028211b433189d8824b21e4152800e82130da44ce4089851e276a007c99d13a626dc4ed870f07d22742003c0071386050c43c90ff0256276c1b1899d02ca1bc4007862913a64d6c43289d0801f43fc1c98278800f0e9c00e89b71386050c4ec83d9029e052400b80d113b215544e885530592270c4db852d028604941ec810902ce0e6c1be89cf09c6003c00b8aff04f2022425b8007026241c21ecc11904f226a48ae82c8874f270c87f89db13521bc44ec833504f23164164811902990e6e09284c5072f0244623439584f222d41c982b7136e27640a6811b13520b248ae89c28727050c28889db10ca27440a689d90216046c01f80470dda26a416490c30d3241c4834844b139e20244eb91a508da4c121c2c72924150e0e33f8677057903f607e8d4d00490dd619c829886e30dc47a981cd1b350dc60ed882e86df3c3476481d51a950d76780867f1e150d560d1823c869737c470d819b1c3106be0d7834b046208b46ef434b912e3bf20d8c1b11f790c8e78e8ecf03aa355a18ac17904f1074e0e981dd1a810c4e0ef81a313ca1f7a187c30f062608a41188f70862737ec1138506861f3dd470782251f9502961f0881b10421f6c3a79321014a167214cc33f18d5081e0f7820684ff09fc14c8cd5055e336a14cc299052e334a181ccc719820a5c66242c18662306214ec33b05390ab61568c89066a31a2156c33b065a31ca14ec32d14f909fe6778cdd053a335a13cc95304f2255413f82ad128d09fe4a9806d04f2255449f8945066e146c1c1801284f30b0487f8303128a25044a1827904fe251c4a9833b05820c3c62f831b06261ca47da43139282254c13f894718be09e4377893f06920cec00993511f6a1f440fe8719196e3eb47d8865325fd0c3e4a9894512824b0435084df059241845238729230a46a2181c943127e09fc4a38945069225044a9833b0c824b043508fef09be1d2a13fc941058201b41bb872b0a9e25c48ca827e858315844a982c1067e2502160c2c10296251a160c38511690ae60018396856f43fc45a42ad870a0ab419d82fa855b0e1417d82ad02ea24e40a18703057243bc16442ad82ea24e40a182ad10ca252a156c92d128205d449c893f02562e8435a814310d21c044a6911d019a311c4a484cb0592154c2c18150852b14e44118520851f32444ce403b873200ec46d938b0fb108ae25f8529009214e4262907a840f07cc37441b183620894260417f840e3b5c115817e84e709cc3f2806c84e701b413985a7034609a44f0427380da000c17f420799f208940bf4183830608841128e9883073a8c1158e9282ff33e46ff821f1bbd03f607e810302bf22dc012407180e20c8c112821f1bd1052e001809882730a8401240fd855a0092001c003027208f41ca8393000603f439581390296) (ReplayFast.packedGroup 6 0x1473680570e4a488480693650b8e11342348b7880eb018c803803b1e0a00147368057039207640ed81cf1f96363c7a580f50e4a488490f8fff26ca40342e382d505b611342348fed02d6057458f406380763c1467a8cf7034215a40ee8d8f00ea3d2c0f581c10386018c13d81d71f961b7c16e427b834201d47a581eb000a00ec11e866b0b0e38647828e6d012a0364180407583ba363c0d085870ad6386401d8f05047a073403a877b042a477203ac0051cda386401d8f0503ba363c0e68749115604dc03a424587ba10a499e8fce83bb00ec78280051cda386404a80d901ea07b47ff8f4b03ba40340d2c1a503c107760028e6d03da3d2c02880f51ffe06842cf8c751fee161c70c803b1e0a00d402b80d9035611240ee824b1fda0e7c80841dd885202545fd80bd0ec21f7482941a1807608f402b8cf519ee07147a581a1039209740ff81fd1b1e3f2c0ee822d8f7240320eec0051cda323470c41a199ee33d402b81c51e9600ec78281a1034b072c03ac0751f9506860d08d8f01ea3ffc67b8cf500ae07147a5803b047a00147368e19012a03640f0900d0b72421483c8815239d06860028e6d19ee33d402b81c51e96014401d8f051c32025406c81cd0342403412792070f1a1d3c3b188ab0172057409b816f1fda3f2c1c78b3e834300ec7828cf719ea015c0e28f4b039a38640028e6d210a0f5c8088fcf0d9a1b6c3a4900f11aa1dec96a40bb80a2093c48e403b80ae33d467b803b0b4207940ee8f4a807709141168e190342363c01580051cda01343d98eb9008a00ec06c9007017607747a581df034a09ec7fb835500ee0f5c1e0881d086a4b2a1aac0951dd109ee015809507c23ba47e740bb848a09ec0028e6d0342363c026803b1c32025402b80d90b5a24247fb83e11f9e1d1c3ae80bb2022057438c8fec84f711241168245a01a06846c78e19000a39b406c82451e96077412785ad0b423fdc1319006848b40340d08d8f1c320014736805703be11047c19011000609c41b9422d8f663ae40228057035607747a581df213907760d08d8f007638640028e6d03ba08d42588f8283bb1ecc3bf8eb8834307740d0803b01ea3ffc0f8805708fa2d0a0eec0d9000a39b470c8095007603d47ff81dd1e960784806824108623e0a0d0c0051cda07747a580510076386404a80d9017a1d843af8789034206cc2b285b5200e16843e487ad041a3e0a0f0c051049e24820eec0f51ffe07c470c80051cda036422081dd0e4a3e0c803900d26ca128c2268745092e3fda02cc4f51fed00ee0a6803b1b1e2f6c0f0806d045a3e0c01d8d8f01ea3ffc0e480051cda015c80384a3201a1c9444392a30b5a06ac484831b0d7a10f4415805883c300ec6c780f51ffe072470c800503c239b2116c03b1b1e03d47ff81c91c320014736823503c31f243a2900716e23fda01dc03b200e07240ee8f4b03a23f2c2d081f683bb168402b8cf519ee0a2a01dce190056019c0e480051cda02542e581d5110a3d2c2208f8303ba00ec3278faf102e13fc7fb83990b1a0f840f083a90fb218bc9c5827b0411078640b8ff70732001473684411f06193c7d781851c3200ac026809501b2131c0f08eb90d0a4a8a0f0c0fb106900ee3a28825108a3fdc8078eb9099200ec07d81e11f5d07761248241048a40347a5939b1fd901d636d9010800b40440ee80751e0a38640798fff01de363c02b822d0006401c13883e303b63cb40028780845b077403a8f0501de363c70c802b01e63ffc7848f4b009e073436d86cd1f96403c1f99239113507760ee87fd04b901d60ee8e1901e63ffc0778d8f088208d47a58759009e15ac25e8355005603641ee80750e921f6c630900703e6068a0eece191f06025c11e80f31ffe03bc6c7805719ea33dc0ee83d707ba0f8c7fb9007009216b40f281f3178a06948088f4b201a1da436d8c4a83bb38647c18097047a03bc6c7802b01e63ffc02b80d919ea33dc0ee822d1fee103421481e50b423d2c1aa804f1e6601d2116c0f303ba08f40c480490b5a20540a687ef08864414289822d03e642721aac13702623f2c75c81ef2545077611e80d903ba3fdc4f684e083bb38647c18097047a3ffc21485d123d2401c0a6859503e64b84807405784d6138c02b8265038615a40ee884f06a90776271826b00ae4834806840109fa26b48038ff71ffe194406c8e6d089a125c70c405789fa015c6c784011fee3ffc1ee84e300ba39b4031826b0ca203641368265202219ec3389007081a4034400844d092e2dcc5fb8c8303b60774128836089eb138488283e50c35100627e84f509c609ac2008e6d04ca1d14427823c8803015c6c78fff07c6386401584e304d6194406c804d04ca1d14782823d03b6163c4398077201a1d442d9938880af138c0c5826b0802194406c805704ca03bc39289ad01ea070c70c8e6d201a401c7ff8569089a20f411e8741092e3fdc2be908c89c710047a584e31b1e141c7fb8ecb200e09ac13280ef01ea1d147368fff1e0a08f40e78219202219c48068467089a093c5a045079e96138c6c784dd200e03bc07a8e191cda2dc47ff44e389c6075427ac4dd200d138e13584e309ea137480383e31ffe13f633f901089c700c401784e289eb013c135865101b201dc3a887e109ba401c0118a4f09c73fdc40b8f0489bb19ec80844dba00e))) (q (q (ReplayFast.packedGroup 6 0x8d404a8f83017e1e5c85280011ffe037401bc0a7015a00dc21291db1fed000605f8797214a025422680df014e000445d4033807200cc0258057846a3e0a025c039001239b40198d8f06e63862019c1c9000a09bc43881a30b422212004c0390066363c00485a1022e3d2c0e881f71f9500260198d8f0072386401581c9000a401c44281d51e9611045db8cff0c9e3e0c2b48fed1f5e3dac0c285f1012e4a8c123899b0422238475c806900121e52019c1c90072001402b8e190072012c0e4800502fa09bc11a8f83012e3ffc020805301163d2c77c8797214a00cc443900707fe3fdc01b8429015500ce59c8eb900660a02025ce19039200e4002817d04de08d47c180970096015e5db81bb244d012e01c81c9000a05f413782351f06014c020808b07f23fdc202900707ae3d2c4438ef903ea2ce43ca900f0c923ae201cc0570072072401dc17d00f500e602b803b009600e40be80a9800a02a2025c5b70b66077201cc057000a012c803867d0d523f2c70c80391b1e0014073813704f1012e036803b047a026c01c8d8f00ae3c140028cf519ee163c79687790f0620ec3f085d707ae0f848088ff7121a10d4025814314d5012e04d800511ea4b140258f4b23fe353c12682bb06f63fb203dc005034100e601d80391f9601ec05b817d0076194407c8791200d03e6328817d000a404413a8f050b1e00ec01c8fcb00f605f402b800503321de441d87a304ee07a47a58181022a3e0c7f6856301f21ecc75c40f98136014c0028cf5007e008407c81031f5e0afc141900f0d9e1b041cd403982fa00140fd80390ca209da01ccf0500762ce475c8039000a05f417b8057021a0f5c20290070b1e16cc487410d83f6069202bc03b1e0a18c40028fff00ae363c029810d03da05f459c81fb03c20bdc75c900726ca00e42c785b3177a1e0c3f085d507ae0f6c04580431fed07b60e48f0503c2401c0e78f4b051a4cfc11e41e182fa001426e827683bb401c08b8f4a821b043480380571b1e00ec7e5807b004a05f43c8410d8076015c6c78fcb00f63ffc32b80b680f7014c7828b6505523ae401f8103004208f202bcfff00763c14033802f00ae043408b807b1e963f2c52487d30b2e403c0ee819716ca0aa434d8eb883bb013c782802f166e1e02086cfff0c62401c9b2858f122d01ee02b803b1e0a045c7a581cd000a137435440579ffe00ec02b87fd1e0a00ec08b8f4b039a00bc0028f8300f204dc7e581fd02d501e6121920f0f1a1d3c2f8804f00f201cc23d84930219015e7828fff007618c4002900726ca163c2d981db07c61754410874f02fa09bc3fe8f830b7e3d2c0f38fcb026e01ea01dce6d1e0a386411e803b00ae07746c7817d0cfa001413a8277263207247a592070eea1e1a0eec0570cfa00140ff817d04ed0696002808e80af001402b81c902fa068683e901080af015c7fb90070b663c142c78e19000a06846c780db009a0f847e793410ea21f840be85d50ca209d20d0d0070b663c1470c8035034207a40be858f000a09bc13b8bbd0ca2174a0d0cf05200e386401a80051e96481c3c3877b177a05f4054c80b2021015e803800500ae02a46c783f903f6023a054cf05000a076c05487470e9220ec3bd92071e5a3d2c0f3816b82fa09ba054ce191e0a076c455871b1e0a076c70c80db009a00d403b83d7000a0254193816b1e96481c05d878708921dec3aa8f2d026602a41b3416b9e0a076c70c80db012a00140f3897304a23fb486c81330d05015e78290070b1e386401a8fcb03b2015c6c780db009a068475c81a500ee0f5c0b58327201d06967828fcb03b2386401a87490ef64d3446a869b16c906860ec8035055204d43f8934c82d7401c7e581d9113626f43c0406387ae0c9a02bcfcb1e0a001402183f924e63d2c74a82a911aa0c9c75c403b831a39b470c80950c6200147ff80df089a00ec6c78057200e4d9424b8ff70086018c7e581d903c23d2c0f480758f6e2602031c043000a33d467b81fb24a61edc4c081cf1e961afc1fe927080af00ec6c78e6d1c323ffc06f809503da06947a5403b9cda3ffc2268e1901be0254318803b200e018c2cf805707ae13743da8f4b039a0782031ce6d1c323ffc06f80051fee083c47e842907f6278a02bcfff19ea33dc2cf8057039207347a584dd0515015e736844d0c62001467a8cf703c23d2c0f5897d051500ee2c785b30cae076c1f183aa800b05ac6c780051cda018c8038e1900763c1404a80d90d0601d402b827102fb000c8084075800a05ac6c7807500c6401c70c803b1e0a00d411e8e6d01b206847a581e71f9604dc45587490e9a1dec3bb934d16ca0b940be8fec83430684808826700ae1cc20d0ccf504ba05ac6c7803b047a33dc06c80051cda386404a8063200e07747f6834101ee068480841dd809a092c0ae92f10fad06860b58d8f00ea018c80380051cda386404a805701b21c64806824f0176098c3be84491fee0f5c21a84ac82d701d401d823d000a39b470c809501b203d47ff816b03d209747a581e1045905ae07a8fff00ea00ec11e80051cda386404a805701b205ac7a581e1201a06840ee869e834303640028e6d1c32025403a80f51ffe05ac7a581e1201a015c0d0864b03bb404403a80051cda015c001871904e23fb412584868343170440a846482d703d47ff807500c6) (ReplayFast.packedGroup 6 0x664626808f02b2322c0cf89cf07d2320451181550e1e2fca0cfc003033d0666001808f191243fc0959217191631b45f983450332067c4e7419980060fa493c8c8126b605520acc0031912000c0ac8b0b028606640a9419f82ee2a020ccc0030aaa320464385531fe6468c4049069190a3084540415982b2023a0c9c179152d05f619882ee82d705e4501416182f22a620adc17914e905560018c8302f22a420a5c42d07c2385a099cd89085a344a092cebd056a4052037c06f00d503f60bc829c80df0ac41578ec080d73c9478582b31d3900de0018b3d168a0cc459f400f8e52003c35880110b261b8401b8ad900d62094099406b800600dc13282b6806f000c394800f0d6200442c986e9004a0c6c12f826b000635a419f8036801f000c394802500d6003c132825f1ad20adc19d80fc801f000c03580250672145c28a8729001e22d413580fd024a12a40378133903e0bfa092d2a71ff605e40ba905a81fb000c17e831b1fa1003e001806b004a0ce4394935910ee03f40928fd102f6003a092c00304de1ca435880250dae07bc0998fc10e12132a07ec003004a09ac17e831b08960bfa047c003060501ae001806b053200da035c00300220994047846f0a2e426c035408f8022161428b84f3024a19cc12f8385249a023c379883901fa12ba092c00300221614394825f056e1c3207ec0030a2a009436b86a7262e15a412f8037176e074c6b4833516bd01ae39480fd0c3e01ac36b86d30cce067a035c0110e5203f430f85db04ca01aa07ec00304ca1ca4012801101fa0554035c0030a2e1ca401280110b26097c371870d00d6023c1668107024903f600185170dae097c035808f209d019e001831b0006019c07e816115f903f6033817506d9019e008800301fa053440a8ba71bf2428c085862d07d2019c0a58c57189e314c6288a650a224a2c40490691766047a0a5c14b02f2299c534847101ea3f1a0a5c00302d5019e001814b00ce0bf408f830b25ed047e0018c0e80cf000c07e8815174e05346fc90a300ce042c1f4814302b6315c6278c5114ca1444238928b1022201c08f84eb0fd2104c0b2415b82f24bda07ec003029a042c3168ba70296413440a854301fa4cbc5d080f709ee1404281846d02fa056c53681bf03a629241ab85cb0e621c6423581930332318c1988c44833314248e88809101a41a441984cf0d5e41520c9c0030612314a0c2c00304e1056e132867d0cf2056a0bec0fd029a25ec1648845046903f60a5814d0c5a0fa4064922701fa05f440b81a704ca03cc230840d193105f60e98a4906ae1a843668003116e303c29d8c1481fb211419489e110fa4c4407e416b82960bf41858a5082c305c4532414b80062d6c0bc8a14827745e4089405780ae0a4c97c4115800622d2086c003245503e60018ccc81e341e411e40eb908a0b1206ec46b1de502ee2b583c4815700048058653202502a671f8e9101b636ea036cffb046240b2001c003015201b40558337013102ae054806d01ba02ec0558aea817702a405d806d12e2026419f80b70c1a294c0bb89a707d22e9c69b8273037e3d7a05dc0bb14a6099c84740dd81520d6405dc06d01570cfc04c40a9815229f4054800300da1c4452f40a982e201b405480bb0156000c4bd8099088e1fec3ef85a1063206a415c826704d20ddc1ef8909208205dc7bc82a7136102ae0368af701562c1a05dc0a900da02ec06e80ab15ed0376054817701760fa4001806d01ba1c444d840dd800625c40368ba704da099c0df814b06660f7c60a84ff06861ea40d68f5e817701b460f8b0712e231241f4817713962e9c5f7826d04ce04ec5b081bf032606b476640a984e602a41f48b06815309cc03680a901570ccc0a540a987d22bda04ec69d1095022e8dc87bb035d01ee118903280eb08945a740699f2a3e6202cc41d255d015e20c930a809719c47d940418b1e073c86f40398b6a42443c48c55177900de394809880133b1c7a68f471be217b49c840059be208a47934001a022000c000900d20220024002838b1fd90016000900d000a0e247e5867104ea09dc0e481fd03f6079c0f790071b1e3d2c78285b5009e00bc5de858f0ef23ddc41d834f036500260048005000e0adc0444033806a2ef2004c0331b1e00247368001201a00dc078816103e208f201bce1901d63ffa004c0dd1c3100060048001007200140ef816a80133d2c000800502d6000401c8041006e363c0048fff03e6414426d4041806e363c0048c64807704d403c4037800200e4002817d03e209ba000c0091ffe38640758039000a00dc6c780010eb63d2a000c039006e363c0008005046a07c40258f82806f019c01d8f4b007208d401b8f82807700ec70c8009000200e43188005046a077c08b8bb71f0625cc91385c7048e02747f6812b00820de431c8986808300247ff9051200e000401c8631000a33dc4c084971782016201dce1900123ffc00080390c6200147368095089a037c05d8f4b0076363c02688bb00ad00ee0c4804103c601d2004c17d00720024054823480133e0c004803a8097090c4b9403780021da404b8e18801300e40048d8f000a07bc7e5813704f200ce0738e18801300e40f88e19000a05f4137804100124a4c7364009812e00e405f80dd0f2e429401b4001807200140e480091cda00cc0be826f1c32)) (q (ReplayFast.packedGroup 6 0x4d403685a513c221ec3b784cd098621fc0db8437075a0eec2fa8013005a0c9c268803b01760d7475581fd06c23b6408080c31d360f62061c0c308cd0d7601d835d03de1db40d0402d826a01b44f083bb0b4a060c016803b888e3ab2016c13500da27841d68013077610ec21b85a5099a21ec0c1836f1d5600ec016802f1d310dbe223835c8177004c3a280bb06bb3b641f1801a862301b400389e1086e30ca0d0c24d0131060e036835c826b01b42d281a106220f0c1de8029008e10dc21d843308fe00ee0098ed91d5a0f8c43d885710fe006c9bd80bb00e2327c0d881c900760dc41b781350306374a1b8cf27044237c21b7c0791bfa3a8c07487f30b2e3e1c366809880773a6476a803b1d8d06860d0836d886e03b21b3c0e7000d0d866648ced0442337a156c0e301b638520d0c5a500da03b421d81a10a6e14c429f886a834301b4076809906c20ab40d043618762051c0a284c321ae2f8c0c241a1925a42b2076d275029901b633c8677033219d427880ed00da441417f40ed8cf219d433b80ed2016387c67d90051b2a0f8c0748013000e0f94289826b0342104217dc40f00250a3e14782fa86bf3df41ee8f7e86bb169423f434b894a004a187c71304990afe7c083e11ef9008e70980231c2d03b60768013201636541f190048337402c6ca81d51ea103b61eb83390ca203b406c826504d61d148058f0b1b2a066c7a841b5847a07bc187406da5de00344254009801201b4619800681db001c6ca80ed200901b6004806d05f21944236867f0cf219cc8058d951ea2000480985b50b120d2c12f820106b6044c78d88191f1220ec0da82bf0f0a3ed21adc3d721720664270434b8b6a3654328826f0696216c1ae434b846a3e244738e1e801301b4132826b001219fc33c84ab058a004c3a290b8801309ac13280d900da194419c87450012402c6ca8f51200a3c2c1f1819b8b1e00bc50f400984d6099419c874501b219443388677047a0e0c5e78caf042e00243ac814d02a615ac02387ee80130004004858903360a241f1834b0056287a1acc0e301d2371a0cdcd5d1b22362c0cd8d2a860f39ac1f08e6680db19d4000867b0cfa40146ca8f51009e0d64132826b1c3e0b143a2830700d90d6633d867d200a03b4003435585ee05d4924415b8a66056a15cc3a701f107d610e817103e902c60e782b301610a2e15c827984f605e4509427397ce0932136c27304da09e4229828a86a309440b881e2869f1ac4126434d869e0d32147c179051d0bbe0bd82ee869f05e41d3861105f50d36147861101f10d1e6c88ff907c240221a1cd5d1e8a0f847a44339881a3abc00942fb940a05d4134429985320bec1a343298956004a18dc267066e095a18cc2b117c90c560088520861b0f8400942bb82860de422890af0c52131421142938106004a044c23b041d001e08a800705760c540444007852643fc18a800685270c54149430b8796004a0cfc60d033d096e0c5800b002a01740b6411f9a72047c1ad825a86130c347ed43039d5e12041af83db07c60dc46d2400380060eca17ec00306dd0a66001829885f7000c1ba42f7800632e2167c003059d059e001816685df000c36142e580060e5a152c00305490a3e001828e800f000c003408980060222048c003012109f6001827c8597000c16542db80063e3a163c0031e9d0b0600189ba8573000c17e42b780060d4215ac00310050ace00188e8855f000c91a42ad800648ca154c00323a509be001826e84ef000c13b4275800609d2153c00306350a760018b0c8527000c4db428d80063092145c00316cd0a0e0018b0e8503000c543427b80062d3213cc00316d509ce0018b6884e3000c5b6426d80062dba134c0031505099e0018a8a84c3000c546425b8006305a12bc00314e509460018a54849b000c398422d80060dfa112c00306f908760018a428423000c58841f780062c0a0fac00315c507b60018b1483c7000c57641e1800628020eec0030701073e001837a83774bd481b41a98aaa06a429e8864835306643108442833306a44328533180a11b41f68217033106a643286190cee13bc29985390a7e14bc43182fe834b145c9b341a383164a842c08ca283431404651419984463b620cbc63704b609846004025804a06640ba8179032e0fa452b419f867a00020ccc02502f205d405b819902a6154c52f83252346202465b893514a506660a18197a6ee0262012c003004a02dc00882fb032e2bb41f4862d1846309c19291a3101241a40cc8c25033e053408586030d26000c0a180b7184630ac22a8c2d1322145c35886e121b6179c18d419f802612b495383a2833320540a690a302160b1c0094197800608720b0c779032d056e293815282b310340094155883204fe88c8012811f362c6cc831d0fed004e009800f011e04fc0aa815b011d0556047815502f20f1a0aac15502b2004404781790c5a0fa40478a8f15262a5c28483310b79004e0098161011d064e00186510e6202620b5c60b000105660b5808e8027064c001808f00260ab41604013811e05640ba8179152e056c5018013069a095c1f48a8e82b3056400881988327064c0474159811e19440bc8a9302b202da0ccc003011e05e40ba84570c5a280a0acc003011e05e40ba845702b62a5c5018a2307d211dc523415582ea023e0ac800f0006) (ReplayFast.packedGroup 6 0x30c05e87c710ce029205ec0bd04ca09ac3dd40bd801e19c433f8265043219dc33d80c3017a03bc23392d3013a0334132800f0cee19ec33f80c3017a03bc14482bd25a619c404e82b9069a0cf425c844d000502f65e782bd0012103400983e307b602f2061c0c3001e099433b8199013a03361a680008187003c33b826504d61d1411e80c30ad60852061c745195e08f409c83410fde003410940bb83820b5416f815e81170d4c0ac400f813a0994135800f045a01e404586670cea19e40a08681017502f668b82311b4902ee3a2886f082a056203cc07904fa0b2a052c40d0606004a04ec26504d60534422809d014a099405cc7fd04790276132826b0f4e0272052c0a504d6053413280b90cfe03aa05cc149029a050c5a490f0814b19e407b86790cea09ac077904d174e0fa40a68ba10aa637e427b8501142d027633c867704ca027407781490286053401f90f0813b03dc5c182fe80f3152c14282ca80ef1474009407386620cb45aa404fa6ee11e4321404d8a1a1514351869080631514126402d831215544bd86268057205421f40238a2a1cdc2c1400981760024018804f00e6391c06d800701ee002403b80310176013c0398e4701b63b5404a804d0056008c0c281c9005a07f40f581b11d8e04dc12088ab0e8e20ec3ae80d5240e02f42d88f070892271a016c023030a07240048077006202ec02780731c8e036c0038ed5012a01340168eff0056006c1b183e11d8e004c7e781e7094e12843a381b1107e1d7409b8f29017205d410e407780ee00aa039c02b00e601de011809d13c101ce0188221001202ec03981db03ae3a5c03c8f7080e700ac0118073084a2782039c0310176013c004836501b60884016863f009a04040398f7112521d2403b82bf00f31b6c04c407381b604dc79988aa809f00ac5c18031004602ec01680090c7e061413a81c901b203cc19c8ed903d601cc0fe8071036204dc03c822106e2013c7be835f019901e676a80791d8d013e0ca822106e23df41af804f08524762018c023005a00c46e380a5022e030a052c0311b8e00b401180a501870ce40798274814b02ec0048ddd1be20734027802b0062371c5c18dfd005a008c31f80731c3616dc12181b30f1a1d3c0c2827503fa03649008e0c80e7166c43f4031818602ec0168e130012377401580230c7e001c01880a502760724026859900260f8470b859b193e07f46f88e0d026e01cc3a3874910761dec903889b033a386c70e82910be616e40c78e0a814b00b4709802b004602ec05283d707c2113c70b40a5800e00ac011813b002500c682380068057008c05d802d001218fc0008031014a0ce415e83b507ba1f2c3a8812102620d64144804d005601da098c117030a09d46f881c901b2013c03b412180020ed43e5875107ba08bc07481210512045c0c28ec703921672090c59100560912052c02d001200040188023017618fc0528121085a09d406c80f30512013404a8185039207f409a83048243008c13a80bb0012377405280990db60c140eb802d0c7e03640798289009a04dc03987490ef6226c3668e1c814b00b40048bcf0176000401883e10026460411e802304ea129c4078120805707240c240238012008c25d802a8063384c1178efe80570024011802d044e0ce2011c02d005500260168009004600ae33c86750671008e004802d04ea008c0988338804711b40c880090c0e00ac119879b106202ec1898df1009e00b4709803101b203cc6e381311c2e008c1f081d500ee1d1c41d92070cb900ae00480bb062600ac052813183e61e9a052c02d067202941b380f3060d02962d3801304ea036407984a71cce39ac7298ef707e2098c72d82431cdd00ae05d80db005a20a4052804d005600242d383130296004c15f8343048204c40998fc9026e074403987471076481c43f9008826301341f081d523f21e343a7807302621fd475b414b8176036c003802d10520ce4004813b894e2782099c1ef0f4d029644e800980120614414802d01760c4c000833900120264052813307c2385c13a80f31cd6025406c814b00620d0c02781c903de3f2409ac1371e6601ca099c0bb062600b44148001000a0ce40048099014a0d0c0278e131fea00ac0ea827501b203cc733818503de3f1409b80730e8e20ec90387b91ff102960528e131e8a3fd413a81d5009e00ac00980d901e612843be813b1cce092c7fc804b1fcd0296009827501b203cc25080a51e761f2c3a881331cd6394c0ea859c8267025433240a58062371c70b8df1009a07548fa813b0496386c0258e10801300b441483390ce619fc00083130176066c1ad8ffb2016387c7a89013014a044a002c8290626000400280bb02660754016813500124dfc09b8c8e826b06d443641339f0208a470b4101812a025c72d40bb81763ab42748bbe818702cc47140bb8fca344c01680011b2a02ec19c867f04ea344c000822f1a92030c0e48d95005a04cc05d83390cfe36342208d5d01b203cc69580950202364409a824b1b0e1c640d0413580a200b48fc878d0ec602e405e815d0892012c34b41018ca6093c4468bfa818736540168d13000202ec19c867f030902ee1178d490cf607cc0c2406d9b160ab4734403b911a08f2016c03b005a0fb40a6823d2292084a01dc553005a054c1f68533042e3812016c3110306)))) (q (q (q (ReplayFast.packedGroup 6 0x37c24680e31b9e086410b81f1039207fc7278e8b0cb2163c74782f5046e0962071c229005e037c32a865701c63a4474481ff0495038e114865708da00bc06f848d04320724114821703d207c411b81ff04b2392c6e582711cb100be114846d06b203a40718f370432085c32a8657039237346e58237047607f40f58c031b7e37146e0802f054606040b040df845209b413786550cae09d406f8d1d1a36086410b8237047607f40f581c904ba3424688855f1a1509d611486570caa12346838d331a62086410b8237047607ac0e4825d1a4a349c138c24309d909be68f80df1a6909b668980df1a55097668680df1a51075e05e806d0fee32d41908541014235ba05ac4ff03ae18dc05a8f371a69048602381f8821b04840864123801e0ad4091406982b2022c249825d00d104e609c801284d7124c0604265886e043a131c5b906d5097618f80bc84af04ec4118012848b027c1224255865a0cd41384253a3ee118a046c8230119091608190f083670c2c0c781b282f31ad439b812c817b09140bc824502ee02f2113c419044d092e33d8218848b091412b40bd800a02f2124c3e105f5091e14c8008848b4004120c17b000908ce25f8022845f04dc18580128453107c00282a4844f0c2c23240d981b23172112c0d91929074606c81d0810f0364043422181b212ca068c0d901a1087606c8a4c8433036413b421781b209d2069c0d901a503de06c826e800f03dc00341918322001a0c7c18f000d085619480068103020400342138952001a0fbc49d000d03ce079800681eb03d400341e584ba001a03fc07f000d031e063800681df03bc0034005800a001a0bec34902f9076e2998294835f39f40ac4141828206ba0ebc643051907567218e1e80b3155402c41d187ae12d20e6c3d7077906de1eb83c2836b0f5c1df40138822004a0d9c40b002506c624c8012835b127c00941a787ee004a0cec3f90025066e1d68012832b0ec40094191894e004a0c7c4a10025060e1f7801282ff0fac0094169875e004a0b3c3b700250596203801282bf0ffc009415d87ea004a0a5c4030025020604080128293144c009413b879e004a09cc3cd002504de28b8012822b3b4439f4039801208dc004823b1a2635ac04b8d8d0012352408a8d5d1092090c77c80390f2904566c68d490b1e344c6b585f1012e02640048115026e08343ca909123ba24ec6588cb3072104de6c68d490b1e025c0048247049209dc6c38d2b01b2489c18082d512750456318800904ba045201ed091007904569cf800711c630cc6588137096612dc08a80cb03422f9c73f82e4826f0fa408a40c1818236c209ac3230b76076c28541338c520592098c5e7002504960b181c281e3271c07841239c524c0c73d41218242345406f8d2c8243038c0748dc8821b39cc71080db1b31010608680db1cee392472a8e75008217ea086cddf1be6388c7968041a30e0102080c2d305a103f601380590a4205fa075cf9507b60f8c6b640dd85520b3a064c333065e0d42062c19904321e4a060d02f07c240aa05cd0391b760f8481640b389f6178a04ec0db06d101d607a81f104dd019e7158d191c621034186406580ca3364373400f82ce01e2002c09d001e43fc0a181530aa605345d383e900ea0324033910501e603bc948800504ba06fc15381a7081a004c64c810708c20a2c18440058ffa0a64002406787d2003c03a80b9019202cc87f814302a6154c2a1825d00ce030410182a7267e15ec3158e9b016e13fc08f80dd018a201c3cf825304aa06b431b8b5081bb03ac05b40c1801e43fc5d383e900ea02e412e81bf01de03240a181530aa6150c0a6823d0c0e4a3c3f182a7262222dc05b80c10b960374075c4891861030615381d304f102e64f080b880eb050c0a683e90ab601d44f080c1024608f2060c075030a2e8428184f7029a1e845c44075829a01d40c48045046a0b2203ac25d018201d206ec0b70cc220dc2ef80c5864a1572060d39f001e2e8428180c10e3e140427b814d102a2e9c1f486cd0dd6031407b84091bf1031607a80dc80eb01d40a1800f1742140c12e90ff09ee054c2a98543029a217c1538b49136a1b9c23680b709fe172c192855d101a20cc32f8637051a05e452c40c180ea003c0a1816902a6154c0a683e90e3206ac06091cd047a45243264075801e050c0b48ba10a022054235871900ea0306007814d031201141648877046901d60a1800f02d220545d0850108d61c640a9855307d219140a684f7182608f48a4821a801f003c1f4824d058e01d406a80c104ba03240598143049a03ac0a9855304da03bc0628357022e0f9a062c2a7004a2cbc1668fc081830fa40a18075058e054c2a980c112be08f2060c0c10286054c2a9862b043501d616380c1049a05341f4807501fa0fa40a181530aa603ac16380c9029a2e9c0c48045018a040467f8b8f032202cc126822501220c5c370826d1346145c0798c9921622162080c3e9029a050c12682c70182062403a81530aa64a6402285d9018a14a42ad822501fa1b8c04881e505e503f612e92e080eb2784241807481d7003c0d0824d01fa009206ac9e1058901be0bd810c80d701ac03781248107004c041857c819b003c00340c39f820092052c2b9066e0cf405280bd82e207da052c2b9067a0c6a007c26b04ca003c33b867b0cfe) (ReplayFast.packedGroup 6 0x50c2b4865104be19cc33f801d015201040e180bb04b501060208df71c823744127839c80831b2c8f08f608053008c0d6834b0ca200dc0228017034e0674009908d00160034014867304be19fc06880e5003a2ef43c187e1149e01042c785d50b6640fa020c5890baa044c2d881c31ec1005600b801507d2088200ac02303620054030401d9ca2355c06d8dea802b050c011857102ce005427d84c50265005600a802302ce16a42c385710ada067404c8143006e011400b81a702fe0574009804100a22424097806b003a19a47e0842b00e205ec17040718f86039c0ea406b8c121c740b640518026008c0ae819d02fe069c00b80150b52059c02085710286105c09340418ae215b431480cb0c120864020802500d61f8c7e0404180a2080417582e70081014616982d9008300846bc4015804606c401b8045002e069c0bf819d02ba004c030856d0ae216a40b380eb00e202cc00a834f0c1100562b68569002a007404980cb082e071c334839f004213fc08f80a30082367c6bb8d151a9634ec6968d871abe1cec37c818701f600d4028877911e61cca059c571098a14d431480b3073e11aa075c55b0d6a04ac28287cd0a520aec12640718ab601c407689b50d9203ac28240ed898a4c3408e827e81d7050c4c9815080e3156c294824d0d621824282801d132619a41504061964a053201bc023086e03ac01b80ed028606b42ab84370b4a12fc2a987be806f01c421b85a5006e018401180eb035a155c00b81a7033a0574009814d24ea135402e8fb9019e086439b86c9040101c601180eb035a10dc2d2817f00e10186030836c80e318942f9934680c301c4075802302fe10dc877853d00c211aa038c02301d606b400b8219046e12fc0ce80990aae10dc0d3817f02ba004c461805d0402442c8778147020e051406780710e6e1a34080866880bb01740c5857c81d7005c21b8679044102c61399023204e194c81240618b4a2fb2022c1c9002e08640308023034e05fc0ce815d002619fc0e4804480c3072400b8023034e067400981350cfe0862022c3e709ce02c468187431979005e0118191042a069c0bf815d029a011c375804503ca03ac416814d037e070400b80610b8a047487885331d6103ae1c981530a7214cc058c2dd2541011601181a7033a004c0f28045013f026404ec135010702f4039c25501d609ea022c013004606740d381e5029a011c0c8817f02ba01cc0e98cad008a169493a87ef006e3ee400882a70202160416b82f0808b008c0ce8013034e01cc65681d301e605340238005042a05fc0ae823d049a1ac402285290aa62752039c1e5000a0d52022c18d1f721f141ca82d7039d00de25f8b25126500b611680790089008e009814d008e020c11e802d1f72086c2b58022805b10d42a981b48047004c011814d008e020c11e8203031a018c9cf80cd045203d40f28005021e1fbc0db81f710ca2ddc3b28fb9097e134409e8533001e086c04f857306d601cc0558107013a10847e08037005a409a039c00f017a08a4139816301620be40398849021b0ae4082c33506620d42039c2f700e60e343e787d50f82177c19585190d1103ae1988b548107169413240459e2638a473d90231d663682011c045004619e40758013010608f2075c0230cf20114009823d01d6154c0824045804610d4339825f0cfe0112083c53f02860ad2022c49b02a614fc0a1821d0089008e0e88225086e10d41f4802280a7333c65e80db19a1008e009823d00a6008c03c822d00260534031824d034210ac81482b10049014e02180d900a62ddc9834023802608f40c68557029a011c08281b71f7215f45bb8023260d04162b580ff9f72086a075c10f02ae0732072ce3b1d1a036c6da40a39c4a39dc06d8d9c813b063432687230436073c2b5860e810706d40e6800d050d0126090814c805b18d461e402784ae15f2009c23b102e07940418189009216b43f7802d220a03fc0878149102e08ac516823503e6077c082801301460c2c013812d19b2182407540138452062411080e5002604e4083813b0a42045404e4105820a4134069410581fe05242ab830b0c52004c59884590afa4e7c302806481ff005c08c814e81d7073c15b80e0810700b488285ad0092043c40b8189010500b6016814c80cb178439b402d805a16b402488170456134c26c84d101d610dc00b90f10a664e7c1f4818903e208d40f781f303be0194598873726361782075c049005a005c878823b1809038e2f081da813b027407140c3819a08a2047ca1d02de2afa022c0d3024500c66c383e11fcd0086018818d011e1dcc094812b01fe14049978021216647dc99f857d020a01140c0862b018619fc139408b9e163fec7d287ea806302f4075808f0ee604ac28084f7000a004408290670bb2011c022803f0f8e08f410c803105f6022c1f48224806300442cd80310be616e430b84730d9a1ec2018c59b0bba00c413940eb8ee604ac08280bd00e21bd2074c7c705fd023e3b9812901fe050c002932f01a20034878407181d202f2036c08f00da043418f8c02803701c400d86571db1022e0ac808b06720c7c18e80eb1ed10606050825282c309ac0ac40e99f760c7c18e8f6e81cb12541144023802212fc358802280d301a419c40e39d0a3a043298e8281bf19bc22f81d0805f03942368229005e)) (q (ReplayFast.packedGroup 6 0x3dc02940cd8036004c11c820e8197026c00740c5803603148028fc70d9a0aaa062c01b018a3f7c77882b10d9a3f72062c01b05460aac3668f18817704ec17d40b98ca203c2022c651008902ce328830e816303a411440ad8ca20892054c65124310296328822081471944139402f8ca200ba04dc651042d023632882188113031411440858ca2035203fc1a9045101ee0cc822880af194402b40798ca2071203ac651035501ce042822880e319444f0406f8ca20b02035c6511da1017e32890e280bb194494d40558ca249b2027c6510999013633b8228809719d4114403b8ca2093201cc559126d00a600c85e11045003600680d08047025488d401b80360054011801b007208f430e8623029a004401488650076052c01f80e28077003c01481b107d2034c05e88e3020a01ba01cc01b002a08dc9bf402d801e0fa40694029801e00b400d8555002a00a40e88419088a18743118557029a00fc06c801907a601542f0884703f100b6016809907d2003c05e806f00630cd4012402d8036219429c85551f724e7c1f48015001e00a40e88419088a155c01680df08ba09cc11d81cf0432033c0dc831702f21b64100402d801e238c1f4805c8053006c00a862126fd006e00782170cf219fc162800f042e06641a5867d0cfe19e403a8009017208c471d8d2307c238ba007c00f003603d4123400f80360014007821301e603d40278011005209340164029809e079400d80f510ca051c00a937f254a18743118607029a042c05e8005001e07dc1098191006227ac2f28029039e01741a382b900721bbc15f803b059a237449d834305ee05d41218ab280771ec4026869321ee0372018c01b002a4dfc311861d0ace013c0f280f501e621940a38555254a181c0a6810b017a4e7c002800f042608a40fb819108da15d4633803100be15f402e834705720374377884109fe249431b85cf16a100c605e86310b8619744188cb7006201ac1a2804b007604d4039406b8b8602f414f82b902361bbc06e854d00ba1bfa018c0bd056e073c018810900e5017e1ea87270b9206f40e7405d821a02f201dd0b90e3200c60188fea801f00ec007804f80360054011c23b26fd003e002801b007600542e58213045207dc0c880f503ca21949cf937f0a7214cc2cd8237038a098c1b5800f0aea008c36d86cd1d3613fc1a8804f14922842011c107004500ee02e801b042606140f9803a80bb006c07a80090426064421c859b10f611fc1b581f3125a0bfc157886b02860292029c013011101160d588050b7218f44e3805d041d010e2948535087d006e2aa890700362f8402f8045019a08a402181e508fe123c76c4043819a06142aa814d102a014c21f401b902a006c2aa8043087d01962a48f2105ed010e0a6824700a5006e02180cd045215544098865029a20540a3843f254a006c029405f8aaa169401540458aaa01140b4802a808b1554022890680bb004c11e40458aaa00ac219819b032a010c06680050aaa4e7c432814d00a6003c29c8533028a130c0c280fd026e0a4c09d800719561cdc1598140808703342aa804310ca2054602843f0be616940ca8137008a001c11380810af21ffa022c539019a3b4402e8314808703342aa80430832441c21f85f30b4a215c0f28865008a0532021c0cd0aaa15e40d58805008616e44f585fd0a19010e032806b019a15e40d5864b0e2e010c768800510ca05340038147180a011c06b805f00b617cc08881b68087010c432814d036e13440ed406b80ca03340d5857900d621940a687ff180a01fc2f9804480d7019406681ab0452109404c806b1b6240bc71b85cd0b9e01c443f807a80e3004c056858b1e3101ae066848f045101962aa802a80c30f4c063846480a7005449585a500a221940f2804500a5017600c806480a7066c2aa8120808b14cc29c8047036e1344008852100ca001c2f0808c8083155497c8bc1083213e402f83d1019e143404d814700b21a3c3798045017a01e402040518aaa187420d404990460362022c5410e2a08b2020cfb71fd20c847c5403783b6054a014c5670e15008e71490271b423d5c7898ee31f250076198816a802f163c17a4015808a005c17e8013004606740bf81a7002e00dc00a819b0aa612fc11e825f04420074100805d21de155c29e853f0fce11aa00ec023002a00dc12f81a70aa60c5c8268229002608f42a9939f16ea073c15b80b0802b008c00a801d0362018200ec0150052005c11084350091005600e8015002600dc2b580ff047900560118169002e08840098037043208f40298015034e05fc0ce815d0a5601ac23589090082014407040418026005400b8023034e05fc0ce815d008101ae2b5933e80a701ac0a68013006e08f402980150c0217fc00780170046067437581b101a60382035c013006e16a411e821b001a051c432908c80a7014c00a85a90052005c00982190566156401181a702fe06740ae81cf125a0b5c28282e90401014e2d48029002e086400a8023034e05740ee824d0c75014615b882d062e0862020c5570566073c38c8c4300a6116c16b8f62803b0054022801704be0bba00ac037008a008c0d3819d0026005401485a9003a0104328867f201640f481c8db50c2619cc81d40418cfe3c7200ec023002a00a42d4856b006e011400b819d0026007499f8222803b) (ReplayFast.packedGroup 6 0x1141858505029a00fc4c94017804a002400f800d0db61b740a6892d0216001405081e505c602f400f81e508da0cec00b80350476007404640178586023a006c009001a001419d80250142006436d86dd0056005c01384c101b9009e021808c802f007c0a69149125a01b417c807b03ca264c08e81a3054e040c27280bd068a1c64377838d109a018a006c17b0011002e026842e8013006401286db0dba1b24004800d0142004401c8177005e013403b8017097e234c26f811b002a002c0134017801200340bb802f002e0a02006c17704a100260028351000a00240248171005d00260068005004a1b2436e86db0142004400c8017001208440b88280801312fc469857d0102095c0048014802f010400b407780e201da006c005010a0232005c00d001616b40414085808601342878c110179020e000903105623c5203dc047007e056203bc33f000100960128099066a02f2028c081017500d607a88488033053436a86d10dae01440ad8035098a12fc9cb8018806b1b5c36886c5006a014436a8085014e1b4436a86d70d8a00d404280770b46014403d809505c6027a03dc087012501de36b86d10d8a00d402886d500ee014c03d801b05c6025409a80832172022a03dc6d100a21b54053407780a21b5436880a70da21b5403b804b00f61b5c362803500a2006c171809d012b001407a84270119021e01f8823010d01de31584d70da215cc2bd86d70d8a014436a8077012a029e0f281fb0127011404940958022046c1538c6702a63ee4083829a80ef079c0924045814a011201ac20725c1004e07a8035206601ac81990051c6e0794077814d1d0e00fc04a8013046a3c644578297048a3efa009d0331c6e3e7411e85ef00264b8481581bb040900d607a90051c6e01c411b823b01de3e7478c8e87012e00d405387570ea642443178319017e40dc81a85a300a5013e2d2804f00a604fa022c09b002a0c2c03b400f808a003a050c0a1001d0196032800e803b0074007400b8016043a052c00b015a003a051c00f001602a204dc00f00160292049c161001d0236005828e810b002c042800e8113064c007407f832e003a03dc0ab001d01e60be800e80eb01e40074071801601c400740738d5e003a037cf21001d01b60058b1a80d7003c005806e80d31aec007406788aa003a02fc00b00be003a031d365001d0176007800b00b90156007800b00a9013e027800e80b741740074059926a003a02bd0e5001d014e007800b23f9014600586ea809b182c007404b801611d4007404980160a72021c485001d0106244800e807712340074039892a003a017c00b04d100b60058af0805700ec00740218cc2003a00fc00b001e01c40cf401b811a003e0618177001d006627c8cbd1a020924681400f816e030c007910b02f6002c061826904ce0a0424580178f660b0a007c0c3001e05cc0f0400f82f6030a006c00b11dd002619f80088017010c039800f011a002c0e4800f001a00b4017801707d2007a00bc0430032006c21283c91c6e40bc02982371e32005c7ce401f8aaa006c015801f032a066c2aa81f8803f006c0218051001600640a68063008e20549cf892b0146188c0e781a5062e1ab2006c01b008601442aa81c90016003c2ab92f902aa2f0488383e909260f4c31180cf003e010400784930086006400d8425079238dc8178053046e173478c82f51f39002e021801b001e01ac005800d0076011438b8053011a1c940fd80430036003c2aa814d007e00845bb881510ca3ee411e843f0a720bb431181a50092456c0c18038801b006c0068019205e38dc021800f084a014c0468f19039200d42c7803305ea1e047ce90a5074a02ba006c495001d002e006800b0299003602180190036003c00980cd02c20114034400b8032006c0058137045e04e405c400b8016003c00d800d00960fa43c9841901a5012e00d804a801b003c249806b00360034025c047036e169475d8074801b1554006400b801e124c0358043003612fc2a883b90a2a004402586a300c627b421f800d0c3a179420e841901a6002c2f085c10c11012e0078493002214541dc84bf00d6010c00c801b001e01442f086e10166011402c80bd04661934036400d8032006c0078c0b087e06bc033853d01b6075a005c00b0019011638c803a8087003c04d80f70036022402181f1003602240584043801e026c03d801900360564181804d09220302014c17302ee0782011c17704cd006600c801b13d900660258019001e07f4046401980fe006c00780230142024c028801903fe011402b815f0086083c6ad859b007e00a4043405783fe08740074045801e08740b240198036003c619807f001e023404980230aaa01fc05e801b001e04c42498045220e08dc00c92f900ae1c6403640198aaa006c04991070b36106421f807f001e014401180a107d2219429c8147019e002c00c805b07a617847624045805a006c049807f02620114068800f0926031405a4093801e03dc0ff8246804701fc007849501a201fc00d800f1fbe031478c80931d0e032c01181c90119008e00d84251c6e00d401191ec8127006c0688f19084a045c7ad81cb01aa014471b803523da1e048528387015e3e74049821a81ab1ff410f40a18ab200ea03fc01b0096034411e80a1125501ce00d807f00e5034600d800f03e6))) (q (q (ReplayFast.packedGroup 4 0x6c02585f70afe014c23680130146147c011857d01b9008e063928480370024236804d001a000400985a30b36001c00b81370a2a03743d9851e801b003400140138482000a008c17b0007000c0098011000e05dc048801b22160a0200dc009017a1bbc001803b23a22024012807d026d004e01480028023008c001c003000a00b40f282f68007002400280bd0392151c02080130d6203e402686ef000e009c008806f004a47440fa80dd102a01fc2be8003031e0182009c013003500b605e807100d603240004027801201340328136804b002402680410a8e20244068cb710661bec03992fe803b1ac402a401b85b60982009c7030056004c05e80310111004e0098266803320cc02d4013802605dc002401380260ae4004817100ce0a0a009c70302e200240f6802b008205dc0098019010a078a00cc009026e063c0d9804f00ad002600c817b00120066002808c802f1b9c37186b1005500260bb802e800f00240bd80070012001400b82f90012001c27f80790179005e0ba802c801b0cc405e4007804a002419d86c9001a006400f88d3002a001c15381e503f630ca003c019004a1b2400684df11a6011c004801f002a1b742a980a100220c5c00d8037097e15f439b8006801b009436e80250012007c00680170db6028449680a50136) (ReplayFast.packedGroup 3 0x33cc03a8aba801f000c0048015009a0034000805d003e005c00c9005046e004c19c91471efe2aec7a3800f047e3fa2009c0090006003400a80191ffa0134000801f04763c042c782371efe385404b90050056005c00983a10b4a002c029801d0fa22aec1a2838d03b20c0417781e9186500660208008802f002402080030012001c00a804d001a000400f8fc71ffa08dc11d8f7f1c2a3c0404b81d90066163c3bc83010c5e082410680590be2006442940158022002400180150b9611b403480bc802b008c0018009009a0034000801b0096007c003857f002a04dc00b80510afa18aa011c009029a042c026800d0002)) (q (ReplayFast.packedGroup 1 0x17ac2fc8013000e0064802806900423dfc7e386cd0476082c41882ab1e021e5401e800a80270024026800d0002003c02f85f90b36014c00a804119e2) (ReplayFast.packedGroup 0 0x22001415c80030012007c026800d0002005400785cb00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27937 : (runProg 6 (evenMask 217) (s27937,get4 s27937 0) p27937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h76 h78 h87 h88 h90 h93 h94 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7784 u94 94),(R u1 Z3 1)⟩,⟨Z1039,(R Z4927 u76 76),Z1039,Z1039⟩,⟨Z1880,(R Z5573 u87 87),Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R Z6965 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z174,(R Z4056 u76 76),Z174,Z174⟩,⟨Z1276,(R Z5012 u76 76),Z1276,Z1276⟩,⟨Z2059,Z5753,Z2059,Z2059⟩,⟨Z2887,Z7158,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),(R Z4514 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R Z6650 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3183,(R Z7455 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4792,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1623 u87 87),(R (R Z5420 u87 87) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7600 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7808,(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4950 u76 76) u126 126),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R Z5608 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2776,(R Z7010 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R (R Z5034 u76 76) u126 126),Z1317,Z1317⟩,⟨Z2082,Z5839,Z2082,Z2082⟩,⟨(R Z2972 u60 60),Z7217,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4576,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,(R Z5308 u126 126),Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z6729 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3260,Z7484,Z3260,Z3260⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4824 u87 87) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,Z5444,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z6862 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,(R Z7629 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R Z7851 u64 64),(R u65 Z64 65)⟩,⟨Z1160,(R (R (R Z4968 u76 76) u87 87) u93 93),Z1160,Z1160⟩,⟨(R Z1992 u70 70),(R Z5649 u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2818,(R (R Z7035 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨Z328,(R Z4262 u90 90),Z328,Z328⟩,⟨Z1365,Z5204,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6042 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3079 124),(R Z7292 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4738 u76 76) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1540 u14 14),(R Z5333 u87 87),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2328 109),Z6779,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R Z7530 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z984 u87 87),Z4848,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1780,(R Z5471 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z6887 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R Z7732 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1241 88),(R (R Z4990 u76 76) u90 90),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,Z5694,Z2038,Z2038⟩,⟨(R (R Z2866 u24 24) u64 64),Z7104,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4379 u87 87) u93 93),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1398,(R (R Z5224 u87 87) u93 93),Z1398,Z1398⟩,⟨Z2206,Z6332,Z2206,Z2206⟩,⟨(R u124 Z3099 124),(R Z7422 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z764,(R Z4773 u93 93),Z764,Z764⟩,⟨Z1586,(R (R Z5371 u93 93) u126 126),Z1586,Z1586⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R Z7565 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1017,Z4872,Z1017,Z1017⟩,⟨Z1853,(R Z5526 u87 87),Z1853,Z1853⟩,⟨(R u124 Z2668 124),(R Z6939 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3641,(R Z7762 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7788 u94 94),(R u1 Z18 1)⟩,⟨Z1063,(R Z4933 u76 76),Z1063,Z1063⟩,⟨Z1884,(R Z5583 u87 87),Z1884,Z1884⟩,⟨Z2736,(R (R Z6970 u64 64) u70 70),Z2736,Z2736⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4068 u76 76) u87 87),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1304 u90 90),(R Z5017 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2063 48),(R Z5759 u126 126),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R u113 Z2924 113),Z7163,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z455,(R Z4540 u93 93),Z455,Z455⟩,⟨Z1427,(R Z5267 u93 93),Z1427,Z1427⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6716 u70 70),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7459 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4799 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1631 16),(R (R Z5429 u87 87) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),(R Z6849 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R (R Z7604 u64 64) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R Z7817 u64 64),Z35⟩,⟨Z1105,(R Z4954 u76 76),Z1105,Z1105⟩,⟨Z1956,(R Z5613 u90 90),Z1956,Z1956⟩,⟨Z2783,(R (R Z7015 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z269 u14 14),Z4196,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1321,(R Z5046 u76 76),Z1321,Z1321⟩,⟨Z2091,Z5859,Z2091,Z2091⟩,⟨Z2999,(R Z7239 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,(R Z5316 u93 93),Z1489,Z1489⟩,⟨(R u109 Z2314 109),Z6735,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3295 124),Z7494,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4828 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R Z5455 u93 93),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7696 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R (R Z4973 u76 76) u87 87),Z1164,Z1164⟩,⟨Z1996,(R (R Z5661 u93 93) u126 126),Z1996,Z1996⟩,⟨(R Z2836 u87 87),Z7074,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z335,Z4322,Z335,Z335⟩,⟨Z1383,(R Z5209 u90 90),Z1383,Z1383⟩,⟨Z2175,(R (R Z6068 u70 70) u94 94),Z2175,Z2175⟩,⟨(R u124 Z3085 124),Z7403,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4742 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1574,(R Z5340 u90 90),Z1574,Z1574⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z6784 u94 94),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3352,(R Z7534 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z989,(R Z4855 u93 93),Z989,Z989⟩,⟨(R u43 Z1789 43),Z5490,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z6893 u70 70),Z2626,Z2626⟩,⟨Z3601,(R Z7736 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z147,(R Z3974 u76 76),Z147,Z147⟩,⟨(R u88 Z1245 88),(R Z4995 u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2047,(R Z5708 u93 93),Z2047,Z2047⟩,⟨Z2871,(R Z7139 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z366,(R Z4408 u87 87),Z366,Z366⟩,⟨Z1403,(R Z5235 u90 90),Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R Z6348 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3103 124),Z7442,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4778,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,Z5376,Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z6808,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,Z7583,Z3412,Z3412⟩⟩,⟨⟨(R u88 Z1021 88),Z4882,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1863,(R (R Z5532 u87 87) u93 93),Z1863,Z1863⟩,⟨Z2677,(R Z6943 u70 70),Z2677,Z2677⟩,⟨Z3680,(R Z7770 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R (R Z7793 u64 64) u94 94),(R u65 Z22 65)⟩,⟨Z1068,(R (R Z4938 u76 76) u87 87),Z1068,Z1068⟩,⟨Z1888,(R Z5590 u90 90),Z1888,Z1888⟩,⟨Z2754,(R (R Z7001 u70 70) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4080 u76 76) u93 93),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1309,(R Z5022 u76 76),Z1309,Z1309⟩,⟨(R u48 Z2067 48),(R Z5766 u126 126),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2942,(R Z7169 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z475,Z4554,Z475,Z475⟩,⟨(R Z1437 u60 60),Z5271,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6721 u70 70),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R Z3237 u47 47),Z7465,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z883,Z4803,Z883,Z883⟩,⟨Z1658,(R Z5434 u90 90),Z1658,Z1658⟩,⟨(R u49 Z2528 49),(R Z6853 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,Z7609,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z7838,(R u1 Z39 1)⟩,⟨Z1115,(R Z4958 u76 76),Z1115,Z1115⟩,⟨Z1970,(R Z5625 u90 90),Z1970,Z1970⟩,⟨Z2787,(R Z7022 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R Z273 u14 14),Z4214,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1325,Z5193,Z1325,Z1325⟩,⟨Z2098,(R Z5994 u94 94),Z2098,Z2098⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7253,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4624,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1523,Z5320,Z1523,Z1523⟩,⟨(R u109 Z2320 109),Z6743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7514,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z958,(R (R Z4836 u90 90) u126 126),Z958,Z958⟩,⟨Z1770,(R Z5460 u93 93),Z1770,Z1770⟩,⟨Z2575,(R Z6873 u64 64),Z2575,Z2575⟩,⟨Z3572,(R Z7702 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,(R (R Z4979 u76 76) u90 90),Z1168,Z1168⟩,⟨(R Z2018 u47 47),Z5665,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(R Z7081 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u87 87),Z4340,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨Z2196,(R Z6166 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3091 124),Z7412,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4747 u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,(R Z5345 u90 90),Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z6788,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R (R Z7538 u64 64) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z997,Z4860,Z997,Z997⟩,⟨(R u107 Z1827 107),(R (R (R Z5510 u87 87) u90 90) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2649 u60 60),(R (R Z6900 u64 64) u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3615,(R (R Z7740 u64 64) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,(R Z3996 u87 87),Z161,Z161⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z5001 u76 76),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u48 Z2051 48),(R Z5721 u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u88 Z2875 88),(R (R Z7144 u64 64) u94 94),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z386,(R (R Z4462 u90 90) u126 126),Z386,Z386⟩,⟨Z1409,(R Z5239 u90 90),Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z6578 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),Z7447,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4784,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1594,Z5382,Z1594,Z1594⟩,⟨(R u113 Z2510 113),Z6813,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,(R Z7588 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u88 Z1027 88),Z4900,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1869,(R (R Z5541 u87 87) u93 93),Z1869,Z1869⟩,⟨(R u49 Z2694 49),(R (R Z6950 u70 70) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3686,(R (R Z7775 u64 64) u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,Z7798,(R u65 Z26 65)⟩,⟨(R Z1093 u93 93),(R Z4942 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1918 109),(R (R Z5599 u90 90) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2763,(R (R Z7005 u70 70) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z206 1),(R Z4092 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1313,(R Z5028 u76 76),Z1313,Z1313⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨Z2965,(R Z7193 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z492 78),Z4562,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1457 124),Z5286,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2300 45),(R Z6725 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3246,(R Z7478 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z905,(R Z4814 u87 87),Z905,Z905⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5439 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z6857,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3525,Z7618,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7845 u64 64),(R u1 Z43 1)⟩,⟨Z1128,(R (R Z4964 u76 76) u126 126),Z1128,Z1128⟩,⟨Z1983,(R Z5634 u90 90),Z1983,Z1983⟩,⟨Z2807,(R Z7027 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z321,(R Z4248 u126 126),Z321,Z321⟩,⟨Z1330,(R Z5197 u93 93),Z1330,Z1330⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6012,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7261 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4734 u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,⟨(R u109 Z2324 109),(R Z6755 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7525,Z3321,Z3321⟩⟩,⟨⟨Z970,Z4841,Z970,Z970⟩,⟨Z1774,Z5465,Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z6879,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3581,Z7708,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,(R (R Z4984 u76 76) u90 90),Z1174,Z1174⟩,⟨Z2026,Z5676,Z2026,Z2026⟩,⟨Z2852,Z7090,Z2852,Z2852⟩⟩,⟨⟨Z353,(R (R Z4370 u87 87) u90 90),Z353,Z353⟩,⟨Z1393,(R Z5220 u126 126),Z1393,Z1393⟩,⟨Z2201,Z6296,Z2201,Z2201⟩,⟨(R u124 Z3095 124),Z7417,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨Z1582,(R Z5352 u93 93),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6793,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,Z7552,Z3378,Z3378⟩⟩,⟨⟨Z1004,(R Z4866 u126 126),Z1004,Z1004⟩,⟨Z1840,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R Z6935 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3632,(R Z7753 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,Z4010,Z165,Z165⟩,⟨Z1255,(R (R Z5006 u76 76) u93 93),Z1255,Z1255⟩,⟨Z2055,(R (R Z5730 u93 93) u126 126),Z2055,Z2055⟩,⟨(R u88 Z2882 88),Z7149,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z406,(R Z4472 u93 93),Z406,Z406⟩,⟨Z1413,(R Z5246 u90 90),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3176,Z7451,Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4788 u93 93),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1617,Z5399,Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7596 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1031,(R (R Z4923 u76 76) u87 87),Z1031,Z1031⟩,⟨Z1876,(R Z5560 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z6960 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,(R Z7779 u94 94),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7785 u94 94),(R u1 Z4 1)⟩,⟨Z1042,(R Z4928 u76 76),Z1042,Z1042⟩,⟨Z1881,(R (R Z5575 u87 87) u126 126),Z1881,Z1881⟩,⟨(R u113 Z2726 113),(R Z6966 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z177,(R Z4060 u76 76),Z177,Z177⟩,⟨Z1278,(R Z5013 u76 76),Z1278,Z1278⟩,⟨(R u48 Z2060 48),Z5754,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2893,Z7159,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),(R Z4516 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R Z5258 u93 93),Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R Z6686 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R Z7456 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5421 u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),Z6844,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7601 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7811 u64 64),(R u65 Z31 65)⟩,⟨Z1102,(R Z4951 u76 76),Z1102,Z1102⟩,⟨Z1939,(R Z5609 u90 90),Z1939,Z1939⟩,⟨Z2779,(R Z7011 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4116 u76 76) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1318,(R Z5035 u76 76),Z1318,Z1318⟩,⟨Z2085,Z5842,Z2085,Z2085⟩,⟨(R u124 Z2975 124),(R Z7218 u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4582 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,(R Z5313 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R (R Z6730 u64 64) u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3261,(R Z7485 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z931 u90 90),(R Z4825 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,Z5448,Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,(R Z7688 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7852 u64 64),(R u65 Z65 65)⟩,⟨Z1161,(R (R Z4969 u76 76) u87 87),Z1161,Z1161⟩,⟨(R Z1993 u70 70),(R Z5653 u93 93),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2821,(R (R Z7036 u64 64) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z330,Z4284,Z330,Z330⟩,⟨Z1371,(R Z5206 u126 126),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6044 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3080 124),Z7398,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4739 u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1545 u14 14),(R Z5336 u87 87),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨Z2329,Z6780,Z2329,Z2329⟩,⟨Z3328,(R Z7531 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u87 87),(R Z4849 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1781,Z5472,Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z6888 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7733 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),(R (R Z4991 u76 76) u93 93),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2043,(R Z5696 u126 126),Z2043,Z2043⟩,⟨Z2867,Z7118,Z2867,Z2867⟩⟩,⟨⟨Z360,(R (R Z4380 u87 87) u93 93),Z360,Z360⟩,⟨Z1399,(R Z5225 u87 87),Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z6334,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3100 124),Z7434,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z767,Z4774,Z767,Z767⟩,⟨Z1587,(R Z5372 u93 93),Z1587,Z1587⟩,⟨(R u49 Z2492 49),Z6801,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3388,Z7578,Z3388,Z3388⟩⟩,⟨⟨Z1018,Z4876,Z1018,Z1018⟩,⟨Z1856,(R Z5528 u87 87),Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R Z6940 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3654,Z7764,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7790 u64 64) u94 94),(R u65 Z19 65)⟩,⟨Z1064,(R (R Z4935 u76 76) u126 126),Z1064,Z1064⟩,⟨Z1885,(R (R Z5586 u87 87) u126 126),Z1885,Z1885⟩,⟨Z2748,(R (R Z6983 u70 70) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z190,(R (R Z4070 u76 76) u90 90),Z190,Z190⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5019 u76 76) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u48 Z2064 48),Z5760,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R u113 Z2928 113),Z7164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R Z4546 u93 93) u126 126),Z459,Z459⟩,⟨Z1430,Z5268,Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R Z6717 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7460 u64 64) u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4800 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1637 16),(R Z5430 u87 87),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2524 49),(R Z6850 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7606,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7822 u64 64),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z4955 u76 76) u93 93),Z1112,Z1112⟩,⟨Z1959,(R (R Z5615 u90 90) u126 126),Z1959,Z1959⟩,⟨(R Z2784 u126 126),(R Z7016 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z270,(R Z4200 u87 87),Z270,Z270⟩,⟨Z1322,(R (R Z5052 u76 76) u126 126),Z1322,Z1322⟩,⟨Z2094,(R Z5871 u126 126),Z2094,Z2094⟩,⟨(R u43 Z3018 43),Z7246,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,Z5317,Z1490,Z1490⟩,⟨(R u109 Z2315 109),(R Z6739 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3297 124),Z7497,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z936,(R Z4830 u90 90),Z936,Z936⟩,⟨Z1756,(R Z5456 u93 93),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7697 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1165,(R (R Z4975 u76 76) u87 87),Z1165,Z1165⟩,⟨Z2003,(R Z5662 u93 93),Z2003,Z2003⟩,⟨(R Z2837 u87 87),Z7077,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z341,(R Z4326 u93 93),Z341,Z341⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨Z2176,(R Z6086 u70 70),Z2176,Z2176⟩,⟨(R u124 Z3087 124),Z7406,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4743 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,(R (R Z5341 u90 90) u93 93),Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z6785,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R Z7535 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z991,(R (R Z4857 u93 93) u126 126),Z991,Z991⟩,⟨(R u107 Z1815 107),Z5498,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z6896 u70 70),Z2628,Z2628⟩,⟨Z3610,(R Z7737 u94 94),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u76 76),Z158,Z158⟩,⟨(R u88 Z1246 88),(R Z4996 u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2048,(R (R Z5715 u93 93) u126 126),Z2048,Z2048⟩,⟨Z2872,(R Z7140 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4426 u90 90) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1404,(R (R Z5236 u90 90) u93 93),Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z6384,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3104 124),(R Z7443 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z775 u80 80),Z4780,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1591,Z5378,Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R Z6809 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3413,Z7584,Z3413,Z3413⟩⟩,⟨⟨(R u88 Z1022 88),Z4885,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1864,(R (R Z5536 u87 87) u93 93),Z1864,Z1864⟩,⟨Z2681,(R (R Z6945 u64 64) u70 70),Z2681,Z2681⟩,⟨Z3682,(R Z7771 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R (R Z7795 u64 64) u94 94),(R u65 Z23 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4939 u76 76) u90 90),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1889,(R Z5594 u90 90),Z1889,Z1889⟩,⟨Z2756,(R (R Z7002 u70 70) u94 94),Z2756,Z2756⟩⟩,⟨⟨Z194,(R Z4082 u76 76),Z194,Z194⟩,⟨Z1310,(R Z5023 u76 76),Z1310,Z1310⟩,⟨Z2068,(R Z5784 u126 126),Z2068,Z2068⟩,⟨Z2946,Z7189,Z2946,Z2946⟩⟩,⟨⟨(R Z480 u14 14),Z4556,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1438 u60 60),Z5273,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2270 107),(R (R Z6722 u70 70) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3239,(R Z7467 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z894,Z4805,Z894,Z894⟩,⟨(R u88 Z1660 88),(R Z5435 u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2529 49),(R Z6854 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3519,(R Z7611 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R Z7839 u64 64),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),(R Z4959 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,(R Z5626 u90 90),Z1975,Z1975⟩,⟨Z2795,(R Z7023 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨Z1326,(R Z5194 u87 87),Z1326,Z1326⟩,⟨(R Z2099 u112 112),(R Z5996 u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7255,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4636,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1524,Z5321,Z1524,Z1524⟩,⟨(R u109 Z2321 109),Z6744,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z7521 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z959,(R Z4837 u90 90),Z959,Z959⟩,⟨Z1771,(R (R Z5462 u93 93) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R Z7703 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z4980 u76 76) u90 90) u93 93),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2020 u47 47),Z5666,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2841,(R Z7086 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u87 87),Z4356,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨(R u124 Z3092 124),Z7413,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R Z4749 u76 76) u126 126),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1579,(R Z5348 u90 90),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6789,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3372,Z7541,Z3372,Z3372⟩⟩,⟨⟨Z998,Z4861,Z998,Z998⟩,⟨(R u107 Z1828 107),(R (R Z5511 u87 87) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u60 60),(R (R Z6908 u70 70) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3617,Z7744,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,(R Z4000 u90 90),Z162,Z162⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z5002 u76 76) u93 93),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2052,(R (R Z5723 u93 93) u126 126),Z2052,Z2052⟩,⟨(R u88 Z2876 88),Z7146,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4463 u90 90) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1410,(R Z5240 u90 90),Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R Z6580 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),Z7448,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4785 u87 87),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1604,Z5383,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6814,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7589,Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4903 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1873,(R Z5542 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R Z6951 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3690,(R Z7776 u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7799,(R u65 Z27 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4944 u76 76),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1924 109),(R (R Z5601 u90 90) u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2764,(R (R Z7006 u70 70) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),(R Z4096 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1314,(R Z5029 u76 76),Z1314,Z1314⟩,⟨Z2078,Z5819,Z2078,Z2078⟩,⟨(R Z2968 u60 60),Z7200,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u78 Z503 78),Z4566,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5288,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2301 45),(R Z6726 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3252,Z7479,Z3252,Z3252⟩⟩,⟨⟨Z906,(R (R Z4815 u87 87) u93 93),Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5441 u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z6858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,Z7619,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R Z7847 u64 64),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),(R Z4965 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1986,(R (R Z5636 u90 90) u126 126),Z1986,Z1986⟩,⟨Z2810,(R (R Z7030 u64 64) u70 70),Z2810,Z2810⟩⟩,⟨⟨Z322,Z4252,Z322,Z322⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6013,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3042 107),(R Z7263 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z589,(R Z4735 u76 76),Z589,Z589⟩,⟨Z1532,(R Z5328 u87 87),Z1532,Z1532⟩,⟨(R u109 Z2325 109),Z6756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,Z7526,Z3322,Z3322⟩⟩,⟨⟨Z971,Z4843,Z971,Z971⟩,⟨Z1775,Z5466,Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R Z6880 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3582,(R Z7711 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1238 88),(R (R Z4985 u76 76) u90 90),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2028,Z5681,Z2028,Z2028⟩,⟨(R Z2861 u64 64),(R Z7098 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,(R Z4374 u87 87),Z354,Z354⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2202,Z6306,Z2202,Z2202⟩,⟨(R u124 Z3096 124),Z7418,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z730 16),(R Z4770 u87 87),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1583,Z5353,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6796,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3380,(R Z7556 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1005,Z4867,Z1005,Z1005⟩,⟨Z1849,(R (R Z5520 u87 87) u90 90),Z1849,Z1849⟩,⟨(R u124 Z2662 124),(R Z6936 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,Z7754,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z166,Z4012,Z166,Z166⟩,⟨Z1260,(R (R Z5008 u76 76) u93 93),Z1260,Z1260⟩,⟨Z2056,(R Z5734 u93 93),Z2056,Z2056⟩,⟨(R u88 Z2884 88),(R Z7151 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4474,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5247 u93 93),Z1414,Z1414⟩,⟨(R u107 Z2234 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3179 u64 64),(R Z7452 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4789,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5417 u126 126),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),Z6837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7597 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1032 88),(R (R Z4924 u76 76) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1877,(R Z5562 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z6961 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3712,(R (R Z7781 u64 64) u94 94),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7786 u64 64) u94 94),(R u1 Z8 1)⟩,⟨Z1044,(R Z4929 u76 76),Z1044,Z1044⟩,⟨Z1882,(R Z5576 u87 87),Z1882,Z1882⟩,⟨Z2731,(R Z6967 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z186,(R Z4062 u76 76),Z186,Z186⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5014 u76 76),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2061,Z5755,Z2061,Z2061⟩,⟨(R u49 Z2902 49),Z7160,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4520 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5264 u93 93),Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R Z6688 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3226,(R Z7457 u94 94),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4797 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z5424 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R Z6847 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7602 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R Z7814 u64 64),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z4952 u76 76) u87 87),Z1103,Z1103⟩,⟨Z1943,(R Z5610 u90 90),Z1943,Z1943⟩,⟨(R Z2781 u126 126),(R Z7012 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z263,(R Z4120 u76 76),Z263,Z263⟩,⟨Z1319,(R Z5038 u76 76),Z1319,Z1319⟩,⟨Z2087,(R Z5848 u126 126),Z2087,Z2087⟩,⟨(R u124 Z2986 124),Z7220,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4584 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1487,(R Z5314 u90 90),Z1487,Z1487⟩,⟨(R (R u45 Z2312 45) u47 47),Z6733,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3262,(R Z7488 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z932,(R Z4826 u90 90),Z932,Z932⟩,⟨Z1753,(R Z5452 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6865,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3557,Z7694,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1162,(R (R Z4970 u76 76) u87 87),Z1162,Z1162⟩,⟨(R Z1994 u70 70),(R Z5657 u93 93),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2827,Z7050,Z2827,Z2827⟩⟩,⟨⟨Z331,(R Z4314 u87 87),Z331,Z331⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6058 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3082 124),Z7401,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4740 u76 76) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R (R Z5338 u87 87) u126 126),Z1572,Z1572⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6782,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3337,(R Z7532 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z986,(R Z4851 u93 93),Z986,Z986⟩,⟨Z1782,Z5473,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z6891 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,(R Z7734 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R u88 Z1243 88),(R Z4992 u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2044,(R Z5703 u126 126),Z2044,Z2044⟩,⟨Z2869,Z7134,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z362 16),(R Z4382 u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1400,(R Z5228 u87 87),Z1400,Z1400⟩,⟨(R u43 Z2213 43),Z6336,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3101 124),(R Z7435 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4775,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,Z5373,Z1588,Z1588⟩,⟨(R u49 Z2495 49),Z6802,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3390,(R Z7579 u94 94),Z3390,Z3390⟩⟩,⟨⟨Z1019,Z4879,Z1019,Z1019⟩,⟨Z1859,(R (R Z5530 u87 87) u126 126),Z1859,Z1859⟩,⟨(R u124 Z2672 124),(R Z6941 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3672,(R Z7765 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7791 u94 94),(R u65 Z20 65)⟩,⟨Z1065,(R Z4936 u76 76),Z1065,Z1065⟩,⟨Z1886,(R (R Z5587 u90 90) u93 93),Z1886,Z1886⟩,⟨Z2749,(R (R Z6992 u70 70) u94 94),Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4072 u76 76) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1306 u93 93),(R Z5020 u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2065,Z5762,Z2065,Z2065⟩,⟨(R u113 Z2934 113),(R Z7166 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z463,(R (R Z4548 u93 93) u126 126),Z463,Z463⟩,⟨Z1434,Z5269,Z1434,Z1434⟩,⟨(R u43 Z2246 43),(R Z6718 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7463,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4801,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5431 u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6851 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7607,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7829 u64 64),(R u1 Z37 1)⟩,⟨Z1113,(R Z4956 u76 76),Z1113,Z1113⟩,⟨Z1962,(R Z5616 u90 90),Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z7018 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4204 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1323,(R Z5053 u76 76),Z1323,Z1323⟩,⟨(R Z2096 u112 112),Z5972,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u43 Z3019 43),(R Z7247 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4596,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1520,Z5318,Z1520,Z1520⟩,⟨(R u109 Z2316 109),Z6740,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3299,(R Z7500 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z941,(R Z4832 u90 90),Z941,Z941⟩,⟨Z1768,(R Z5457 u93 93),Z1768,Z1768⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,(R Z7700 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1166,(R (R (R Z4977 u76 76) u87 87) u126 126),Z1166,Z1166⟩,⟨Z2006,Z5663,Z2006,Z2006⟩,⟨(R Z2838 u87 87),Z7078,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z344,Z4330,Z344,Z344⟩,⟨Z1387,(R Z5211 u93 93),Z1387,Z1387⟩,⟨Z2177,(R Z6088 u70 70),Z2177,Z2177⟩,⟨(R u124 Z3089 124),Z7407,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R Z4744 u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1576,(R Z5342 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2335 45),Z6786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,(R Z7536 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z992,(R Z4858 u93 93),Z992,Z992⟩,⟨(R u107 Z1818 107),(R Z5508 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2640,(R Z6897 u70 70),Z2640,Z2640⟩,⟨Z3613,(R Z7738 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,⟨(R u88 Z1247 88),(R Z4998 u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2049,(R Z5716 u93 93),Z2049,Z2049⟩,⟨(R u88 Z2873 88),(R Z7141 u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4430 u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1407,(R Z5237 u90 90),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R Z6416 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),(R Z7444 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z776,(R Z4782 u126 126),Z776,Z776⟩,⟨Z1592,(R Z5380 u126 126),Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z6811,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3417,Z7585,Z3417,Z3417⟩⟩,⟨⟨Z1025,Z4893,Z1025,Z1025⟩,⟨Z1866,(R (R Z5538 u87 87) u93 93),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z6946 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R Z7772 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R (R Z7796 u64 64) u94 94),(R u65 Z24 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4940 u76 76),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1890,(R (R Z5596 u90 90) u126 126),Z1890,Z1890⟩,⟨Z2757,(R (R Z7003 u70 70) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z195 1),(R Z4084 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R Z5025 u76 76),Z1311,Z1311⟩,⟨(R u48 Z2069 48),Z5789,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2953,Z7191,Z2953,Z2953⟩⟩,⟨⟨Z483,Z4558,Z483,Z483⟩,⟨(R u124 Z1446 124),(R Z5275 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6723 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3241,Z7475,Z3241,Z3241⟩⟩,⟨⟨Z901,Z4812,Z901,Z901⟩,⟨(R u88 Z1669 88),(R Z5436 u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2530 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7841 u64 64),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),(R Z4960 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1980,(R Z5628 u90 90),Z1980,Z1980⟩,⟨Z2796,(R Z7024 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z310,Z4228,Z310,Z310⟩,⟨Z1327,(R Z5195 u90 90),Z1327,Z1327⟩,⟨(R Z2100 u112 112),Z6006,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7257 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z579,(R Z4644 u126 126),Z579,Z579⟩,⟨Z1526,Z5323,Z1526,Z1526⟩,⟨(R u109 Z2322 109),Z6745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z7522 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z960,(R Z4838 u93 93),Z960,Z960⟩,⟨Z1772,(R Z5463 u93 93),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z6877 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R (R Z7704 u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u24 24),(R (R Z4981 u76 76) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2021 u47 47),Z5668,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2843,Z7087,Z2843,Z2843⟩⟩,⟨⟨(R Z351 u87 87),(R Z4364 u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2199,Z6190,Z2199,Z2199⟩,⟨(R u124 Z3093 124),(R Z7414 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4750 u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1580,(R (R Z5350 u90 90) u126 126),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6791,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3373,Z7543,Z3373,Z3373⟩⟩,⟨⟨Z999,Z4862,Z999,Z999⟩,⟨(R u107 Z1830 107),(R (R Z5513 u87 87) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,(R Z6932 u70 70),Z2651,Z2651⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z4004,Z163,Z163⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5003 u76 76) u93 93),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2053,(R Z5726 u93 93),Z2053,Z2053⟩,⟨(R u88 Z2879 88),Z7147,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4464 u90 90) u126 126),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1411,(R Z5243 u90 90),Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z6586 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),Z7449,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4786 u90 90),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1605,Z5386,Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R Z6830 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7593,Z3465,Z3465⟩⟩,⟨⟨Z1029,(R Z4921 u76 76),Z1029,Z1029⟩,⟨Z1874,(R Z5550 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2712 113),(R Z6955 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,(R Z7777 u94 94),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,Z7803,(R u65 Z28 65)⟩,⟨Z1095,(R Z4946 u76 76),Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R (R Z5604 u90 90) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,(R (R Z7007 u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),(R Z4100 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,(R Z5030 u76 76),Z1315,Z1315⟩,⟨Z2079,(R Z5826 u126 126),Z2079,Z2079⟩,⟨(R Z2970 u60 60),(R Z7201 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4568,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1467,(R Z5290 u126 126),Z1467,Z1467⟩,⟨(R u45 Z2306 45),(R Z6727 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3255,(R Z7482 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z907,(R Z4816 u87 87),Z907,Z907⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5442 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z6859,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3531,(R Z7622 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R Z7848 u64 64),(R u1 Z45 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R (R Z4966 u76 76) u87 87) u90 90),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1990,(R Z5637 u90 90),Z1990,Z1990⟩,⟨Z2815,(R Z7031 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z323,Z4254,Z323,Z323⟩,⟨Z1361,Z5200,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6026 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3044 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,(R Z4736 u76 76),Z618,Z618⟩,⟨Z1534,(R (R Z5329 u87 87) u93 93),Z1534,Z1534⟩,⟨(R u109 Z2326 109),Z6758,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,Z7527,Z3324,Z3324⟩⟩,⟨⟨Z982,Z4845,Z982,Z982⟩,⟨Z1778,Z5467,Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z6883 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3585,Z7719,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1239 88),(R (R Z4987 u76 76) u90 90),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2029,Z5683,Z2029,Z2029⟩,⟨(R (R Z2864 u24 24) u64 64),Z7101,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4376 u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1395,(R (R Z5222 u87 87) u90 90),Z1395,Z1395⟩,⟨Z2203,(R Z6314 u94 94),Z2203,Z2203⟩,⟨(R u124 Z3097 124),Z7419,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4771 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1584,Z5362,Z1584,Z1584⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z6797 u94 94),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨Z3382,(R Z7560 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1009,Z4868,Z1009,Z1009⟩,⟨Z1850,(R (R Z5521 u87 87) u93 93),Z1850,Z1850⟩,⟨(R u124 Z2663 124),(R (R Z6937 u70 70) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3635,Z7757,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z167,Z4048,Z167,Z167⟩,⟨Z1266,(R (R (R Z5010 u76 76) u93 93) u126 126),Z1266,Z1266⟩,⟨(R u48 Z2057 48),(R (R Z5748 u93 93) u126 126),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u88 Z2885 88),Z7152,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z429,Z4476,Z429,Z429⟩,⟨Z1415,Z5248,Z1415,Z1415⟩,⟨(R u107 Z2235 107),(R Z6626 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3181 u64 64),(R Z7453 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4790,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5418 u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R Z6839 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7598 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4925 u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1878,(R Z5566 u87 87),Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3713,(R Z7782 u94 94),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R Z7787 u94 94),(R u1 Z9 1)⟩,⟨Z1056,(R Z4931 u76 76),Z1056,Z1056⟩,⟨Z1883,(R (R Z5582 u87 87) u126 126),Z1883,Z1883⟩,⟨Z2734,(R Z6968 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z188 u76 76),(R Z4064 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5015 u76 76),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2062,Z5757,Z2062,Z2062⟩,⟨Z2916,(R Z7162 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z449 65),(R Z4524 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R (R Z5266 u93 93) u126 126),Z1425,Z1425⟩,⟨Z2242,(R Z6713 u70 70),Z2242,Z2242⟩,⟨Z3229,(R Z7458 u94 94),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4798,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1626,(R Z5427 u87 87),Z1626,Z1626⟩,⟨Z2522,(R Z6848 u94 94),Z2522,Z2522⟩,⟨Z3500,(R Z7603 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7816 u64 64),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z4953 u76 76) u90 90),Z1104,Z1104⟩,⟨Z1955,(R Z5611 u90 90),Z1955,Z1955⟩,⟨(R Z2782 u126 126),(R Z7013 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4194,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1320,(R Z5043 u76 76),Z1320,Z1320⟩,⟨Z2088,(R Z5852 u126 126),Z2088,Z2088⟩,⟨(R (R Z2997 u90 90) u126 126),Z7224,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4586,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1488,Z5315,Z1488,Z1488⟩,⟨(R u109 Z2313 109),Z6734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7492 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4827 u90 90) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,(R Z5454 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6866,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,Z7695,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1163,(R (R Z4971 u76 76) u87 87),Z1163,Z1163⟩,⟨(R Z1995 u70 70),(R Z5659 u93 93),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2835 u87 87),(R Z7073 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z333,(R Z4318 u90 90),Z333,Z333⟩,⟨Z1382,(R Z5208 u87 87),Z1382,Z1382⟩,⟨Z2155,(R (R Z6066 u70 70) u94 94),Z2155,Z2155⟩,⟨(R u124 Z3083 124),(R Z7402 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4741 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R Z5339 u87 87),Z1573,Z1573⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6783,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3351,(R Z7533 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z988 u87 87),(R Z4853 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1784,Z5477,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,(R Z7735 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,⟨(R u88 Z1244 88),(R Z4994 u76 76),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2046,Z5704,Z2046,Z2046⟩,⟨(R u88 Z2870 88),(R Z7138 u94 94),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4384 u87 87),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1401,(R Z5234 u87 87),Z1401,Z1401⟩,⟨(R u43 Z2214 43),(R Z6346 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3102 124),Z7441,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4776,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1589,Z5375,Z1589,Z1589⟩,⟨(R u49 Z2505 49),(R Z6805 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3405,Z7580,Z3405,Z3405⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4881 u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1862,(R Z5531 u87 87),Z1862,Z1862⟩,⟨(R u124 Z2674 124),(R Z6942 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3675,(R Z7769 u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7792 u94 94),(R u65 Z21 65)⟩,⟨Z1067,(R Z4937 u76 76),Z1067,Z1067⟩,⟨Z1887,(R Z5588 u90 90),Z1887,Z1887⟩,⟨Z2750,(R Z6997 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z192 u76 76),(R Z4076 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1308,(R Z5021 u76 76),Z1308,Z1308⟩,⟨(R u48 Z2066 48),Z5764,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R u113 Z2937 113),Z7167,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z469,(R Z4552 u93 93),Z469,Z469⟩,⟨(R Z1435 u60 60),Z5270,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6720 u70 70),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R (R Z3236 u47 47) u64 64),Z7464,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4802 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1656 88),(R Z5433 u90 90),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2526 49),(R Z6852 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7836 u64 64),(R u1 Z38 1)⟩,⟨Z1114,(R Z4957 u76 76),Z1114,Z1114⟩,⟨Z1964,(R Z5618 u90 90),Z1964,Z1964⟩,⟨(R Z2786 u126 126),(R (R Z7021 u64 64) u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4212 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1324,(R (R Z5056 u76 76) u126 126),Z1324,Z1324⟩,⟨(R Z2097 u112 112),Z5976,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7248 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4608,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,Z5319,Z1521,Z1521⟩,⟨(R u109 Z2317 109),Z6742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3308 124),(R Z7513 u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z957,(R Z4834 u90 90),Z957,Z957⟩,⟨Z1769,(R Z5458 u93 93),Z1769,Z1769⟩,⟨Z2574,Z6872,Z2574,Z2574⟩,⟨Z3570,(R Z7701 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z4978 u76 76) u87 87),Z1167,Z1167⟩,⟨(R Z2017 u47 47),Z5664,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2839 u87 87),Z7079,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z4332,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨Z2178,(R (R Z6098 u64 64) u70 70),Z2178,Z2178⟩,⟨(R u124 Z3090 124),(R Z7410 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4745 u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1577,(R Z5344 u90 90),Z1577,Z1577⟩,⟨(R u45 Z2337 45),Z6787,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7537 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z993,Z4859,Z993,Z993⟩,⟨(R u107 Z1819 107),(R (R Z5509 u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z6898 u70 70),Z2647,Z2647⟩,⟨Z3614,(R Z7739 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5000 u76 76) u126 126),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2050,(R Z5718 u93 93),Z2050,Z2050⟩,⟨Z2874,(R Z7142 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u88 Z385 88),(R Z4432 u90 90),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1408,(R Z5238 u90 90),Z1408,Z1408⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6498 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u45 Z3115 45),Z7445,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u16 Z783 16),Z4783,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1593,Z5381,Z1593,Z1593⟩,⟨(R u113 Z2509 113),Z6812,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3418,(R Z7587 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4899 u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1867,(R (R (R Z5540 u87 87) u93 93) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R Z6949 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3684,(R Z7774 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7797,(R u65 Z25 65)⟩,⟨(R Z1091 u87 87),(R (R Z4941 u76 76) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5598 u90 90) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R (R Z7004 u70 70) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z200 1),(R Z4088 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1312,(R (R Z5027 u76 76) u126 126),Z1312,Z1312⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,⟨Z2964,Z7192,Z2964,Z2964⟩⟩,⟨⟨(R Z484 u14 14),Z4560,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u124 Z1448 124),Z5276,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6724 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3242,Z7477,Z3242,Z3242⟩⟩,⟨⟨Z904,(R (R Z4813 u87 87) u90 90),Z904,Z904⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5437 u90 90),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),Z6856,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3524,Z7616,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R Z7842 u64 64),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R Z4962 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1981,(R (R Z5630 u90 90) u126 126),Z1981,Z1981⟩,⟨Z2797,(R (R Z7026 u64 64) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z320,(R Z4246 u126 126),Z320,Z320⟩,⟨Z1328,Z5196,Z1328,Z1328⟩,⟨(R Z2101 u112 112),Z6008,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3037 107),(R Z7258 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4716 u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1528,(R Z5325 u126 126),Z1528,Z1528⟩,⟨(R u109 Z2323 109),Z6751,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7523,Z3320,Z3320⟩⟩,⟨⟨Z962,Z4839,Z962,Z962⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨(R u49 Z2588 49),Z6878,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3579,Z7706,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),(R (R Z4983 u76 76) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2022 u47 47),(R Z5670 u126 126),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩,⟨⟨(R Z352 u87 87),Z4366,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,Z5218,Z1392,Z1392⟩,⟨Z2200,(R Z6198 u94 94),Z2200,Z2200⟩,⟨(R u124 Z3094 124),Z7415,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4768,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1581,(R Z5351 u90 90),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,(R Z7545 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1003,Z4864,Z1003,Z1003⟩,⟨Z1837,(R (R Z5517 u87 87) u90 90),Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R Z6933 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3620,Z7748,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,(R Z4008 u93 93),Z164,Z164⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5004 u76 76) u93 93),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u48 Z2054 48),(R Z5728 u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u88 Z2881 88),Z7148,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4470 u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1412,(R (R Z5245 u90 90) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6588 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7450,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4787,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1608,Z5393,Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3472,Z7594,Z3472,Z3472⟩⟩,⟨⟨Z1030,(R Z4922 u76 76),Z1030,Z1030⟩,⟨Z1875,(R Z5552 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R Z7778 u94 94),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R Z7807 u64 64),(R u65 Z29 65)⟩,⟨Z1100,(R Z4948 u76 76),Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R (R (R Z5606 u90 90) u93 93) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2773,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),(R Z4106 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1316,(R Z5032 u76 76),Z1316,Z1316⟩,⟨Z2081,Z5827,Z2081,Z2081⟩,⟨Z2971,(R Z7206 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨Z1468,Z5294,Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R Z6728 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3258,Z7483,Z3258,Z3258⟩⟩,⟨⟨Z908,(R Z4822 u87 87),Z908,Z908⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5443 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z6861,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3536,Z7623,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R Z7850 u64 64),(R u65 Z63 65)⟩,⟨Z1159,(R (R Z4967 u76 76) u87 87),Z1159,Z1159⟩,⟨(R Z1991 u70 70),(R (R Z5648 u90 90) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2816,(R (R Z7033 u64 64) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z326,Z4256,Z326,Z326⟩,⟨Z1362,Z5202,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6028 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7282 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4737 u76 76) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1537,(R Z5330 u87 87),Z1537,Z1537⟩,⟨(R u109 Z2327 109),Z6760,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3325,Z7528,Z3325,Z3325⟩⟩,⟨⟨(R Z983 u87 87),(R Z4847 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1779,Z5469,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z6886 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3586,(R Z7722 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1240 88),(R (R (R Z4989 u76 76) u90 90) u126 126),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2032,Z5689,Z2032,Z2032⟩,⟨(R (R Z2865 u24 24) u64 64),Z7102,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z357,(R (R Z4378 u87 87) u93 93),Z357,Z357⟩,⟨Z1397,(R Z5223 u87 87),Z1397,Z1397⟩,⟨Z2204,(R Z6316 u94 94),Z2204,Z2204⟩,⟨(R u124 Z3098 124),Z7420,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z750 u47 47),Z4772,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1585,(R Z5363 u93 93),Z1585,Z1585⟩,⟨(R u49 Z2490 49),Z6798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3384,(R Z7563 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u88 Z1016 88),Z4869,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1851,(R Z5522 u87 87),Z1851,Z1851⟩,⟨(R u124 Z2665 124),(R Z6938 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3639,(R Z7758 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,(R Z4054 u76 76),Z173,Z173⟩,⟨Z1275,(R (R Z5011 u76 76) u93 93),Z1275,Z1275⟩,⟨(R u48 Z2058 48),(R (R Z5752 u93 93) u126 126),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u88 Z2886 88),Z7155,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z5254,Z1416,Z1416⟩,⟨(R u107 Z2238 107),(R Z6628 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3182 u64 64),(R Z7454 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z830,Z4791,Z830,Z830⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5419 u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z7599 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z4926 u76 76) u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1879,(R (R Z5570 u87 87) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R Z6963 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,(R Z7783 u94 94),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27937 ok27937)
