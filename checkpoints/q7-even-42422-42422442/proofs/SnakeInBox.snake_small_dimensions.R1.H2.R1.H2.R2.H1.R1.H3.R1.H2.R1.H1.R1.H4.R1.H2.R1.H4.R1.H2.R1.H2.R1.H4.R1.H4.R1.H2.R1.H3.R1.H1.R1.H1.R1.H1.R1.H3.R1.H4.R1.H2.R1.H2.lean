import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s10197 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8120901657) (lf 123158724870216) (lf 1106053)) (node (lf 12282224791) (lf 15906676901) (lf 76974940848136) (lf 12282224791)) (node (lf 1466419) (lf 1085498367919587504) (lf 129753781469226) (lf 1466419)) (node (lf 15772262603) (lf 3457359) (lf 15772262603) (lf 15772262603))) (node (node (lf 2617368583) (lf 1007643) (lf 950350790235832332) (lf 2617368583)) (node (lf 8191210140627843104918) (lf 13282196222757368004680) (lf 9395699724) (lf 8191210140627843104918)) (node (lf 1107989974220161190) (lf 17114800375) (lf 1062957271447371844) (lf 1107989974220161190)) (node (lf 1071978770998018190) (lf 3424633) (lf 1071978770998018190) (lf 1071978770998018190))) (node (node (lf 5167521805) (lf 794717) (lf 116009483239460) (lf 5167521805)) (node (lf 1324114369164140550) (lf 16040943787) (lf 127553281785876) (lf 1324114369164140550)) (node (lf 1564735) (lf 2089211) (lf 1564735) (lf 1564735)) (node (lf 1745107) (lf 123154966773776) (lf 1745107) (lf 1745107))) (node (node (lf 97317584773261) (lf 123709958095008) (lf 1071972721602969648) (lf 97317584773261)) (node (lf 3288686605) (lf 1144046262788374758) (lf 96768029491236) (lf 3288686605)) (node (lf 13893181639) (lf 3490079) (lf 13893181639) (lf 13893181639)) (node (lf 1777863) (lf 113259898847256) (lf 1777863) (lf 1777863)))) (node (node (node (lf 1204359) (lf 14564368537) (lf 139654083887216) (lf 1204359)) (node (lf 10330573028832560988168) (lf 7047274535) (lf 129751499767816) (lf 10330573028832560988168)) (node (lf 12013838485) (lf 16846315699) (lf 1062946276331094064) (lf 12013838485)) (node (lf 130305886871693) (lf 3375457) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 9740205138888510980100) (lf 2056413) (lf 1062965519932293132) (lf 9740205138888510980100)) (node (lf 10805829785) (lf 15638257865) (lf 9395896332) (lf 10805829785)) (node (lf 171531867463704) (lf 17114783975) (lf 1071984262045827152) (lf 171531867463704)) (node (lf 44535523155985) (lf 3219847) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 112159850864772) (lf 794719) (lf 14966620196) (lf 112159850864772)) (node (lf 11879637157) (lf 925805) (lf 11007164452) (lf 11879637157)) (node (lf 2089151) (lf 1711434936395595868) (lf 2089151) (lf 2089151)) (node (lf 102762974726248130400632852) (lf 7600959357463881646096) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1220629) (lf 1925351) (lf 1062965522482430002) (lf 1220629)) (node (lf 401445) (lf 1974385) (lf 11006509092) (lf 401445)) (node (lf 57729259970569) (lf 3211559) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 1490998) (lf 2023635) (lf 2023635)))) (node (node (node (lf 872488965) (lf 16711885001) (lf 7600977402648716738632) (lf 872488965)) (node (lf 972861642219094152) (lf 16040911047) (lf 1098966279404814348) (lf 972861642219094152)) (node (lf 11946721428) (lf 16443662549) (lf 8781695110963702595632) (lf 11946721428)) (node (lf 1062970472097464516) (lf 3514795) (lf 1062970472097464516) (lf 1062970472097464516))) (node (node (lf 13490135177) (lf 1728715) (lf 950349690858405902) (lf 13490135177)) (node (lf 15100813465) (lf 16175145161) (lf 93468018163726) (lf 15100813465)) (node (lf 12819194011) (lf 13872496543863466033208) (lf 129757942218856) (lf 12819194011)) (node (lf 62127843434513) (lf 3359103) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 711647915559436422) (lf 1843423) (lf 122606955659306) (lf 711647915559436422)) (node (lf 15637815461) (lf 131957302051044) (lf 11409817642) (lf 15637815461)) (node (lf 1441952) (lf 3178761) (lf 1441952) (lf 1441952)) (node (lf 9003002017000365523092) (lf 8855364976076177129488) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 954846693886673028) (lf 7315726437) (lf 129756532932688) (lf 954846693886673028)) (node (lf 303117) (lf 62129856913489) (lf 129753513033766) (lf 303117)) (node (lf 99135754527527676485861384) (lf 3211577) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023623) (lf 1736788) (lf 2023623) (lf 2023623)))) (node (node (node (lf 11074117765) (lf 761883) (lf 950336496316022792) (lf 11074117765)) (node (lf 1269907) (lf 9076870068535266164902) (lf 765688907835981836) (lf 1269907)) (node (lf 31339772796967) (lf 8523817079) (lf 129754318340146) (lf 31339772796967)) (node (lf 100948774286038799349235726) (lf 3342697) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 11476770955) (lf 1663131) (lf 14161182740) (lf 11476770955)) (node (lf 1351813) (lf 16846266603) (lf 91269397528596) (lf 1351813)) (node (lf 137451705614506) (lf 136905708437720) (lf 134156391448686) (lf 137451705614506)) (node (lf 62128917192777) (lf 86871082516496) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1187857) (lf 1585320401457348696) (lf 116010288349232) (lf 1187857)) (node (lf 1400875) (lf 131957302001868) (lf 765702101975515172) (lf 1400875)) (node (lf 1026932878649892996) (lf 3424537) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 974871) (lf 113259898847256) (lf 974871) (lf 974871))) (node (node (lf 10268893319) (lf 6778560549) (lf 15839420524) (lf 10268893319)) (node (lf 1450033) (lf 62129722695729) (lf 107763548586026) (lf 1450033)) (node (lf 8560262138234951729288) (lf 3195205) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6510288981) (lf 2080894) (lf 6510288981) (lf 6510288981))))) (node (node (node (node (lf 1138821) (lf 15101272277) (lf 139651399532616) (lf 1138821)) (node (lf 12282159239) (lf 16443547845) (lf 81372987424776) (lf 12282159239)) (node (lf 1378164161762451474) (lf 132507124990128) (lf 130853293113386) (lf 1378164161762451474)) (node (lf 13893197963) (lf 3391829) (lf 13893197963) (lf 13893197963))) (node (node (lf 7305658333200028598407) (lf 1827037) (lf 950356287794053132) (lf 7305658333200028598407)) (node (lf 8191210140627843104910) (lf 136905372803303) (lf 104463000387596) (lf 8191210140627843104910)) (node (lf 1107989974220161174) (lf 16712130791) (lf 129755526299716) (lf 1107989974220161174)) (node (lf 8781650092016033906830) (lf 3449251) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 79174300680324) (lf 15101305045) (lf 122606553006116) (lf 79174300680324)) (node (lf 12282290311) (lf 16846250155) (lf 129752305074196) (lf 12282290311)) (node (lf 69823216672799) (lf 2056435) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990867) (lf 136349106503696) (lf 1990867) (lf 1990867))) (node (node (lf 3422724115) (lf 942183) (lf 1098994319367241776) (lf 3422724115)) (node (lf 352293) (lf 1144046262788374734) (lf 90165322645540) (lf 352293)) (node (lf 13490512007) (lf 3522847) (lf 13490512007) (lf 13490512007)) (node (lf 2023641) (lf 131951596797976) (lf 2023641) (lf 2023641)))) (node (node (node (lf 1204363) (lf 15101272265) (lf 139654620758136) (lf 1204363)) (node (lf 88520954929301) (lf 7449927719) (lf 720657313635139596) (lf 88520954929301)) (node (lf 16443138213) (lf 2007157) (lf 1071953475720052784) (lf 16443138213)) (node (lf 130306960629957) (lf 3408225) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 9740205143286557491204) (lf 1810587) (lf 1098994316951322636) (lf 9740205143286557491204)) (node (lf 10805829777) (lf 16712016101) (lf 127552744914956) (lf 10805829777)) (node (lf 12819259563) (lf 2039929) (lf 1071986461069115472) (lf 12819259563)) (node (lf 62127843434569) (lf 3375485) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 43432789811215) (lf 778319) (lf 950356289538883622) (lf 43432789811215)) (node (lf 11208532105) (lf 7584194637) (lf 882798996190953514) (lf 11208532105)) (node (lf 12819243169) (lf 14093884496544902398014) (lf 12819243169) (lf 12819243169)) (node (lf 9003002018649834406084) (lf 8855337954478412857360) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 14295408787) (lf 1990887) (lf 129756532932664) (lf 14295408787)) (node (lf 401421) (lf 62129856946281) (lf 129753378816036) (lf 401421)) (node (lf 99135754527527676485877828) (lf 3326247) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1728663) (lf 1638472) (lf 1728663) (lf 1728663)))) (node (node (node (lf 4630585349) (lf 14564270233) (lf 8855355999663247949896) (lf 4630585349)) (node (lf 10671579283) (lf 16040911015) (lf 10738565132) (lf 10671579283)) (node (lf 16376021156) (lf 16712114405) (lf 8781713125362212110384) (lf 16376021156)) (node (lf 990904631520952460) (lf 3539297) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 7379382255801213173892) (lf 2056403) (lf 1062965520066510862) (lf 7379382255801213173892)) (node (lf 15100813457) (lf 16712016073) (lf 96766553096206) (lf 15100813457)) (node (lf 16845889707) (lf 13872496543862660726840) (lf 134155988795496) (lf 16845889707)) (node (lf 62127843418185) (lf 3383707) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 927820697673220230) (lf 1827023) (lf 14161362986) (lf 927820697673220230)) (node (lf 15637717129) (lf 1080994218402152652) (lf 96767761317936) (lf 15637717129)) (node (lf 1613893) (lf 3211529) (lf 1613893) (lf 1613893)) (node (lf 974937) (lf 86871619387416) (lf 974937) (lf 974937))) (node (node (lf 2080579607) (lf 7047258181) (lf 130856044576848) (lf 2080579607)) (node (lf 892965) (lf 62129856913457) (lf 8707655929791062081578) (lf 892965)) (node (lf 1044953874296258756) (lf 3350935) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1630359) (lf 1835104) (lf 1630359) (lf 1630359)))) (node (node (node (lf 13221601413) (lf 680011) (lf 1004379691844468744) (lf 13221601413)) (node (lf 1269899) (lf 1908841) (lf 93467883945996) (lf 1269899)) (node (lf 34638441930791) (lf 8121147447) (lf 129749620490296) (lf 34638441930791)) (node (lf 1071978770998051014) (lf 3342703) (lf 1071978770998051014) (lf 1071978770998051014))) (node (node (lf 13624254603) (lf 2056347) (lf 1728672) (lf 13624254603)) (node (lf 1876133) (lf 15906726091) (lf 93468420816916) (lf 1876133)) (node (lf 137451705614490) (lf 136905708339416) (lf 137451705614490) (lf 137451705614490)) (node (lf 62127843385361) (lf 1179664) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 88520417992845) (lf 1585320401457315920) (lf 950367285326413872) (lf 88520417992845)) (node (lf 15771984011) (lf 69826572574799) (lf 8707628904894762926116) (lf 15771984011)) (node (lf 1026937276696404100) (lf 3359007) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 103367511432038938879508502) (lf 136349643374616) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 12282175639) (lf 15906709733) (lf 15839518828) (lf 12282175639)) (node (lf 1450129) (lf 62129722499121) (lf 1062942977796210730) (lf 1450129)) (node (lf 1044953874296258696) (lf 3342661) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8120967257) (lf 136351656640566) (lf 8120967257) (lf 8120967257))))) (node (node (node (node (lf 1204357) (lf 14564368585) (lf 123159127523406) (lf 1204357)) (node (lf 31337759285257) (lf 16443547813) (lf 93467615510536) (lf 31337759285257)) (node (lf 1499315) (lf 132507124957360) (lf 134151828045866) (lf 1499315)) (node (lf 1679437) (lf 3424599) (lf 1679437) (lf 1679437))) (node (node (lf 1122313) (lf 1810643) (lf 950357387305697292) (lf 1122313)) (node (lf 8191210140627843072142) (lf 16175145191) (lf 107761535320076) (lf 8191210140627843072142)) (node (lf 1107986125593821334) (lf 16712130743) (lf 130855037943876) (lf 1107986125593821334)) (node (lf 44535523156041) (lf 3506553) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 112159850864778) (lf 15101305037) (lf 1062965521542905892) (lf 112159850864778)) (node (lf 15503646887) (lf 15772246187) (lf 130851816718356) (lf 15503646887)) (node (lf 1564855) (lf 2056427) (lf 1564855) (lf 1564855)) (node (lf 1728659) (lf 139647641436176) (lf 1728659) (lf 1728659))) (node (node (lf 10403094675) (lf 1892581) (lf 14161412144) (lf 10403094675)) (node (lf 352269) (lf 1144046262788341966) (lf 882795692287361060) (lf 352269)) (node (lf 15503843527) (lf 3195173) (lf 15503843527) (lf 15503843527)) (node (lf 1777815) (lf 1294366) (lf 1777815) (lf 1777815)))) (node (node (node (lf 80273610948740) (lf 16711950553) (lf 131953610063926) (lf 80273610948740)) (node (lf 88520954912905) (lf 16040927463) (lf 81373255860236) (lf 88520954912905)) (node (lf 16443138197) (lf 8121131093) (lf 11811815472) (lf 16443138197)) (node (lf 130305886822541) (lf 3440993) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 110511187370119) (lf 2056415) (lf 14161117196) (lf 110511187370119)) (node (lf 15100813471) (lf 136905372803273) (lf 129751768203276) (lf 15100813471)) (node (lf 12819259547) (lf 66528440295481) (lf 15838576720) (lf 12819259547)) (node (lf 44535523123217) (lf 3416479) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 87420906365067) (lf 1040479) (lf 1062965521677123622) (lf 87420906365067)) (node (lf 15637733541) (lf 132507057873101) (lf 93469226434602) (lf 15637733541)) (node (lf 1556656) (lf 1148555360443547838) (lf 1556656) (lf 1556656)) (node (lf 8117540287063797563540) (lf 7600977371862391160848) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 14295441557) (lf 1990891) (lf 14966833214) (lf 14295441557)) (node (lf 892977) (lf 62129856946257) (lf 93469628776486) (lf 892977)) (node (lf 99135164195684672269221896) (lf 3162419) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827015) (lf 1671244) (lf 1827015) (lf 1827015)))) (node (node (node (lf 9463472261) (lf 16711884953) (lf 8855365006862502707272) (lf 9463472261)) (node (lf 10671579275) (lf 16577781927) (lf 90169349013516) (lf 10671579275)) (node (lf 16376021140) (lf 16443547861) (lf 129754184122416) (lf 16376021140)) (node (lf 1062970472097464460) (lf 3211625) (lf 1062970472097464460) (lf 1062970472097464460))) (node (node (lf 9597722763) (lf 1728667) (lf 950356288330924052) (lf 9597722763)) (node (lf 1008894837821472912) (lf 1925227) (lf 9530114062) (lf 1008894837821472912)) (node (lf 12013887643) (lf 13872496542763149099064) (lf 130857722298476) (lf 12013887643)) (node (lf 44535388905489) (lf 3506559) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 927828394321764490) (lf 2089183) (lf 14966669354) (lf 927828394321764490)) (node (lf 127554490237064) (lf 131957302051020) (lf 15839002732) (lf 127554490237064)) (node (lf 11953940561512800755716) (lf 3293449) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 974919) (lf 100065759117336) (lf 974919) (lf 974919))) (node (node (lf 3691192343) (lf 7315693637) (lf 1071986467847127148) (lf 3691192343)) (node (lf 7315169293) (lf 62129856716849) (lf 96768432144426) (lf 7315169293)) (node (lf 972888033719779464) (lf 3547567) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023575) (lf 1966192) (lf 2023575) (lf 2023575)))) (node (node (node (lf 13221798021) (lf 679963) (lf 1062965519663857672) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 66528037642313) (lf 8707655913298387664908) (lf 10551960965571011592206)) (node (lf 93696104703966975552176150) (lf 8523800631) (lf 15838576696) (lf 93696104703966975552176150)) (node (lf 999912930287337614) (lf 3482023) (lf 999912930287337614) (lf 999912930287337614))) (node (node (lf 11476787339) (lf 9224371956932425629850) (lf 1826976) (lf 11476787339)) (node (lf 1368103) (lf 15906726059) (lf 107762072190996) (lf 1368103)) (node (lf 137451705548954) (lf 136905574121688) (lf 137451705548954) (lf 137451705548954)) (node (lf 62128917192721) (lf 100065222246416) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 97316511015053) (lf 123709958095064) (lf 116010288545840) (lf 97316511015053)) (node (lf 15704875146) (lf 13503521126143666995278) (lf 93469494558756) (lf 15704875146)) (node (lf 1026937276964839556) (lf 3440927) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1777875) (lf 139648178307096) (lf 1777875) (lf 1777875))) (node (node (lf 10671546515) (lf 16443613413) (lf 16376291444) (lf 10671546515)) (node (lf 1974449) (lf 62129454063665) (lf 11409162282) (lf 1974449)) (node (lf 1044953874296242312) (lf 3424585) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 6510288921) (lf 139650191573046) (lf 6510288921) (lf 6510288921))))) (node (node (node (node (lf 1138823) (lf 16711885013) (lf 136354475212896) (lf 1138823)) (node (lf 10330573028832560988180) (lf 15369543845) (lf 1062924286098538504) (lf 10330573028832560988180)) (node (lf 1990835) (lf 16443662515) (lf 1044931877553176624) (lf 1990835)) (node (lf 130305886871749) (lf 3318163) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 40133852274697) (lf 1810635) (lf 116007872430092) (lf 40133852274697)) (node (lf 8191210140077751713934) (lf 16712016103) (lf 1062926485121794060) (lf 8191210140077751713934)) (node (lf 66524279136281) (lf 17114783987) (lf 1062977062656868432) (lf 66524279136281)) (node (lf 62127843434573) (lf 3187075) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 112159649513604) (lf 14832804045) (lf 14161313828) (lf 112159649513604)) (node (lf 126456052375686) (lf 1941613) (lf 90170691551268) (lf 126456052375686)) (node (lf 1564831) (lf 958573) (lf 1564831) (lf 1564831)) (node (lf 64327135043605) (lf 7527172381168909221904) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 12013707411) (lf 1925349) (lf 14966718512) (lf 12013707411)) (node (lf 892971) (lf 1144045712696983758) (lf 1062939679261327396) (lf 892971)) (node (lf 13893165191) (lf 3162407) (lf 13893165191) (lf 13893165191)) (node (lf 1728711) (lf 136350046027806) (lf 1728711) (lf 1728711)))) (node (node (node (lf 1089541) (lf 15101272217) (lf 139653010145376) (lf 1089541)) (node (lf 119307817394325) (lf 15638257831) (lf 882793497290637324) (lf 119307817394325)) (node (lf 16443023509) (lf 16712114419) (lf 8707908134668730171440) (lf 16443023509)) (node (lf 130306960629901) (lf 3490145) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 13490004103) (lf 1826971) (lf 14966423564) (lf 13490004103)) (node (lf 10805780625) (lf 16712081641) (lf 134149814779916) (lf 10805780625)) (node (lf 16845889715) (lf 66528306077753) (lf 8781713156148537688168) (lf 16845889715)) (node (lf 62128917192783) (lf 3506557) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 87420906365063) (lf 778271) (lf 116009885892650) (lf 87420906365063)) (node (lf 11879620745) (lf 132507057823949) (lf 1098971778305130538) (lf 11879620745)) (node (lf 1556640) (lf 1148555359906676926) (lf 1556640) (lf 1556640)) (node (lf 9003002018649834406036) (lf 8855355968876922372112) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 14295408773) (lf 133056612319460) (lf 14161576004) (lf 14295408773)) (node (lf 7315267597) (lf 62129856946225) (lf 96768163708966) (lf 7315267597)) (node (lf 99135754527527676485877768) (lf 3359031) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023647) (lf 1687630) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 1007709) (lf 8855365009061525962828) (lf 10000375941)) (node (lf 1302683) (lf 15503777959) (lf 91268860657676) (lf 1302683)) (node (lf 16375906452) (lf 1117027414004498644) (lf 130853695766576) (lf 16375906452)) (node (lf 61028331806735) (lf 3309929) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 10403029131) (lf 2056395) (lf 1062965520469164052) (lf 10403029131)) (node (lf 160535408844804) (lf 16040960235) (lf 765699907515662356) (lf 160535408844804)) (node (lf 104465551409306) (lf 136905708437736) (lf 134156257230956) (lf 104465551409306)) (node (lf 62127843418129) (lf 83572547584016) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 927828394321764486) (lf 1826975) (lf 950357389721616432) (lf 927828394321764486)) (node (lf 127555161342088) (lf 130307833233612) (lf 6494019616045590200356) (lf 127555161342088)) (node (lf 117111747322053) (lf 3326217) (lf 117111747322053) (lf 117111747322053)) (node (lf 581655) (lf 109961363914776) (lf 581655) (lf 581655))) (node (node (lf 3691241495) (lf 7315693605) (lf 1099008065611399276) (lf 3691241495)) (node (lf 892941) (lf 62129722695761) (lf 11408965674) (lf 892941)) (node (lf 1044945627757707400) (lf 3178821) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076798002143725928598) (lf 2031736) (lf 9076798002143725928598) (lf 9076798002143725928598)))) (node (node (node (lf 2617319431) (lf 614427) (lf 950340894631034892) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 13282160193960349040712) (lf 96766418878476) (lf 10551960982613777399830)) (node (lf 855784546461073558) (lf 16712130803) (lf 129755123646526) (lf 855784546461073558)) (node (lf 1071978770998050958) (lf 3375481) (lf 1071978770998050958) (lf 1071978770998050958))) (node (node (lf 13624500363) (lf 6510321749) (lf 950356289404665892) (lf 13624500363)) (node (lf 161635054706694) (lf 16846282987) (lf 1062930883168305172) (lf 161635054706694)) (node (lf 137450900242586) (lf 1040507) (lf 137450900242586) (lf 137450900242586)) (node (lf 696403) (lf 109960827043856) (lf 696403) (lf 696403))) (node (node (lf 88520417976457) (lf 1013431976714764448) (lf 1062965522348212272) (lf 88520417976457)) (node (lf 401451) (lf 132507192058063) (lf 8707655926492527198244) (lf 401451)) (node (lf 5302198343) (lf 3473695) (lf 5302198343) (lf 5302198343)) (node (lf 1827033) (lf 86871619387416) (lf 1827033) (lf 1827033))) (node (node (lf 10671546503) (lf 15906676933) (lf 16376389748) (lf 10671546503)) (node (lf 16174686353) (lf 132507192107185) (lf 127554758180906) (lf 16174686353)) (node (lf 13893214411) (lf 3440975) (lf 13893214411) (lf 13893214411)) (node (lf 5973286937) (lf 113263120072776) (lf 5973286937) (lf 5973286937))))))
set_option maxRecDepth 524288 in
private def p10197 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9541a0853f0279088605d811684170004001805082c3082c0b0409f849a088404f43a189be038c279436384020e82023c039008d08b6101822c812b06840cf81670129094e08280bb0172094a183c11702220c1c18b435f8406090c1c843338a4e141c177852885b703f415780d684ff04c411e4253823e030c0628099045f0d0c09d422d848607320ebc2a703ad085e10b822106c507b6083843c8317006c13f818a8397119c06f84548333038c2284107845e08b4083835f08d9041e19981cb04a60af41168199020e03740f6803905b610ba0f6c0d103d90cce23d81cb045a08bc07983330892042c09d446d839611b20f6c2bd03da07bc0648281053209ba24cc039036510f623380e908910b6e078844884470b6c1f741cb829610f2060c22303be042408581ca817f007c0604021804202fa129c25304aa0bfc17140bf851602fa1c0c33b06720a8c1e5435f828204f21aec20f04bd0a5e10a833a808f0064023405f80be064a127c24f09c203c424f424f81d203ac24a422b84561374078849a8457039407184948453039c24c421b8006002c038420580760e72077c4e1092a03bc27541e583ca0e4203bc077063607ec0a1853b0393072412c4199826e04ec04d80dc83070d7c1c0835d049e012c0af81db0436066204bc09701690296114822b0279028e0fb80c6812b060c006407d840a0a5a026c07d009a01fe03e80a5014601fc04a4053806a014a1b8c1fd04b102861a083708127051c04b813a80fb024c03e80a084c30914130447f81c603a427a433388f60d1c23f41d984020e1c1ac833303b2021a2a0c13b058604da29dc219042e01ba299c14702990f46001803287530064021427b84f60cda1b7c2bd05b10db607d814c844f089c12e433586160e1c19842c5807203720e4c1c907110a161428316823b03f40a64101866a0db411f403f858a00fc06e40bd83ca078c0a28122813b0acc19d408980960272012c38d06b20e241b78075010e02240348025022a035c08080bd02390e9e01a804285a70abc19b42ab82b609fc0ca41d7855609ba0aec28702b905c615b82d282df0d6410f416d82be012c10f837d02dd054e0ff830b03a2054c0b881d702d906fe18581be874707c419d41918322006c0ad41cf832200d40e7439d802e010a0e4c05707620e740e442578406095a194c3a706520cc2053c097014d09ae135831686ff00f40d4421f86ba0dfc10f41d783ae0cbc044424d863209321d0c12707a1048618c81208303060411e439b806a011a1ccc20d04b90d2e19f824c83ab05fc0cd416b870e05ac0ea81530616074219ac30d0661075614e833482d70df41c3829d02d60754199425b820a047a12bc24304b9087e125821e82fb095c0be42498492096a0ccc24b03310936126834a813b093c04e437987520de20edc3a303b50e1e1d183a086e70dcc1cd438586e60e621bdc37306f50d561c3835483b70e140ed4417851203020abc205048e055a198c31b066110560598260869f09541a7425f84a2097a0e8c1c103a107360e081cc833b094c0ce419f84a6067a0cdc2530335068612981a08347094c0d140a584ae0292050c2570141028e12b80a2869b09541a6441384160b92053c257014d087e04e821f033110460bf8194809f071c231404d809a013c00642598492096204fc24f00e6027a1bec3a306f90f4618d833284bb094412e4363849e0d8a1d9c1050225072612781430a7506fe0df806903910e9600a804282af07040ab429783820a5a0e7c01b008504e60e081ce80df093409c406b80de01ac00641218492090419f83a4823f047c0fa8120827304e404f439f845208ac09d426184a209821b7c3b306dd0ca61d8839e864f0c9c194826e873b08841d34381873a0e021e3c02701110e961a583c704b1073e03681ce8727070c11e4375864a0ce219ec1c106790d8e1d280730726027c1ba836286b30e8c1ac431f86460c7c13741cb8382073a0abc15703950f3e13d82d0872307040e5438f87220e3a1e5c30f062609ba1e4c105026d0ab610882ad06750f1e1c483b187660ec2091c10502450e9e126831d02860d2a1d2c1fd04b105860b0817a86430d04190837184aa05241a6436d871e0e441d24297848e055c0e64295807206a20fbc297052a07da02ec2c105c1012602e8042808b0114001804886cf07d4048436586ca0ea41b8433d8486073a19bc33703c60cf21adc2b705a1026604d809900190b6614082d0831706340ae41878316061c11e42d5874e0db20dbc3a706cd06d615c82bb047906ce15e80dc83630074143815a83530b0406e41a785aa099c16c405787660d6a02ac055000e015a0d2c1a7036a0f1c0d981a507a1069e0d483c70796069c1e441a98362104c0d48414836306dc0d88410836b06ec0da81ad082d0f362a08532878f0f341e781ab078d150e00f8289017d150629b82eb0a7114fe01f823c85cf0a4c15b82e686c309441b0453d8072010a161c2c301b90eb609f8343868a0d0c137417d8a7a029c04ac095001905de0be81e102ed084e109809087070eb41c143b584a605841b0c17f03390d3e1a0834e85cb0944122825c85c70b9413482e282730d2c1b08391076904de09c823b026d14f603e8093014d0cc61008127066108fe12481f9047e096229dc077013d00ee01b803b0479) (ReplayFast.packedGroup 6 0x164122802702fe104c172825703c20d8410583a70325009e0ff83f700b2091412e820f0826015401381f9096a0f640d683d6804f104c1f283eb004e0fba0fcc33d07bd071e17281e3014106be01d83a881d303a421f80ed088903a607480f308bd06ae140824e834306840cf81e1044d00f601e85408307026409f41538832106c11e4069851a01a20a2c27104fd050e140835a820310b4075846480fb01f420281ab080101f60dc81af07fd01de0c181f905f2080203ac1450791010e0008043013200e409e406b890a039424040338066039426584b7038e133a034c2c104dd0096012805781660fca012c16f015e0fb4012805700d601da02bc3e507da0094035814300ad0096059840f015e0f741208371071a0d641be8387015e01ac19583fd00ea0404198806907e201f4123840302a6102407f8024816703ec0598150809f116c027843481c31194070842c83bf077c0f7833881e303c424a80f709d503c607980f08537132407184d081e303c4256425b8882110c11e424b81e61382124c21506ce0a5a11fc23f09ea039c28a41f981f207e4100423f81be03b4280421f843e13ac07384dc843f038c07985008307060c283850f05da14420c1c18305ee0bc4289418383061422100c33305ea0bec29741f985e60bf429541bf81ee1452035c06b07e207e412081be8113090419f8089069101de03b83d2832b09140ca41fd8a6607f20e4c2a7039107ee23e846f038e10e20b1c02f02c500961fe840b07ba07ec22a831b071a0cd401241fd816a0542090c3f902420fda0e7c4ad068e12ba0a1c14307d101be1fd806f080d06fe082814504b608fc1c58383037e03240a6418385d6142a012c38d070e049c1b1829b0049057e0f4815e818303040f6418183d206020afc1dd067504e615981fc825305fc1da81cf082102de181830505460922044c3ab03060eba039c0b706ca04a2025c25707e1009e0af81ad04960804039804b0272009c10f832d01110c662438085097d0b860a380b4857f0a0416b427b800e0f42134c27d04f500060008268833b00e41d44011803e004202ec03f05c601741bf819c85230a5421e422f857e0b820cec291033907f60fe822e83ab0c641f2402983aa07841724011802200a218ec11b082d088e11183f886330eec02583ee8067122c24781c70921005600a8032832f016c1d34027835a009a010c1970041030e09a823c8107020c0618124862b0f2c169418186460c7c1a18180862706d416841bf837e044a188c31f070106461228190837f06fc08842398162053a09dc237047204ea177c0b304c10926166824884f3093c24c82dc815f02bc13c426b834607cc053426584ca09ac27a42dd889211fc06f84e085ab0b5416e80df01da136a16ec4df01ce135a16ac0e901e60e82135c0e5093d099606f80eb093500160058005008501e6132826a805b01e40164207848e081c1c8418387620e3c0c142ab81ba00fc04d823c83af075c19b416b819e06c4068817a82a706e40a9816a80a70e9c0008052832305fc0c88410853f0a7c17782fb08e50a7e23a82f508e10a7608c840c851f070c15e828104dd0a2e0f381dd02f509fe144829e823f05a408f424d8382071400b405183ba1142010c28b00420aac16e40098012002c028422d826609fa033c06700e1047e009811e80eb080403a421d81360932108c2ed081903d6254852d01ea13a2106c539041a14920e8c10902160742106c1c7098905e61088178841308b4087835e83ff083417241db841207320b7c0ab02dd009e039802683a706d41e7418387c2074c1a5416f828e053a044c18303b608740444139809606b40af807302de04e20b6c2450205009e0ff802702d909e607d815084330344089419b8026086205fc19b00a9018e03180be84ef007c20b4033806609a60038042809300d4024426386f60d5c015415580560d4c1ab8379070a0554165829e84b3116422b8119089508be159821102f50866139821882470994134409d842a0272043c08709ce09d4272408784f209dc290407b828a021c03d825b064a041405e8375029e0cec1898097051e08ba090c1fb0241021e192812280eb01d40938086812307ac0ee809084930b3c13740bf823202fa09cc1ff078d040e058835c817f06dc16a80bf04c6040a08fc2730a8605541bc836881df092407740c5841204e2035c14504a6041409b811f0222044c06280c300d60c5418880db04dd094e0a282528337066c0cf816700a1092607480f301e2127210cc16902a9085e124811482a701a40428152830706b40c141fd83c20e8a0e4c323067501be0fe807302860c740e48217043201ba02bc21700e607ec18c805704b10a1604680d684930a14088421381c6113a016c02d0425076628e80e709ed05ae0fd829d049206e41c681d902d50e26137834307250dce26880e709a909260dc824880ef01dc1ea42ab86e60daa00bc01700e109a613482d083270aac0c941d980d2076212cc38904b201ba22ac1fb07c1096610c825887c3090412c40318062084a19ec04b07c10c5e101833c860f118c0768476813f045c13e830680af015c1d8809e8527031c0b282930345057600e815c84db03a4275426784ce09b418b445183be08f20b1c16302f5112627a80e909b910f60a4834e84ab13f4073852c849b)) (q (ReplayFast.packedGroup 6 0x4dc184804d0152018c135801502160a4c08481d701ae00bc1ed8081002602140ec400b803206740218341001601341718197017601dc05380c9068607cc0fa829880170064021834506820b8c03b814f001204dc05a800b0022042c1e6815707e20c341fb4011819e04640a2809c801706e412a400984a2002c05d814d001a00240ce83a9008a04dc052809b08260424085831304ae0fc40d8819105c6012c1064009829e02c40568011001202e405d8055029a03440678161006605641048071005900460a680cf01a20044010841306de04dc084810b062e06c400f4011829a033c068801080d301a40d1816502ce0d0c10040698592012c29a40118016040c02e803f0342065412b815d02ee069409280d9002100ce12282e502fe080c0c9402b811e0a1404581f68047119423382aa803b00740198105021601ac03f80c9010603440158069039e03dc278802302360fea041c0fd06dd0076019806b020e042405281030502020c016814f021600741b680c5012d00b606780d1003d00760a78109003a056c1b68099005a025a041c281014a003407e83128067042c035800d020e04240a5812b025a04bc0818021030e034c019407f82160464035c14d0256099200fc0c901fa004406c80e500fe01ac0bc8175092e12842468021003e02140a94081890a039c244402f810600ba031c197015602040be403181da092a015c51f01ee128a009c0c90972033c24180d10982004c25d80e701ca130c24682ff050205c40c2818d023e12f2009c2950582123407b84c305fe0b62008c0d1019200440348031024e03dc24485230a6213c40b1801302d2007c087802b09860d44031810b0a31049e25284ad0956120424b827502d2004c00f828902a900c609380f7094a12ac2408497003e00c4249831d0296128a093c48902c6021408784c2802300841408185017a01ac24d84f909ee13b40ba819b003e00441bb81ff036e049c13b4179894a039427c417589fe039425540df8a1a037c27e40e1800203340ce83a90032060c01d810902160384027417385760af415c825b042606640da416b899a07e406f80d109a5038e27480e309f9012610f804901e1040e03f850101ee126a03fc0e502050136026807e82c712242918531095a13c4011801082a706140ff414583e20c7c1418178827f03cc274413d84fa02f615e82d08143028405e4125837e03dc114411981a20cda07cc147026d01fe1d3807e809f114c06f804e81a7091c0e8401184e60042066c00d035d032e18083f480c301841b940a181d603b4256401182d20a2400882a0812308540e4408381ce0d1c28240698a3a03dc250404980720e7408b4041842a0c42018c36b070a0da41bc816903360b2c0a2401182d20e541cb837906aa066c0208010801702840f1800b05ca0082005c00b06820524018829103520e7c08580f0801702841a08149087a08e401882c101ba06a419380030016090c03882208063052405081e3014a0972017c1d9004714dc1978530801b00340e083f0801b10ec00682810386008c15b826f05fe048a011c00d046a08cc0f381e901a2032414c828f029604f2006c00d021200340e0802f0362042c0fd400d88f20324011800d021e03dc0ba4023819e003404881e903d6049411a8233046208940118031009204641ea80f7083e02140a9404981ee109a018c0f70849008e07b8420801b006411a8233038a079c0f5813f019200e400680cf0092008a017c1c101a6070c0f4808301960384017836f055a085c095814c805f034c04180cb01c203e40f58031003a0a1c0e181c503ba06ec01c800d02c600bc0b982b100d20c1c1a3845f086e107414f808507c5032e06780d10515020e087810901060864067828a8107034c065801d038a038404180d7005e003401c810081070424087816b060e0d1c041845e8197079c0ee80cd019605ea0b9c16b021603440d5820b08bd05ae0f381c103ba034c0b5817301c3070422981ad0316038207cc459038203b407c818b08d506ae076808281f303ac213408381a603e400e8287038607140f481dd08d611a40d681ab085200e4006808302c60ac40668069089a0a7c14e420b81a60b1c00e8287038607140f481dd035a06ac211803908ba00340418163056203340348259042211820ddc1ab085203b421141ab81d603dc22f4175868e10aa0b9c2a9051d034e0f381dd02ea034c0b941a7893206ea010c02101fa069a010c021035609920dec0d1029906ae01082bd034e0b5c07e81aa804301140de804700320e6c07d81a705d20afc15a82b7060a033410580df0a1a145c27780210965082e27684b109fa008428141db82160eb20dec49905ba0114030829a8377114c071844680db01b40ed41b9837206f40dd840083730efc0dc83c08403026411e41ff82d2066c0098262806700cc1f841f9899a038c26341e18a3603cc27141c7838e039c07984d8838f13ec07184e6837f129c07284fa83530d3c1a681a903d208720c0c03f0459040e07384ac817b06fc24f4027804e011202cc1ef0301012e11183f4804f009c0ff82ef07860bbc0e38103004e0cfc172804b00b20c341dc8329017a0ef20e3c245082a009c0e383c48207009c12282ef02060eda013c059004d05f6000817c835b114c06f80e708bd01660568260804f) (ReplayFast.packedGroup 5 0xb0c0148005000e053c056839d00a6044409a823d03aa10cc0798430800f09440a5818103ba097a002c14d01d20602001c00b0003000c0a880fd0006053c0008009045604ac09e8112800700840048005057a0054091813d079e045c08983b3001203740038003018e0354046806702ae09ea00ac00101fa002412740058036000600484990536001400481ed001e00840c68189031e000408b8111013e09f40e0806d039a025c0288313025e0472000c00509320084004818d031e0e740008035006e0054046808b011e005c0a582dc802f01d40f68021031e069c08e80a303a6035200ac0b50436051c07c80a7021a0792002c0210012063c0b6839904ae027c00280168027004c018826c802700c428a400f801e0084004801301fa09a405e812306860054115818f02be00040f6807b0076031c1d280d4802b003c00980fd04d202f4004822b00260054007802101fa007c13480bd0012063c15983f5037205cc04b816a802b003c00980fd04d202f4004801505660fd40dc80e280370024115401581fa048c1348343017a0084004815f052e07bc115818f040a00ec1d282488027003c0108013055e0b3c16681fd063e0a5a007c009001e0b5400a80ee801f03f4004800f043e03c401c83f5074a04e40dc400f8656002407a81c7007207841d2853d073a003c00d8087027e139c18c807280470114005401f84d20b42009c0090026007c07782690179007e0098009002b00e41ce814d02560442009c00905b9002e078800980260544005819d0012004c11f4009801600840c78009093206341408015028e004c05a83a900da00dc1f8801f00b2024410a81db0671007e0c7818d00da0624140801f059a072c1d4803701c20e24119812f054a00ac03c8114803f0b6415c81cb01c10056013800a802700240a5800b033a0114009818f06e5004e0058013020e0332009c009001606740a580fd068a0b641b9400b8012002c008c14b092603dc07284d501061342005c00900160044128824504ca00fc080822c802300240a4800b0282028400883f30176004c16680410241004e05e8264802305441708008801b099401f81c1048e08f401180eb085d002e01080a0801304741fa80090016007400880bb029a041c006813706de04ec1cf80b9002608ec01e805d00d1004e004800b003a00440a68107001a04dc1b7813b073e02e405d82ab0126036c16080bf00d100461cf8137068206a2005c3f5002206f4005804480230064021834505b1002e0ce800b0022001400c83a7008600240a780b5012a0d0409b822f0122042c01783f680230294094800100320e9c0218345046e))) (q (q (ReplayFast.packedGroup 3 0x16c00780150272005c187801902860fd40cf807d01bd006600080fb00420b3405b831505b60b7c1734017800600840c78001031a0a0400c80af040e045416981df00e209340328312802b000400180210016094c0b78185015e0094009c3db000e102c03783e6801f000400180fb004206340c4818f0212042c0e8814d07e204b4097804f039608f2005c14900130db40004003800203ec001400781660002002c001030a0092001c279002500060048001043e000c01f80010012012400780f100720114162839d0586099c08881c10182091c06140038002002410f8001004609440008009048a000c01c8295007e) (ReplayFast.packedGroup 2 0x3e002800b814203ec00040058002002c14a849901f6001403b80ca800b000c0058499052a011c00080fb02a2016c0028007064200fc0cf82af05660fd4025807d059214aa002c0010006094c0b78001015e10f40028012801700040058061047e002e0058003000e0004010818f0312063407d815100be)) (q (ReplayFast.packedGroup 1 0x14007800106de00441324001801e0b1c004800700060014000801d015e03fc1668265026204cc0d9800d043604541858057001205240a0808907f1) (ReplayFast.packedGroup 0 0x80050042002a000c0090006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10197 : (runProg 5 (evenMask 217) (s10197,get4 s10197 0) p10197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u62 (R u30 (R u22 Z1534 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1537 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1539 22) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u90 := (R (R (R (R (R Z5102 u14 14) u23 23) u26 26) u78 78) u87 87)
  have u96 := (R (R (R (R (R Z5105 u14 14) u23 23) u32 32) u78 78) u87 87)
  have good : Claims4 f s10197 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z2252 43),(R (R Z5160 u14 14) u78 78),(R u65 Z19 65)⟩,⟨(R u107 Z557 107),(R u113 Z2555 113),(R (R Z6730 u64 64) u128 128),(R u107 Z557 107)⟩,⟨Z1254,(R Z2889 u104 104),(R (R Z7629 u64 64) u128 128),Z1254⟩,⟨(R u109 Z1924 109),Z3684,(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨(R u1 Z100 1),(R u45 Z2311 45),Z6046,(R u1 Z100 1)⟩,⟨Z773,(R Z2652 u20 20),(R (R (R Z7000 u64 64) u92 92) u128 128),Z773⟩,⟨(R Z1408 u92 92),(R u107 Z3031 107),(R Z7819 u104 104),(R Z1408 u92 92)⟩,⟨(R Z2047 u104 104),Z3860,(R Z2047 u104 104),(R Z2047 u104 104)⟩⟩,⟨⟨(R u22 Z263 22),(R u62 (R u45 Z2332 45) 62),(R Z6326 u104 104),(R u22 Z263 22)⟩,⟨(R (R Z960 u17 17) u20 20),(R u113 Z2720 113),(R (R Z7286 u64 64) u128 128),(R (R Z960 u17 17) u20 20)⟩,⟨Z1572,(R u109 (R u93 Z3147 93) 109),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z4763 u14 14) u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z393,(R (R Z2485 u104 104) u128 128),Z6482,Z393⟩,⟨(R u22 Z1098 22),(R Z2835 u87 87),(R (R Z7433 u64 64) u128 128),(R u22 Z1098 22)⟩,⟨(R u107 Z1815 107),Z3465,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u107 Z2228 107),(R (R Z4972 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u107 Z2272 107),(R (R Z5189 u14 14) u78 78),(R u65 Z25 65)⟩,⟨(R Z590 u16 16),(R u49 Z2579 49),(R (R Z6880 u64 64) u128 128),(R Z590 u16 16)⟩,⟨(R u90 Z1341 90),(R u113 Z2937 113),(R Z7674 u104 104),(R u90 Z1341 90)⟩,⟨Z1979,Z3758,Z1979,Z1979⟩⟩,⟨⟨(R Z164 u20 20),(R u109 Z2316 109),Z6086,(R Z164 u20 20)⟩,⟨(R u96 Z809 96),(R u84 Z2664 84),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u96 Z809 96)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(R u107 Z3042 107),(R Z7834 u104 104),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨Z2053,Z3868,Z2053,Z2053⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R u45 (R u43 Z2383 43) 45),(R (R Z6348 u64 64) u128 128),(R (R Z299 u78 78) u86 86)⟩,⟨(R u84 Z1016 84),(R u62 (R u22 Z2749 22) 62),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u84 Z1016 84)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R u62 Z3179 62) u64 64),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨Z2178,Z4869,Z2178,Z2178⟩⟩,⟨⟨Z459,(R u113 Z2511 113),Z6518,Z459⟩,⟨(R u30 (R u22 Z1106 22) 30),Z2840,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1853,Z3500,Z1853,Z1853⟩,⟨(R u107 Z2233 107),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z2276 107),Z5789,(R u1 Z36 1)⟩,⟨(R Z615 u92 92),(R u113 Z2613 113),(R Z6930 u16 16),(R Z615 u92 92)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R u90 Z2982 90),Z7679,(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R Z1990 u104 104),Z3763,(R Z1990 u104 104),(R Z1990 u104 104)⟩⟩,⟨⟨(R u84 Z187 84),(R u109 Z2322 109),Z6110,(R u84 Z187 84)⟩,⟨(R u96 Z822 96),(R u84 Z2673 84),(R (R Z7106 u64 64) u128 128),(R u96 Z822 96)⟩,⟨(R u93 Z1506 93),(R Z3075 u64 64),(R (R Z7845 u64 64) u128 128),(R u93 Z1506 93)⟩,⟨Z2059,Z3880,Z2059,Z2059⟩⟩,⟨⟨(R Z347 u87 87),(R u109 (R u107 Z2409 107) 109),(R Z6428 u104 104),(R Z347 u87 87)⟩,⟨(R u84 Z1028 84),(R (R Z2782 u86 86) u126 126),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u84 Z1028 84)⟩,⟨(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),Z3351,(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128)⟩,⟨Z2206,Z4885,Z2206,Z2206⟩⟩,⟨⟨(R Z507 u78 78),(R u49 Z2523 49),(R Z6658 u104 104),(R Z507 u78 78)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z2846,(R (R Z7563 u64 64) u128 128),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1863,Z3582,Z1863,Z1863⟩,⟨(R u107 Z2238 107),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z2301 45),Z5954,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2626,(R Z6965 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1362,(R u43 Z3005 43),(R (R Z7729 u64 64) u128 128),Z1362⟩,⟨Z2018,Z3800,Z2018,Z2018⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z2326 109),(R (R Z6230 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R u113 Z2712 113),(R (R Z7214 u64 64) u128 128),(R u90 (R u84 Z923 84) 90)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z7852 u64 64) u128 128),(R (R u93 Z1514 93) u94 94)⟩,⟨Z2066,(R (R Z4751 u14 14) u78 78),Z2066,Z2066⟩⟩,⟨⟨Z353,(R (R Z2458 u16 16) u64 64),(R Z6454 u92 92),Z353⟩,⟨Z1042,(R (R Z2786 u86 86) u126 126),(R Z7417 u104 104),Z1042⟩,⟨(R Z1780 u97 97),Z3434,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u43 Z2224 43),(R (R Z4914 u14 14) u78 78),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u107 Z547 107),(R u49 Z2532 49),(R (R Z6698 u64 64) u128 128),(R u107 Z547 107)⟩,⟨Z1201,Z2853,(R (R Z7617 u64 64) u128 128),Z1201⟩,⟨Z1887,Z3633,Z1887,Z1887⟩,⟨(R u43 Z2243 43),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z2269 107),(R (R Z5164 u14 14) u78 78),(R u65 Z20 65)⟩,⟨(R u107 Z558 107),(R u113 Z2556 113),(R (R Z6763 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z2890 u104 104) u128 128),(R (R Z7631 u64 64) u128 128),(R (R Z1278 u17 17) u26 26)⟩,⟨(R u109 Z1931 109),Z3708,(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨Z139,(R u109 Z2313 109),Z6054,Z139⟩,⟨Z774,Z2659,(R (R Z7015 u64 64) u128 128),Z774⟩,⟨(R Z1409 u92 92),(R u107 Z3033 107),(R (R Z7829 u64 64) u128 128),(R Z1409 u92 92)⟩,⟨Z2048,Z3861,Z2048,Z2048⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u109 Z2356 109),(R Z6328 u104 104),(R (R Z294 u78 78) u86 86)⟩,⟨(R u84 Z970 84),(R u113 Z2725 113),(R (R Z7289 u64 64) u128 128),(R u84 Z970 84)⟩,⟨Z1591,(R u109 (R u93 Z3150 93) 109),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z4765 u14 14) u78 78),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2496 49),Z6486,(R u1 Z414 1)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z2837 u87 87),(R (R Z7447 u92 92) u104 104),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R u107 Z1819 107),Z3467,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u107 Z2229 107),(R (R Z4975 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z2273 107),(R (R Z5191 u14 14) u78 78),(R u65 Z28 65)⟩,⟨Z592,(R u49 Z2588 49),(R Z6901 u16 16),Z592⟩,⟨(R u90 Z1342 90),Z2946,(R Z7675 u104 104),(R u90 Z1342 90)⟩,⟨Z1986,Z3759,Z1986,Z1986⟩⟩,⟨⟨(R Z165 u20 20),(R u109 Z2317 109),Z6094,(R Z165 u20 20)⟩,⟨(R u96 Z811 96),(R u84 Z2669 84),(R (R Z7030 u64 64) u128 128),(R u96 Z811 96)⟩,⟨(R u93 Z1503 93),Z3052,(R Z7837 u104 104),(R u93 Z1503 93)⟩,⟨Z2055,Z3873,Z2055,Z2055⟩⟩,⟨⟨Z309,(R u45 (R u43 Z2393 43) 45),Z6354,Z309⟩,⟨(R u84 Z1018 84),(R u22 Z2750 22),(R Z7325 u16 16),(R u84 Z1018 84)⟩,⟨(R u96 Z1659 96),(R Z3234 u64 64),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨Z2202,Z4872,Z2202,Z2202⟩⟩,⟨⟨(R u90 Z495 90),(R u113 Z2512 113),(R Z6554 u92 92),(R u90 Z495 90)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z2841,(R (R Z7485 u64 64) u128 128),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1858,Z3506,Z1858,Z1858⟩,⟨(R u107 Z2234 107),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z2277 107),Z5792,(R u1 Z39 1)⟩,⟨(R u109 Z657 109),(R u113 Z2614 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R u90 Z2987 90),Z7682,(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R Z1991 u104 104),Z3764,(R Z1991 u104 104),(R Z1991 u104 104)⟩⟩,⟨⟨Z189,(R u109 Z2323 109),Z6154,Z189⟩,⟨(R u96 Z823 96),(R u84 Z2674 84),(R (R Z7117 u64 64) u128 128),(R u96 Z823 96)⟩,⟨(R u93 Z1507 93),(R Z3077 u64 64),(R (R Z7848 u64 64) u128 128),(R u93 Z1507 93)⟩,⟨Z2061,Z3881,Z2061,Z2061⟩⟩,⟨⟨(R Z349 u87 87),(R u109 (R u107 Z2419 107) 109),(R (R Z6446 u64 64) u128 128),(R Z349 u87 87)⟩,⟨(R u84 Z1031 84),(R Z2783 u86 86),(R (R Z7337 u16 16) u104 104),(R u84 Z1031 84)⟩,⟨Z1731,Z3352,Z1731,Z1731⟩,⟨(R u43 Z2213 43),(R (R Z4904 u14 14) u78 78),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u43 Z519 43),(R u49 Z2525 49),(R Z6662 u104 104),(R u43 Z519 43)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z2847,Z7574,(R u30 (R u22 Z1113 22) 30)⟩,⟨(R Z1884 u104 104),Z3613,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z2306 45),Z5956,(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2628,(R (R Z6970 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1365,(R u43 Z3009 43),(R (R Z7755 u92 92) u104 104),Z1365⟩,⟨(R Z2043 u104 104),Z3825,(R Z2043 u104 104),(R Z2043 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z2327 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R u113 Z2713 113),(R (R Z7226 u64 64) u128 128),(R u90 (R u84 Z924 84) 90)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z3103 u92 92) u128 128),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨Z2068,(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),Z2068,Z2068⟩⟩,⟨⟨Z381,(R (R Z2460 u16 16) u64 64),Z6466,Z381⟩,⟨(R u93 Z1088 93),Z2795,Z7419,(R u93 Z1088 93)⟩,⟨(R Z1781 u97 97),Z3460,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u43 Z2225 43),(R (R Z4918 u14 14) u78 78),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u107 Z548 107),(R u113 Z2549 113),(R (R Z6700 u64 64) u128 128),(R u107 Z548 107)⟩,⟨(R u96 (R u84 Z1244 84) 96),Z2856,(R Z7619 u104 104),(R u96 (R u84 Z1244 84) 96)⟩,⟨(R Z1888 u104 104),Z3641,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u43 Z2248 43),(R (R Z5135 u14 14) u78 78),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z2270 107),(R (R Z5173 u14 14) u78 78),(R u65 Z21 65)⟩,⟨Z579,(R u113 Z2557 113),(R (R Z6817 u64 64) u128 128),Z579⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z2891 u104 104) u128 128),(R (R Z7632 u64 64) u128 128),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z1943,Z3719,Z1943,Z1943⟩⟩,⟨⟨Z141,(R u109 Z2314 109),Z6058,Z141⟩,⟨Z775,(R u84 Z2661 84),(R (R Z7021 u64 64) u128 128),Z775⟩,⟨(R Z1410 u92 92),(R u107 Z3035 107),(R (R Z7831 u64 64) u128 128),(R Z1410 u92 92)⟩,⟨Z2050,Z3863,Z2050,Z2050⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R u109 Z2357 109),Z6334,(R (R Z297 u78 78) u86 86)⟩,⟨(R u84 Z971 84),(R u113 Z2726 113),(R (R Z7291 u64 64) u128 128),(R u84 Z971 84)⟩,⟨(R u96 (R u93 Z1599 93) 96),(R u109 (R u93 Z3151 93) 109),(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z4767 u14 14) u78 78),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z437 65),(R u113 Z2506 113),(R (R Z6490 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z2838 u87 87),(R Z7468 u104 104),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u107 Z1827 107),Z3489,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u107 Z2274 107),(R (R Z5528 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z602,(R u113 Z2602 113),(R (R Z6916 u64 64) u128 128),Z602⟩,⟨(R u90 Z1343 90),(R u62 Z2958 62),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u90 Z1343 90)⟩,⟨Z1988,Z3760,Z1988,Z1988⟩⟩,⟨⟨Z176,(R u109 Z2320 109),(R (R Z6098 u64 64) u128 128),Z176⟩,⟨(R u96 Z813 96),Z2671,(R (R Z7033 u64 64) u128 128),(R u96 Z813 96)⟩,⟨(R u93 Z1504 93),Z3061,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u93 Z1504 93)⟩,⟨Z2056,Z3875,Z2056,Z2056⟩⟩,⟨⟨Z328,(R u45 (R u43 Z2394 43) 45),Z6386,Z328⟩,⟨(R u84 Z1019 84),Z2763,(R (R Z7326 u16 16) u104 104),(R u84 Z1019 84)⟩,⟨(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(R Z3260 u128 128),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128)⟩,⟨Z2203,Z4876,Z2203,Z2203⟩⟩,⟨⟨(R u90 Z501 90),(R u113 Z2515 113),(R (R Z6628 u64 64) u128 128),(R u90 Z501 90)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z2843,(R (R Z7500 u64 64) u128 128),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1859,Z3553,Z1859,Z1859⟩,⟨(R u107 Z2235 107),(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z2278 107),Z5798,(R u65 Z62 65)⟩,⟨(R u109 Z659 109),(R u113 Z2616 113),(R (R Z6945 u64 64) u128 128),(R u109 Z659 109)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R u90 Z2992 90),(R (R Z7684 u64 64) u128 128),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R Z1993 u104 104),Z3794,(R Z1993 u104 104),(R Z1993 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z2324 109),Z6186,(R u65 Z221 65)⟩,⟨(R Z825 u78 78),Z2681,(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z825 u78 78)⟩,⟨(R u93 Z1509 93),(R Z3078 u64 64),(R (R Z7850 u64 64) u128 128),(R u93 Z1509 93)⟩,⟨Z2062,Z3885,Z2062,Z2062⟩⟩,⟨⟨(R Z350 u87 87),(R u109 (R u107 Z2420 107) 109),(R (R Z6448 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z2784 u86 86) u126 126),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1754 u33 33),Z3357,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u43 Z2222 43),(R (R Z4909 u14 14) u78 78),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u43 Z522 43),(R u49 Z2528 49),Z6690,(R u43 Z522 43)⟩,⟨(R u22 Z1114 22),Z2850,(R (R Z7577 u64 64) u128 128),(R u22 Z1114 22)⟩,⟨(R Z1885 u104 104),Z3620,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u107 Z2240 107),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z2308 45),Z6014,(R u65 Z71 65)⟩,⟨(R Z746 u16 16),Z2645,Z6978,(R Z746 u16 16)⟩,⟨Z1384,(R u43 Z3018 43),(R (R (R Z7765 u64 64) u92 92) u128 128),Z1384⟩,⟨(R Z2044 u104 104),Z3830,(R Z2044 u104 104),(R Z2044 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2328 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z936,(R u113 Z2714 113),(R (R Z7277 u64 64) u128 128),Z936⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z3104 u92 92) u128 128),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2069,(R (R Z4756 u14 14) u78 78),Z2069,Z2069⟩⟩,⟨⟨Z382,(R (R Z2482 u104 104) u128 128),(R Z6470 u104 104),Z382⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R Z2810 u23 23),(R (R Z7422 u64 64) u128 128),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨(R Z1782 u97 97),Z3463,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u107 Z2226 107),(R (R Z4920 u14 14) u78 78),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u107 Z551 107),(R u113 Z2553 113),(R (R Z6710 u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R u96 (R u84 Z1245 84) 96),Z2859,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u96 (R u84 Z1245 84) 96)⟩,⟨(R Z1889 u104 104),Z3654,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u43 Z2249 43),(R (R Z5137 u14 14) u78 78),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z2271 107),(R (R Z5184 u14 14) u78 78),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),(R u113 Z2558 113),(R Z6870 u104 104),(R Z588 u16 16)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R u113 Z2928 113),(R Z7673 u104 104),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z1975,Z3756,Z1975,Z1975⟩⟩,⟨⟨Z159,(R u109 Z2315 109),(R Z6062 u92 92),Z159⟩,⟨Z776,(R u84 Z2663 84),(R Z7023 u104 104),Z776⟩,⟨Z1423,(R u107 Z3037 107),(R Z7833 u104 104),Z1423⟩,⟨Z2052,Z3866,Z2052,Z2052⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u109 Z2360 109),(R (R Z6346 u64 64) u128 128),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z988 u81 81) u87 87),Z2734,(R (R Z7301 u16 16) u104 104),(R (R Z988 u81 81) u87 87)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R u62 (R u30 Z3176 30) 62),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨Z2175,Z4868,Z2175,Z2175⟩⟩,⟨⟨(R u65 Z440 65),(R u113 Z2507 113),(R (R Z6492 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z2839 u87 87),(R Z7475 u104 104),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u107 Z1828 107),Z3498,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u107 Z2232 107),(R (R Z5070 u14 14) u78 78),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z2275 107),(R (R Z5580 u23 23) u87 87),Z35⟩,⟨Z604,(R u113 Z2605 113),(R Z6925 u16 16),Z604⟩,⟨(R u90 Z1353 90),(R u90 Z2976 90),Z7678,(R u90 Z1353 90)⟩,⟨Z1989,Z3762,Z1989,Z1989⟩⟩,⟨⟨(R u84 Z177 84),(R u109 Z2321 109),(R (R Z6100 u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R u96 Z820 96),(R u84 Z2672 84),(R (R Z7036 u64 64) u128 128),(R u96 Z820 96)⟩,⟨(R u93 Z1505 93),Z3067,Z7843,(R u93 Z1505 93)⟩,⟨Z2057,Z3878,Z2057,Z2057⟩⟩,⟨⟨Z331,(R u45 (R u43 Z2395 43) 45),(R Z6426 u104 104),Z331⟩,⟨(R u84 Z1027 84),Z2772,(R Z7330 u16 16),(R u84 Z1027 84)⟩,⟨(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(R Z3261 u128 128),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128)⟩,⟨Z2204,Z4879,Z2204,Z2204⟩⟩,⟨⟨(R u90 Z505 90),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z6650 u64 64) u128 128),(R u90 Z505 90)⟩,⟨(R u22 Z1111 22),Z2844,(R (R Z7511 u64 64) u128 128),(R u22 Z1111 22)⟩,⟨Z1862,Z3572,Z1862,Z1862⟩,⟨(R u107 Z2236 107),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z2300 45),Z5819,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u113 Z2617 113),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z2993 u126 126),(R (R Z7686 u64 64) u128 128),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2006,Z3799,Z2006,Z2006⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z2325 109),Z6218,(R u65 Z225 65)⟩,⟨(R (R (R Z907 u17 17) u20 20) u26 26),(R u113 Z2708 113),(R Z7175 u16 16),(R (R (R Z907 u17 17) u20 20) u26 26)⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z7851 u64 64) u128 128),(R (R u93 Z1513 93) u94 94)⟩,⟨Z2065,(R (R Z4733 u14 14) u78 78),Z2065,Z2065⟩⟩,⟨⟨(R Z351 u87 87),(R u109 (R u107 Z2421 107) 109),Z6450,(R Z351 u87 87)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z2785 u86 86) u126 126),Z7411,(R (R u84 Z1040 84) u92 92)⟩,⟨Z1768,Z3359,Z1768,Z1768⟩,⟨(R u43 Z2223 43),(R (R Z4912 u14 14) u78 78),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u43 Z531 43),(R u49 Z2529 49),Z6694,(R u43 Z531 43)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z2852,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R Z1886 u104 104),Z3632,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u107 Z2241 107),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z2310 45),Z6034,(R u1 Z91 1)⟩,⟨(R Z747 u16 16),(R Z2651 u20 20),(R (R Z6981 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R Z1407 u92 92),(R u107 Z3028 107),(R (R Z7814 u64 64) u128 128),(R Z1407 u92 92)⟩,⟨(R Z2046 u104 104),Z3858,(R Z2046 u104 104),(R Z2046 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z2330 45),Z6302,(R u65 Z239 65)⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R u113 Z2718 113),(R Z7279 u104 104),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,⟨(R (R u93 Z1517 93) u94 94),(R u62 (R u45 Z3108 45) 62),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z4759 u14 14) u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z390,(R Z2483 u104 104),Z6478,Z390⟩,⟨(R u30 (R u22 Z1097 22) 30),Z2819,Z7430,(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u43 Z1789 43),Z3464,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u107 Z2227 107),(R (R Z4923 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u107 Z556 107),(R u113 Z2554 113),(R (R Z6712 u64 64) u128 128),(R u107 Z556 107)⟩,⟨(R u96 Z1247 96),Z2870,(R (R Z7626 u64 64) u128 128),(R u96 Z1247 96)⟩,⟨(R u109 Z1918 109),Z3683,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u43 Z2251 43),(R (R Z5158 u14 14) u78 78),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10197 ok10197)
