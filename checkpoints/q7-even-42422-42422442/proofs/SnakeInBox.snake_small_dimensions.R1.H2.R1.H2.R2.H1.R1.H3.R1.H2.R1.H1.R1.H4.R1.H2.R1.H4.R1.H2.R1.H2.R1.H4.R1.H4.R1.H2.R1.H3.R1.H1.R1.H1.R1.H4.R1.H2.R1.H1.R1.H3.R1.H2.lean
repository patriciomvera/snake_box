import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s37935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902398014) (lf 6567806592340562624548) (lf 57349)) (node (lf 10671579283) (lf 927851487487967304) (lf 10671579283) (lf 10671579283)) (node (lf 16845856939) (lf 7527109338470707314718) (lf 16845856939) (lf 16845856939)) (node (lf 2023647) (lf 950352990869733412) (lf 2023647) (lf 2023647))) (node (node (lf 92918464454791) (lf 3309863) (lf 855785096081817648) (lf 92918464454791)) (node (lf 127005875314855) (lf 92368640737296) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581233) (lf 9371783753541599313964) (lf 1581233) (lf 1581233)) (node (lf 16980353229) (lf 792721504474628104) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926403964941) (lf 8264961083723387158552) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 9298113878533520130106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 828760197366693900) (lf 7986815079) (lf 7986815079))) (node (node (lf 5704458261) (lf 1144021517937393688) (lf 5704458261) (lf 5704458261)) (node (lf 105564995911824) (lf 900819985864507420) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750412361) (lf 139654889193596) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 765702107344224292) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 17047716032) (lf 855785095276511268) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 14228676692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 112160789856286) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 1004407181648838694) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454313395251101828) (lf 3506487) (lf 1062950679075455026) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 9297996761853464100880) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 139649520484396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304993) (lf 828755799051681800) (lf 15101304993) (lf 15101304993))) (node (node (lf 44531361898505) (lf 3309933) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686285) (lf 9298059816646293913624) (lf 11879686285) (lf 11879686285)) (node (lf 59928820162573) (lf 8265069192104676802624) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 792721504877281294) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080563219) (lf 878301993499017246) (lf 2080563219) (lf 2080563219)) (node (lf 7852154901) (lf 1144016568389681180) (lf 7852154901) (lf 7852154901)) (node (lf 114912724066449) (lf 950356287794053132) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1071947981517602854) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 8560081975002093977638) (lf 10000375941)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691405495) (lf 7379517376979811090472) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007643) (lf 122607895969840) (lf 1007643) (lf 1007643))) (node (node (lf 42332338626571) (lf 3195205) (lf 8781587032269226901566) (lf 42332338626571)) (node (lf 101716168319113) (lf 9372080975723843518480) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 792721504743063564) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 7449600049) (lf 139648178307096) (lf 7449600049) (lf 7449600049)) (node (lf 130305886822541) (lf 9371864833728054919240) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 801728704534691860) (lf 15772246187) (lf 15772246187))) (node (node (lf 1261021641035644936) (lf 878307492667850806) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669479) (lf 1008919572671741980) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 950352989795991572) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105719896) (lf 1044931881311469616) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 828760199379959850) (lf 13355835527)) (node (lf 1400995) (lf 837748699420655632) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 112161460944936) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956932425629850) (lf 134154580066420) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112709673787525) (lf 3539279) (lf 112709673787525) (lf 112709673787525)) (node (lf 7181017131) (lf 8264852997332330070040) (lf 7181017131) (lf 7181017131)) (node (lf 99135164195684672269221896) (lf 8265006138411358617658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 6494001588452941152268) (lf 7852564549) (lf 7852564549))) (node (node (lf 7674638247921714299016) (lf 1008913528579162128) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477609) (lf 837761893560287260) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967751) (lf 138552156323916) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 7674638249566820237332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307280490633) (lf 12483584058) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532897448) (lf 92369580261406) (lf 105565532897448) (lf 105565532897448)) (node (lf 974931) (lf 122607493185586) (lf 974931) (lf 974931)) (node (lf 16846250171) (lf 1062953976402378814) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138821) (lf 17114816759) (lf 8707628904894762926116) (lf 1138821)) (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 16980074669) (lf 9297996769550045495326) (lf 16980074669) (lf 16980074669)) (node (lf 2023575) (lf 950357388916310052) (lf 2023575) (lf 2023575))) (node (node (lf 110512261111943) (lf 3244331) (lf 1098979475960266800) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 7527046280379342618640) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953526433) (lf 8265042159511796252716) (lf 12953526433) (lf 12953526433)) (node (lf 1040479) (lf 1044923083607834632) (lf 1040479) (lf 1040479))) (node (node (lf 113810124955783) (lf 3473761) (lf 113810124955783) (lf 113810124955783)) (node (lf 59926403915789) (lf 7527109335172172431384) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 138550948364346) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 882806691430170636) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 107214597963804) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691405331) (lf 1008906378532012060) (lf 3691405331) (lf 3691405331)) (node (lf 44535388905489) (lf 1004392885984198664) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 855774099891798052) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483101701) (lf 16913268928) (lf 1062950678135930916) (lf 2483101701)) (node (lf 105014166282383) (lf 15033172035) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 8265096195010743402526) (lf 8523358271) (lf 8523358271)) (node (lf 15101272217) (lf 950357389318963242) (lf 15101272217) (lf 15101272217))) (node (node (lf 9597722763) (lf 3440955) (lf 9002947954557074407474) (lf 9597722763)) (node (lf 101716168335525) (lf 105562780467216) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377215173) (lf 102266795671606) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 1044936277747367944) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 44533509398541) (lf 3375481) (lf 44533509398541) (lf 44533509398541)) (node (lf 15906218149) (lf 9298077831044803428376) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541313192) (lf 1098966279539032078) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3691175943) (lf 1008913529518686238) (lf 3691175943) (lf 3691175943)) (node (lf 169332575600660) (lf 954868679756480540) (lf 169332575600660) (lf 169332575600660)) (node (lf 1008921229322190992) (lf 1004407179904008204) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800631) (lf 855777398426681386) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 855785095410728998) (lf 13221666949)) (node (lf 123708011454617) (lf 6715299469142098378768) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117047) (lf 9371765736944066543656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810635) (lf 1071979318672736304) (lf 1810635) (lf 1810635))) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521225897) (lf 837753097467166744) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503843527) (lf 116560447045686) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 882793497290637324) (lf 1925283) (lf 1925283))) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449436199) (lf 819741997224149020) (lf 7449436199) (lf 7449436199)) (node (lf 8707800064226900869260) (lf 9298113886230101524552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590604) (lf 1098966279941685268) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1261056275853262856) (lf 918841538581725238) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135802505322663) (lf 1135023662652096540) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 1062965520469164052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389615675) (lf 101167016443954) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3408159) (lf 1044936280029069354) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1134986279256293392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369008) (lf 123156577386536) (lf 21475369008) (lf 21475369008)) (node (lf 6510321693) (lf 1098994320709419076) (lf 6510321693) (lf 6510321693))) (node (node (lf 918813498284261508) (lf 3391829) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129204227498123) (lf 7822176175558769311768) (lf 129204227498123) (lf 129204227498123)) (node (lf 110514274869385) (lf 8265042167208377647162) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 6567806579146423091212) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 1144021517400522768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941055115281) (lf 927833887449874460) (lf 26941055115281) (lf 26941055115281)) (node (lf 113813078204559) (lf 9371900865823608832078) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 7674647256766074994708) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428072601) (lf 954870336271843392) (lf 119309428072601) (lf 119309428072601)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 122608298491966) (lf 581655) (lf 581655)) (node (lf 1711436586065690716) (lf 1044949473497514064) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1138823) (lf 17114718399) (lf 7231916400593078714404) (lf 1138823)) (node (lf 1279072873654468628) (lf 954875284275494988) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16913006778) (lf 7822284265248361283614) (lf 16913006778) (lf 16913006778)) (node (lf 729173) (lf 950367284521107492) (lf 729173) (lf 729173))) (node (node (lf 110511187370117) (lf 3375413) (lf 9002866888664269963312) (lf 110511187370117)) (node (lf 26940786663461) (lf 6863008529720864587792) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 9371864818334892130348) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 6493992579054663139336) (lf 2089183) (lf 2089183))) (node (node (lf 927828394321764490) (lf 3162467) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 95119232770189) (lf 9371783742546483036184) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 8265042170506912530496) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1098979473544347660) (lf 16040911047) (lf 16040911047))) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 864793387331960860) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396644407632368042000) (lf 116010825875464) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664576213) (lf 1071946882005975076) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 8707800041680603316260) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 1144037459110920259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 9298167906335885885470) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 950373881993625642) (lf 1007709) (lf 1007709))) (node (node (lf 10403045515) (lf 3375425) (lf 1062957276547874884) (lf 10403045515)) (node (lf 97318121824393) (lf 109960827043856) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 7822284278442500816950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750796) (lf 3473785) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288686631) (lf 9371873814539030609944) (lf 3288686631) (lf 3288686631)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 7010555459613533536270) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282175639) (lf 900812289282998307) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578646) (lf 954873077803057180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696403) (lf 1004396184921784334) (lf 696403) (lf 696403)) (node (lf 17114783927) (lf 1062942981286101034) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 8707718977986822127654) (lf 2617319431)) (node (lf 1008911880453079192) (lf 8264825971336519286800) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200551866527) (lf 9297996775047603634216) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 950367285460631602) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017446539126980612) (lf 3539273) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8560118009301034123428) (lf 1008889885857382424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1071944681640542220) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3506559) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228177935) (lf 918821190502694940) (lf 4228177935) (lf 4228177935)) (node (lf 1695823) (lf 9371954905720602493000) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 7674584206371291693076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715094462613) (lf 12214255651) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 1144037459110920220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 116009618112550) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255266875) (lf 104465953980478) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 40134926082057) (lf 3522847) (lf 9002866885365735079978) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 6715326490739862650896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389105) (lf 6863008545114027376684) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369933) (lf 828739306377019400) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 112162668904506) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 8781415867995595816972) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 878307490654584856) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 1134999473395925020) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 123159530176596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 1062950677062189076) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7969822190145161576596) (lf 12886237248) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957843482) (lf 9297933719155262193694) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827033) (lf 127558315409512) (lf 1827033) (lf 1827033)) (node (lf 16980549869) (lf 1062977066146562152) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1204363) (lf 17114833089) (lf 9002803831672416895012) (lf 1204363)) (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 9371810767442782191646) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288921) (lf 1099000915631702052) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261177481) (lf 3522869) (lf 9003083061446384140336) (lf 110512261177481)) (node (lf 57727649128487) (lf 9297978747454954586128) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 828753600028393480) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125901) (lf 9371810764144247308312) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9003074034455920082956) (lf 1908841) (lf 1908841))) (node (node (lf 1677910035) (lf 1335324) (lf 1677910035) (lf 1677910035)) (node (lf 1089971177395601554) (lf 954865381221548060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 116009215295500) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554908754132) (lf 101166211137574) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 828755801064947750) (lf 9463472261)) (node (lf 88521357598865) (lf 16913031292) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228309023) (lf 9372080983420424912926) (lf 4228309023) (lf 4228309023)) (node (lf 1007699) (lf 1071979318270083114) (lf 1007699) (lf 1007699))) (node (node (lf 13624500363) (lf 3506497) (lf 1062977067757174888) (lf 13624500363)) (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228259879) (lf 123155503644696) (lf 4228259879) (lf 4228259879)) (node (lf 130306960662733) (lf 9372081002112122585152) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 8781587005880947834894) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282224791) (lf 11274616867) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957911) (lf 13690830876) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 116009215361044) (lf 1728707) (lf 1728707)) (node (lf 1693418338862825560) (lf 101166882226224) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 7231916403891613597738) (lf 11208302727)) (node (lf 319523) (lf 711647907975233552) (lf 319523) (lf 319523)) (node (lf 1144019871287689374) (lf 7527172394363048755240) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1728667) (lf 127557510299752) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 6346391613663047041048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120437257) (lf 9372080996614564446262) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 828752500785184780) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559497) (lf 878301992559493136) (lf 114910844559497) (lf 114910844559497)) (node (lf 1450033) (lf 10603446300) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 116561923440716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 828755799856988180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 6715371534432717832222) (lf 106115288719513) (lf 106115288719513)) (node (lf 729171) (lf 116010289201200) (lf 729171) (lf 729171)) (node (lf 16980598971) (lf 129754721419372) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 9003083058147849257002) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 86871082516496) (lf 3691323431) (lf 3691323431)) (node (lf 12953526449) (lf 9371765739143089799212) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 9002677715489687502856) (lf 15101305037) (lf 15101305037))) (node (node (lf 5301739535) (lf 3490135) (lf 5301739535) (lf 5301739535)) (node (lf 26941055131661) (lf 8264916047727113371672) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668971721) (lf 9298086856935755857978) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 7010555458514021908492) (lf 15369543845) (lf 15369543845))) (node (node (lf 46730922074131) (lf 1008913529116033048) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446778294416) (lf 11543085084) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 9372081013107238862932) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 9002947938064399990804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 1135014321366990912) (lf 1269787) (lf 1269787)) (node (lf 12550824107) (lf 8264961087021922041886) (lf 12550824107) (lf 12550824107)) (node (lf 1728711) (lf 130856044986478) (lf 1728711) (lf 1728711)) (node (lf 2072797) (lf 828753601907441700) (lf 2072797) (lf 2072797)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 828755800930730020) (lf 90117)) (node (lf 10671579275) (lf 954873085252239432) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 7600896314765679738910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826967) (lf 1004396186398179364) (lf 1826967) (lf 1826967))) (node (node (lf 110510650499207) (lf 3326247) (lf 936849889374634032) (lf 110510650499207)) (node (lf 127005875298439) (lf 6715389541134645952528) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581217) (lf 105564659515436) (lf 1581217) (lf 1581217)) (node (lf 1135030266232471756) (lf 101165808287752) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 123157785346106) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 7674647252368028483596) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946329093) (lf 107212987154460) (lf 1946329093) (lf 1946329093)) (node (lf 864788446778294416) (lf 918834384642424860) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523123217) (lf 116009886015530) (lf 44535523123217) (lf 44535523123217)) (node (lf 958579) (lf 792723705108496420) (lf 958579) (lf 958579)))) (node (node (node (lf 1089541) (lf 139654889996480) (lf 882806693040783396) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 9298077834343338311710) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 1062965521677123622) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793297612932) (lf 3522871) (lf 1071957878330212402) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 9371783738148436525072) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 8707628889501600137224) (lf 15101272273) (lf 15101272273))) (node (node (lf 44533509398543) (lf 3342701) (lf 44533509398543) (lf 44533509398543)) (node (lf 15906250925) (lf 9371846792941266337816) (lf 15906250925) (lf 15906250925)) (node (lf 59928551661581) (lf 113262583201856) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 101165808336910) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691175955) (lf 864780749256523806) (lf 3691175955) (lf 3691175955)) (node (lf 7852040213) (lf 900825483422728220) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556881) (lf 950357387305697292) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040503) (lf 792727003643379754) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074117765) (lf 3375377) (lf 8707655927592038826022) (lf 11074117765)) (node (lf 123708011454623) (lf 5829855753602429288464) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 8264961092519480180776) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 1004407182319927344) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143932939) (lf 3227973) (lf 9002947961154144174142) (lf 42333143932939)) (node (lf 128105521160357) (lf 711652306021744664) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 112162400469046) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 801728703997820940) (lf 1892515) (lf 1892515))) (node (node (lf 97317584773263) (lf 3506557) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449485327) (lf 9372080980121890029592) (lf 7449485327) (lf 7449485327)) (node (lf 130306960629901) (lf 8265069196502723313736) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 101165808386068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 900819985864507427) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 13825064988) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 950356288330924052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715971502168) (lf 1062946279820984368) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 8707664936990316838954) (lf 11208417415)) (node (lf 1466531) (lf 864770297587531792) (lf 1466531) (lf 1466531)) (node (lf 21475369022) (lf 8265069178910537269288) (lf 21475369022) (lf 21475369022)) (node (lf 6510321749) (lf 134155385372788) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552868493) (lf 3211601) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959775243) (lf 86871619387416) (lf 3959775243) (lf 3959775243)) (node (lf 99135754527523827993837576) (lf 105565599039546) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564517) (lf 828753600296828940) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674638256168252850316) (lf 10939924496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288670225) (lf 864783491727163420) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 139651667968076) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413527748780) (lf 8707655917696434176020) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007061) (lf 13087752250) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 9297915704756752678942) (lf 105565532897432) (lf 105565532897432)) (node (lf 679959) (lf 14161477792) (lf 679959) (lf 679959)) (node (lf 2072701) (lf 1071961175657136190) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 17114816703) (lf 9002776810074652622884) (lf 1204357)) (node (lf 837756402512576650) (lf 1135017070347386952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980123821) (lf 9371783745845017919518) (lf 16980123821) (lf 16980123821)) (node (lf 9076798002143725928598) (lf 1004400584444756004) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 84122371432581) (lf 3309867) (lf 7674701315354766327856) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 8264916043329066860560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953460897) (lf 109962706092076) (lf 12953460897) (lf 12953460897)) (node (lf 778271) (lf 1062937482117349384) (lf 778271) (lf 778271))) (node (node (lf 711647915559436422) (lf 3490145) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879686315) (lf 7822257240352062128152) (lf 11879686315) (lf 11879686315)) (node (lf 13893214411) (lf 139650460008506) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 936849886958714892) (lf 16577798375) (lf 16577798375))) (node (node (lf 83572884127876) (lf 102265520603164) (lf 83572884127876) (lf 83572884127876)) (node (lf 7717969971) (lf 12214255644) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395921) (lf 1004393985495842824) (lf 53331750395921) (lf 53331750395921)) (node (lf 958565) (lf 882795697656070180) (lf 958565) (lf 958565)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 1098979475154960420) (lf 4630585349)) (node (lf 105014032031895) (lf 15033983072) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823350956063) (lf 116558836432926) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 116010826154026) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403029131) (lf 3506491) (lf 9003074055346641010738) (lf 10403029131)) (node (lf 92919941079177) (lf 9298023783451228373008) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 9297996782744185028662) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1062950676256882696) (lf 843877) (lf 843877))) (node (node (lf 44533509398537) (lf 3408249) (lf 44533509398537) (lf 44533509398537)) (node (lf 130303739076749) (lf 9371864807339775852568) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 116561118134336) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108407095464) (lf 828752500919402510) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 1008911876090232860) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 1062965519932293132) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783987) (lf 882798996190953514) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 1044936279760633894) (lf 13221798021)) (node (lf 123708011454609) (lf 7084234350616960499728) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 7084387486198430908456) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1098994319367241776) (lf 2056413) (lf 2056413))) (node (node (lf 42334217707533) (lf 3408201) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104984289417) (lf 864774695634042904) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 9298113876334496874550) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 936836692819181580) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 3408255) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228210703) (lf 837756396002066460) (lf 4228210703) (lf 4228210703)) (node (lf 8707854109071898132620) (lf 9371900862525073948744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590572) (lf 6272631656766815633428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1261056275853246472) (lf 954870335600754742) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 7010591510958326464662) (lf 1144030862041055260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1098994317488193556) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523833451) (lf 855781796473192498) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 22541666230281) (lf 3440927) (lf 1062950678538584106) (lf 22541666230281)) (node (lf 95119098552453) (lf 1143993478645252112) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 9298167911833444024360) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 1062977069569114216) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837764100167843978) (lf 8264898033328603856920) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 828755799320117260) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 107212584484888) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 954855485616750620) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717199) (lf 123159127523406) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 8707664924895688933396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 11584834533905444192282) (lf 7822194193255813709854) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 974871) (lf 107762877620292) (lf 974871) (lf 974871)) (node (lf 1711436585663037532) (lf 1062963872007028816) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 7674638258362913259556) (lf 1204359)) (node (lf 1279072873654468620) (lf 1008918479804039244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16912957612) (lf 8265006123018195828766) (lf 16912957612) (lf 16912957612)) (node (lf 5973385241) (lf 1062965521542905892) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111941) (lf 3391797) (lf 8707746005082144538672) (lf 110512261111941)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 113261241024556) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 828752500516749320) (lf 1826975) (lf 1826975))) (node (node (lf 927828394321764486) (lf 3309923) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 109964048269376) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 8707718963693170966540) (lf 16040911015) (lf 16040911015))) (node (node (lf 116558232961156) (lf 116559171977244) (lf 116558232961156) (lf 116558232961156)) (node (lf 133602945163411) (lf 900822184887795740) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 1062965519663857672) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664461525) (lf 1098968479770247204) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 9002947946860493013028) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 1144037463741677664) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 9371954882630858309662) (lf 4228341791) (lf 4228341791)) (node (lf 761883) (lf 1044951123436044330) (lf 761883) (lf 761883))) (node (node (lf 11476787339) (lf 3408193) (lf 1098986073566904388) (lf 11476787339)) (node (lf 128104984289447) (lf 112159850332176) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750792) (lf 3506553) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228259883) (lf 8265096191712208519192) (lf 4228259883) (lf 4228259883)) (node (lf 130305886871693) (lf 9371954901322555981888) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 828760197500911630) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 900812289283219496) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 13422362652) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942163) (lf 1004399483456716814) (lf 942163) (lf 942163)) (node (lf 16577781943) (lf 1071950180540858410) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 6567833617236861780010) (lf 4765048839)) (node (lf 1008911880453079184) (lf 83572547584016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833759) (lf 9371783751342576058408) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826971) (lf 1062965522482430002) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017453136398098442) (lf 3391821) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8560081976655523119240) (lf 10200776728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 9371954895824997842998) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1098966279404814348) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559501) (lf 3539327) (lf 114910844559501) (lf 114910844559501)) (node (lf 7449600039) (lf 927828389891653660) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465414) (lf 138551887888456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944442740780) (lf 8707601874500905631764) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 88520954929289) (lf 12215148598) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 16912449564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 122606687879206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114833147) (lf 107764488863812) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 8707746001783609655338) (lf 79790579942186610048679940)) (node (lf 1026913085091496068) (lf 6862900443329807499280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575609) (lf 7527091331768779194412) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 7010393326728413020168) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 1053944578863022218) (lf 6862963498122637312024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 9298077849736501100602) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 1144006672784883740) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125297806) (lf 9298167936022699835476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017663182) (lf 1098979474081218580) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325107) (lf 9371720695450234617886) (lf 12819325107) (lf 12819325107)) (node (lf 1777863) (lf 129753110380627) (lf 1777863) (lf 1777863)) (node (lf 2072821) (lf 1099008062188847212) (lf 2072821) (lf 2072821))))) (node (node (node (node (lf 1597579) (lf 17114603713) (lf 828760198977306660) (lf 1597579)) (node (lf 10551960965571011592206) (lf 13826023502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 8265042151815214858270) (lf 4362592315) (lf 4362592315)) (node (lf 729161) (lf 950352991003951142) (lf 729161) (lf 729161))) (node (node (lf 110512261243017) (lf 3359031) (lf 855785096216035378) (lf 110512261243017)) (node (lf 57727112241161) (lf 7084387473004291375120) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042054213) (lf 123156845821996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 8560036922513145774088) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 26939175854093) (lf 3342697) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686309) (lf 7527172385566955733016) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 9298077853035035983936) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274569) (lf 738678309348737038) (lf 7047274569) (lf 7047274569))) (node (node (lf 2080579607) (lf 1597468) (lf 2080579607) (lf 2080579607)) (node (lf 1089973376418857106) (lf 1008908577555300380) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858284177) (lf 950349690724188172) (lf 114912858284177) (lf 114912858284177)) (node (lf 134706416615636) (lf 855775199403425830) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 8707628905994274553894) (lf 10000343173)) (node (lf 106113677910169) (lf 17046986878) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341879) (lf 94569274638376) (lf 8523341879) (lf 8523341879)) (node (lf 679963) (lf 1098994318964588586) (lf 679963) (lf 679963))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 1099008063799459948) (lf 7453250302387237781643)) (node (lf 101716705222821) (lf 9298167898639304491024) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 7822320307239519846454) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 738678309214519308) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059469) (lf 3375485) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288653839) (lf 9298167903037351002136) (lf 3288653839) (lf 3288653839)) (node (lf 121510062301325) (lf 7822338331533634011208) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 738678309751390228) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 11275624488) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 1135019264605519900) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 122606285127700) (lf 1990867) (lf 1990867)) (node (lf 206716105818216) (lf 855780696961564720) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 8560081977201117233194) (lf 13355786375)) (node (lf 352291) (lf 756683904920027152) (lf 352291) (lf 352291)) (node (lf 1144019321196298398) (lf 7822320299542938452008) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056395) (lf 127558315606120) (lf 2056395) (lf 2056395))) (node (node (lf 112709673787531) (lf 3408207) (lf 112709673787531) (lf 112709673787531)) (node (lf 1400875) (lf 6715326495137909162008) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844690577) (lf 878307490117713936) (lf 114910844690577) (lf 114910844690577)) (node (lf 3288703017) (lf 1134993975837704220) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644899552838074382) (lf 123158993305676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 8707628896098669903892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715631349909) (lf 1144021519950659638) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107875993) (lf 6862945487022662680606) (lf 101717107875993) (lf 101717107875993)) (node (lf 729159) (lf 122607358967856) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 134152767930484) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869320014209030) (lf 3326245) (lf 828760199782613040) (lf 79791760605869320014209030)) (node (lf 6912663591) (lf 9297870661063897497616) (lf 6912663591) (lf 6912663591)) (node (lf 12953526433) (lf 7527109346167288709164) (lf 12953526433) (lf 12953526433)) (node (lf 16980386013) (lf 738678308946083848) (lf 16980386013) (lf 16980386013))) (node (node (lf 5301854223) (lf 3359067) (lf 5301854223) (lf 5301854223)) (node (lf 59926672416811) (lf 94568200896536) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 9371873833230728282170) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8707655913298387664908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704425491) (lf 13087473688) (lf 5704425491) (lf 5704425491)) (node (lf 105564995944616) (lf 1144008871808172060) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523156041) (lf 138553498501216) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 9003056024455457079316) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080612379) (lf 1144019869408149568) (lf 2080612379) (lf 2080612379)) (node (lf 12550824091) (lf 100066161770526) (lf 12550824091) (lf 12550824091)) (node (lf 2023635) (lf 134154579869812) (lf 2023635) (lf 2023635)) (node (lf 16980549869) (lf 8560036937906308562980) (lf 16980549869) (lf 16980549869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 7231889378995314442276) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 1008916280780783688) (lf 12550660251) (lf 12550660251)) (node (lf 12953542829) (lf 8264979101420431556638) (lf 12953542829) (lf 12953542829)) (node (lf 2023623) (lf 950356289404665892) (lf 2023623) (lf 2023623))) (node (node (lf 92919001325703) (lf 3457321) (lf 1044936280431722544) (lf 92919001325703)) (node (lf 819747502366670982) (lf 6862963493724590800912) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115288670369) (lf 7527172396562072010796) (lf 106115288670369) (lf 106115288670369)) (node (lf 794719) (lf 855771899257929736) (lf 794719) (lf 794719))) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926672416805) (lf 9371765728147973521432) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 9298167921729048674362) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 8707664920497642422284) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704491029) (lf 92369915805724) (lf 5704491029) (lf 5704491029)) (node (lf 1466419) (lf 927841584031383580) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 116009215262728) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 801730904363253796) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 139654889996480) (lf 936849888569327652) (lf 872488965)) (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 113260301500446) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 950356289807319082) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 3359035) (lf 1098979476094484530) (lf 1006739467)) (node (lf 10920940892388331929608) (lf 7527136352371890192400) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125907840344261) (lf 7084387493895012302902) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 828759097586614280) (lf 15101272225) (lf 15101272225))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 130304007577741) (lf 7822338305145354944536) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 9298086860234290741312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 936836692953399310) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080563207) (lf 878307491057238046) (lf 2080563207) (lf 2080563207)) (node (lf 169328146415636) (lf 918839882200645660) (lf 169328146415636) (lf 169328146415636)) (node (lf 123709085524113) (lf 116010825908236) (lf 123709085524113) (lf 123709085524113)) (node (lf 974903) (lf 801734202898137130) (lf 974903) (lf 974903)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 9002803832771928522790) (lf 13221601413)) (node (lf 106113677861009) (lf 6198790635077291409424) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117051) (lf 100066832859176) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827037) (lf 950367285326413872) (lf 1827037) (lf 1827037))) (node (node (lf 15944059559941) (lf 3293509) (lf 9003083069142965534782) (lf 15944059559941)) (node (lf 128104447385737) (lf 774702701744455704) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 113261912113206) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 101165808320524) (lf 1990891) (lf 1990891))) (node (node (lf 114909770817679) (lf 3539325) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228210727) (lf 756691601501437980) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132676) (lf 113263120072776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 882793497827508244) (lf 1941613) (lf 1941613))) (node (node (lf 1261056275853262868) (lf 900819985864613942) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015642841239) (lf 1008922871206674460) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 116010825973780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 1071953479075741744) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 855785095679164458) (lf 13356032135)) (node (lf 1351717) (lf 1008885487810871312) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 8265096200508301541416) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 1071979319612260414) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3293521) (lf 112711552835717) (lf 112711552835717)) (node (lf 7181131819) (lf 9297870665461944008728) (lf 7181131819) (lf 7181131819)) (node (lf 99135754527527676485877768) (lf 9298023806540972556346) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 7010510422517748121612) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4362477585) (lf 900812289282998300) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967695) (lf 9372081008709192351820) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 9002803822876323872788) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 900827140743299136) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845495894168) (lf 9371702681051725103134) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778263) (lf 14966784160) (lf 778263) (lf 778263)) (node (lf 1711436586065756268) (lf 1098982773421408318) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1335429) (lf 17114783983) (lf 6567833613938326896676) (lf 1335429)) (node (lf 1279038238836817932) (lf 1144024269602144328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886425772) (lf 7379562407478526738462) (lf 12886425772) (lf 12886425772)) (node (lf 1777753) (lf 116010826104868) (lf 1777753) (lf 1777753))) (node (node (lf 92918464454789) (lf 3326251) (lf 8707718983484380266544) (lf 92918464454789)) (node (lf 1035927981061849222) (lf 94567664025616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1098966279136378888) (lf 1843423) (lf 1843423))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 8264979098121896673304) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 9372080998813587701818) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1044936278015803404) (lf 15638257863) (lf 15638257863))) (node (node (lf 954846693886673028) (lf 107214866432028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 63225610002451) (lf 1135007169977434140) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750363153) (lf 950352988990685192) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 1044925284241702948) (lf 958549) (lf 958549)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 7674701308757696561188) (lf 1409392645)) (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 9298113863140357341214) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627771322520) (lf 950363986388828202) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476770955) (lf 3522875) (lf 1062953978012991550) (lf 11476770955)) (node (lf 128104447402149) (lf 9371810759746200797200) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1098979473275912200) (lf 876645) (lf 876645))) (node (node (lf 10035244958226898321416) (lf 3424633) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 15906218125) (lf 113259898847256) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323595) (lf 9298113881832055013440) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 828755799454334990) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 11437260579116744491030) (lf 12885426204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008921229187940496) (lf 1098994316951322636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 936842191719497770) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 3358995) (lf 1062950678270148646) (lf 7231862348606289805445)) (node (lf 864779649745617040) (lf 7526956208386795044880) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911309471) (lf 8264979106917989695528) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810587) (lf 116010826219570) (lf 1810587) (lf 1810587))) (node (node (lf 42334217805837) (lf 3424585) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160329) (lf 918817891967795224) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 9371900852629469298742) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 1044923083876270092) (lf 1990819) (lf 1990819))) (node (node (lf 114908697043081) (lf 3441023) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449600043) (lf 864777994168942620) (lf 7449600043) (lf 7449600043)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 6493992585651732906004) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520954929301) (lf 1008906383028650038) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 15033171996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 116009483894820) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 1062947379332612146) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852274697) (lf 3473695) (lf 1098979475557613610) (lf 40133852274697)) (node (lf 774711505958748292) (lf 6198817656675055681552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575601) (lf 138549740404776) (lf 12953575601) (lf 12953575601)) (node (lf 8389369941) (lf 1099008065611399276) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891648401546) (lf 3490133) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1053944578930204834) (lf 92369177608216) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 9298059835337991585850) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 7010528436916257636364) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 878288798956634136) (lf 10403094675) (lf 10403094675)) (node (lf 35737416572945) (lf 1008898681950502940) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 882806691967041556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6789122479188201341064) (lf 1008913531800387648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751532957909034) (lf 8264916051025648255006) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 103367511432038938879508502) (lf 116011631378500) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2072827) (lf 1071971071261786192) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 8560081973902582349860) (lf 1335431)) (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16913006764) (lf 105563719991326) (lf 16913006764) (lf 16913006764)) (node (lf 6510288969) (lf 1062972118612672548) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001391241) (lf 3424565) (lf 9002947953457562779696) (lf 92919001391241)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 9371873825534146887724) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297))) (node (node (lf 927828394254614662) (lf 3178857) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11611234445) (lf 105563317338136) (lf 11611234445) (lf 11611234445)) (node (lf 15772246155) (lf 9371846814931498893376) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 8781587004781436207116) (lf 16577781927) (lf 16577781927))) (node (node (lf 116558434312324) (lf 116561319460892) (lf 116558434312324) (lf 116558434312324)) (node (lf 837769598262853778) (lf 918836583665713180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573325) (lf 950340894631034892) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135041812513980628) (lf 765703206855852070) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 9003074047650059616292) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 16912449571) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 138549069316126) (lf 8523341883) (lf 8523341883)) (node (lf 778267) (lf 1062965521945559082) (lf 778267) (lf 778267))) (node (node (lf 13624270987) (lf 3440961) (lf 1062963873617641552) (lf 13624270987)) (node (lf 101716168335497) (lf 113259361976336) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412634141899923931268) (lf 105565330604086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 828743704692031500) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288686607) (lf 116558433779736) (lf 3288686607) (lf 3288686607)) (node (lf 130306155323589) (lf 138551351017536) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 936849887092932622) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159251) (lf 1008898686447255592) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 1144024264971190300) (lf 105015777091763) (lf 105015777091763)) (node (lf 679955) (lf 1004407180038225934) (lf 679955) (lf 679955)) (node (lf 1144050111280365750) (lf 1098971778305130538) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 828759099868315690) (lf 9597689991)) (node (lf 1008911880453030032) (lf 9297843639466133225488) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864796144299327646) (lf 8265006128515753967656) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728715) (lf 116011228921918) (lf 1728715) (lf 1728715))) (node (node (lf 81000834017453136196747268) (lf 3457357) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8560118005452542083208) (lf 1134990677302804504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773257) (lf 878285499884830736) (lf 97317584773257) (lf 97317584773257)) (node (lf 7449403407) (lf 954849988058529820) (lf 7449403407) (lf 7449403407)) (node (lf 100948774286038799349235726) (lf 139651399532616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 828753600833699860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715631349911) (lf 12214362166) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 17046683676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 116009886548010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599027) (lf 114361558630480) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 8707908131370195288106) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 7084261372214724771856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691323553) (lf 8264961094718503436332) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389369885) (lf 720654014831771656) (lf 8389369885) (lf 8389369885))) (node (node (lf 2080514063) (lf 3424599) (lf 2080514063) (lf 2080514063)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 8265069188806141919290) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 6567833600744187363340) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 819749693805658140) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 138552693194836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017630414) (lf 9002893894868871446548) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7969822190145161576584) (lf 13087801408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325099) (lf 6863008537417445982238) (lf 12819325099) (lf 12819325099)) (node (lf 2023641) (lf 129756533358700) (lf 2023641) (lf 2023641)) (node (lf 16980484317) (lf 1099009161700474990) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1335443) (lf 16980385985) (lf 7674647265562168016932) (lf 1335443)) (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 109961766567966) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 1004396186532397094) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3408183) (lf 882806693980307506) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 8264979093723850162192) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9371954890327439704108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 9002758780282980319240) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44531361898509) (lf 3178861) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047028777) (lf 747685508603494414) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910023) (lf 139651063988252) (lf 1677910023) (lf 1677910023)) (node (lf 3422855189) (lf 12482723868) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573265) (lf 950350790235832332) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135041812513980628) (lf 1044926383753330726) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 828759099599880230) (lf 11074084997)) (node (lf 123705863954585) (lf 17047249022) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216672799) (lf 6863008542915004121128) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007691) (lf 950357389721616432) (lf 1007691) (lf 1007691))) (node (node (lf 1155085) (lf 3547567) (lf 1099009163311087726) (lf 1155085)) (node (lf 97318121808009) (lf 138548129792016) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 109963377180726) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 747685508469276684) (lf 1925351) (lf 1925351))) (node (node (lf 88520417992841) (lf 3391869) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449485351) (lf 9371954879332323426328) (lf 7449485351) (lf 7449485351)) (node (lf 130306155323533) (lf 8265060189303468556360) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 765699907515662356) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 11274838056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 1144026463994478620) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 950349691261059092) (lf 1728659) (lf 1728659)) (node (lf 206716105818200) (lf 882802294725836848) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 8707655929791062081578) (lf 10134610055)) (node (lf 1351843) (lf 774698303697944592) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9298059825442386935848) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 129756533555308) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835723) (lf 3440975) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959791659) (lf 6862900447727854010392) (lf 3959791659) (lf 3959791659)) (node (lf 57729796874249) (lf 7527136375461634375738) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637))) (node (node (lf 6493974569610265067656) (lf 900827137522073616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477613) (lf 1144001175226662940) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967755) (lf 9298167931624653324364) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598572) (lf 6567833605142233874452) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119307817394325) (lf 1008908582051905594) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288604825) (lf 7084306415907579953182) (lf 106115288604825) (lf 106115288604825)) (node (lf 974937) (lf 97867272970290) (lf 974937) (lf 974937)) (node (lf 17114816699) (lf 936853186835775550) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 8707664940288851722288) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 7822176171160722800656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581241) (lf 8264979109117012951084) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 747685508200841224) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 24741897609229) (lf 9371720692151699734552) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 8265096210403906191418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 8781442889593360089100) (lf 1892455) (lf 1892455))) (node (node (lf 1946361877) (lf 1134996726496591896) (lf 1946361877) (lf 1946361877)) (node (lf 97318323159184) (lf 837769590141796380) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 139653010145376) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 1144021520621748288) (lf 3959660571) (lf 3959660571)) (node (lf 16845856947) (lf 9297978755151535980574) (lf 16845856947) (lf 16845856947)) (node (lf 1728663) (lf 134155385176180) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 9002758795676143108132) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 7674611236765148987428) (lf 1106053)) (node (lf 12550627475) (lf 13423108168) (lf 12550627475) (lf 12550627475)) (node (lf 16980123835) (lf 102265185058846) (lf 16980123835) (lf 16980123835)) (node (lf 1630359) (lf 1004399484933111844) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370119) (lf 3162411) (lf 1062950678941237296) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 7379472327789397770256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953526449) (lf 7822320301741961707564) (lf 12953526449) (lf 12953526449)) (node (lf 778319) (lf 936836692550746120) (lf 778319) (lf 778319))) (node (node (lf 113810124955787) (lf 3440993) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926672416781) (lf 7084387477402337886232) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 855785093665898508) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 100066497314844) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 954863182198259740) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 122606285029384) (lf 53331750395977) (lf 53331750395977)) (node (lf 1024117) (lf 101166076919844) (lf 1024117) (lf 1024117)))) (node (node (node (lf 1409359877) (lf 17047486656) (lf 1044936279626416164) (lf 1409359877)) (node (lf 105014166282395) (lf 15033172003) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 9298086841542593069086) (lf 4362592287) (lf 4362592287)) (node (lf 15101272265) (lf 1004399485335765034) (lf 15101272265) (lf 15101272265))) (node (node (lf 2885787659) (lf 3391803) (lf 7674701316454277955634) (lf 2885787659)) (node (lf 97318121824421) (lf 8265006115321614434320) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 8264979114614571089974) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101206689) (lf 8560081958509419560968) (lf 15101206689) (lf 15101206689))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 11611185293) (lf 112160387203096) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 9371873836529263165504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542568) (lf 1071944681774759950) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3691241495) (lf 1008893184392323102) (lf 3691241495) (lf 3691241495)) (node (lf 169332575715348) (lf 927847081589604380) (lf 169332575715348) (lf 169332575715348)) (node (lf 1008921229322191048) (lf 950363984375562252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986896951) (lf 101166479573034) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 828760199111524390) (lf 11074183301)) (node (lf 123705863905425) (lf 6346364587667236257808) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691372703) (lf 9297978760649094119464) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 1062965522348212272) (lf 1810643) (lf 1810643))) (node (node (lf 24740957921293) (lf 3342661) (lf 9002947964452679057476) (lf 24740957921293)) (node (lf 101716705222793) (lf 819738698689249304) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 8265096208204882935862) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 855771899526365196) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559503) (lf 3359103) (lf 114910844559503) (lf 114910844559503)) (node (lf 2886000655) (lf 774706000279355420) (lf 2886000655) (lf 2886000655)) (node (lf 8117504253868195217548) (lf 116561655005256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 1062937482922655764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573011789929414664) (lf 900827140072210486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 14227767324) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 950367283447365652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849851) (lf 1098975076840013872) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 882806693443436586) (lf 7305658333200028598407)) (node (lf 3020234789) (lf 9663905808) (lf 3020234789) (lf 3020234789)) (node (lf 175926223028272) (lf 116559507521576) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389402717) (lf 1062965523690389572) (lf 8389402717) (lf 8389402717))) (node (node (lf 774698310208405636) (lf 3375445) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884532266470469812234) (lf 9371657641756916432920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 9371810782835944980538) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 6494019602851450667020) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638256168252833928) (lf 1135014318145765392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 918826688060915740) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717255) (lf 116562057658446) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523735119) (lf 828760197903564820) (lf 8523735119) (lf 8523735119))) (node (node (lf 119307817394313) (lf 918841539252813888) (lf 119307817394313) (lf 119307817394313)) (node (lf 105565532782744) (lf 6862963501421172195358) (lf 105565532782744) (lf 105565532782744)) (node (lf 974919) (lf 116011228725310) (lf 974919) (lf 974919)) (node (lf 1711436586065756252) (lf 1062957274937262148) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1597573) (lf 17114783935) (lf 828759099465662500) (lf 1597573)) (node (lf 10478164980977407000588) (lf 927853686511222860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551351525548) (lf 7527136360068471586846) (lf 138551351525548) (lf 138551351525548)) (node (lf 6510288981) (lf 122607895871524) (lf 6510288981) (lf 6510288981))) (node (node (lf 92919001325701) (lf 3211569) (lf 8781505959779352690736) (lf 92919001325701)) (node (lf 1384489) (lf 9371720687753653223440) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 112161729380396) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 6125057697579801018376) (lf 1827023) (lf 1827023))) (node (node (lf 927820697673220230) (lf 3539297) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 7822320312737077985344) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1062950676525318156) (lf 15638257831) (lf 15638257831))) (node (node (lf 116558434312338) (lf 107215269134364) (lf 116558434312338) (lf 116558434312338)) (node (lf 102816619585683) (lf 1144014369366392860) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396644407632502259728) (lf 1004399483054063624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566549) (lf 1062939682751217700) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 8707745998485074772004) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 1144037459110920227) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 123155906297886) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 950367284923760682) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 3350935) (lf 1098982775032021054) (lf 13624254603)) (node (lf 101716705222823) (lf 7822320286348798918672) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111747289221) (lf 7600923349557583544374) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 720654015100207116) (lf 876647) (lf 876647))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8707655931444491223180) (lf 9298086838244058185752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9371900858127027437632) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 828759097989267470) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544503578662) (lf 1144019866924613660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 950352989393338382) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 1044928582776586282) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1098979475289178150) (lf 1006706695)) (node (lf 1008894837821472912) (lf 7822104113566684741648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866551) (lf 102265856147496) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827019) (lf 122607895986226) (lf 1827019) (lf 1827019))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6789194545579406164104) (lf 954846689523630104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 123157516910646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1062937482385784844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773261) (lf 3473791) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449436175) (lf 900806791724777500) (lf 7449436175) (lf 7449436175)) (node (lf 8707854109071898083468) (lf 9298167929425630068808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845393964) (lf 828752501322055700) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 1135030259721961500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 122606553661476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8255332411) (lf 1098976176351641650) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 8707718980185845383210) (lf 40134926016521)) (node (lf 1026915284316102818) (lf 6346391609265000529936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1581247) (lf 139649252048936) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 720652915320127496) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1053936882281627786) (lf 9297915701458217795608) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 8265060181606887161914) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 878301993096364056) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132547092496) (lf 11274616860) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125297862) (lf 139651802185806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017663206) (lf 936849887495585812) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7969714099905612644488) (lf 12885426211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104751532957909018) (lf 94568603549726) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777875) (lf 127557510103144) (lf 1777875) (lf 1777875)) (node (lf 16980599029) (lf 1098992669026058320) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1597575) (lf 17114833121) (lf 8707655926492527198244) (lf 1597575)) (node (lf 1279072873654419468) (lf 1135019269370642508) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564735) (lf 9298023791147809767454) (lf 1564735) (lf 1564735)) (node (lf 794713) (lf 1098994318561935396) (lf 794713) (lf 794713))) (node (node (lf 110511187435657) (lf 3506485) (lf 9003074054247129382960) (lf 110511187435657)) (node (lf 26940786663433) (lf 100065222246416) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 9298023787849274884120) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 7822338327135587500096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 8781713105571002810380) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 123158389325852) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 927843783054671900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858316945) (lf 87970326142988) (lf 114912858316945) (lf 114912858316945)) (node (lf 138554908754148) (lf 792724804620124198) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 6494019617145101828134) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 16912449603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 139648580960286) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 1071972721200316458) (lf 680011) (lf 680011))) (node (node (lf 11476885643) (lf 3473729) (lf 1098992670636671056) (lf 11476885643)) (node (lf 128105521160359) (lf 116557896908816) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 9371810780636921724982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 7674512144379207122956) (lf 1990885) (lf 1990885))) (node (node (lf 88520417992845) (lf 3187075) (lf 88520417992845) (lf 88520417992845)) (node (lf 7449485355) (lf 9298113859841822457880) (lf 7449485355) (lf 7449485355)) (node (lf 114912724033677) (lf 139650862661696) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 1098979473678565390) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 954875276826345500) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1071979316391034894) (lf 1745107) (lf 1745107)) (node (lf 7852597337) (lf 801737501433020464) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 7010555475006696325162) (lf 10134560903)) (node (lf 303139) (lf 9371630615761105649680) (lf 303139) (lf 303139)) (node (lf 1144019871287689398) (lf 105564391079976) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056403) (lf 116011631575108) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136398098436) (lf 3490125) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8560118009301034123400) (lf 1143997876691763224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874309) (lf 139650191573046) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181))) (node (node (lf 114909770817673) (lf 107212047613968) (lf 114909770817673) (lf 114909770817673)) (node (lf 7449600015) (lf 1008893184392282140) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465358) (lf 113263388508236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 6494019607249497178132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094462601) (lf 13087719478) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719529) (lf 1144052852273938460) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002017000365523092) (lf 122606956314666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 127555698163816) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 9003074050948594499626) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 100067101294636) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 828743704423596040) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789811215) (lf 3473751) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055131685) (lf 7527046284777389129752) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 113262180548666) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 828759097855049740) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 837764092583575580) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 139652204838996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 8560226080294565445652) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161560200) (lf 1135012670153392192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325083) (lf 7084369466302363254814) (lf 12819325083) (lf 12819325083)) (node (lf 1777815) (lf 129757338665068) (lf 1777815) (lf 1777815)) (node (lf 2072813) (lf 6494001601647080685604) (lf 2072813) (lf 2072813))))) (node (node (node (node (lf 1597587) (lf 17047716064) (lf 8707664933691781955620) (lf 1597587)) (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 8265060166213724373022) (lf 69823350956091) (lf 69823350956091)) (node (lf 729113) (lf 1004399485067329574) (lf 729113) (lf 729113))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 936849889508851762) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 102264245534736) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 138550008840236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 6494019600652427411464) (lf 15101305041) (lf 15101305041))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577765) (lf 109961363914776) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 765699907113009166) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691192343) (lf 756694358199435294) (lf 3691192343) (lf 3691192343)) (node (lf 7852154917) (lf 1135009369000722460) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556937) (lf 950352989259120652) (lf 123709085556937) (lf 123709085556937)) (node (lf 138554908639444) (lf 1062940782262845478) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 7010555472807673069606) (lf 13221568645)) (node (lf 106113677910161) (lf 1144052856904466556) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 7084369471799921393704) (lf 8523341855) (lf 8523341855)) (node (lf 614427) (lf 116010826203184) (lf 614427) (lf 614427))) (node (node (lf 15944059559947) (lf 3178821) (lf 8707746012778725933118) (lf 15944059559947)) (node (lf 128104984289445) (lf 139647641436176) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302181895) (lf 9371846809433940754486) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 765699906978791436) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228259855) (lf 138548666662936) (lf 4228259855) (lf 4228259855)) (node (lf 121509793800333) (lf 112163608428616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 792721505279934484) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 954876376337989660) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1004392886789505044) (lf 1744981) (lf 1744981)) (node (lf 1693418338862825560) (lf 936845490254381104) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 9002803834970951778346) (lf 11208351879)) (node (lf 1368227) (lf 819734300642738192) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 7822338313941447966760) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056347) (lf 129757338861676) (lf 2056347) (lf 2056347))) (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020251147) (lf 7084261376612771282968) (lf 3020251147) (lf 3020251147)) (node (lf 99135754527527676485877828) (lf 7822284280641524072506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 6272640659568023879692) (lf 7315693605) (lf 7315693605))) (node (node (lf 7674566190327676371080) (lf 918841536031588368) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288702993) (lf 819747494782369820) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 9371954907919625748556) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413930401964) (lf 828759098391920660) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094446217) (lf 1008913531397734458) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495894168) (lf 8264898036627138740254) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729111) (lf 116010423418930) (lf 729111) (lf 729111)) (node (lf 16846315707) (lf 1044939577892864062) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 84122371432583) (lf 3211559) (lf 9002812845468741419056) (lf 84122371432583)) (node (lf 100616656707719) (lf 8264898028930557345808) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953460897) (lf 102266124582956) (lf 12953460897) (lf 12953460897)) (node (lf 16980353237) (lf 765699906710355976) (lf 16980353237) (lf 16980353237))) (node (node (lf 113809185431691) (lf 3490139) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926403964965) (lf 7084369463003828371480) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 116560715481146) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 9002803818478277361676) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 1135014318682636312) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995944592) (lf 864791188308672540) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523155985) (lf 9372081019704308629600) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 747687708834709540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 918844288233209928) (lf 3959676955) (lf 3959676955)) (node (lf 12550758555) (lf 7084387480700872769566) (lf 12550758555) (lf 12550758555)) (node (lf 1827015) (lf 1004393987374891044) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529118) (lf 6494019616045590200356) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p37935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49be2db85d2a4db128c2e7526b8b2e142c2a352699f8a3e8c1a48f96a4cf22e48f2821ea4cb1b9c3ae526386f63ee2930c213017a057292fc5b70b9d4976486890aa4b705bc1ca525983fa084292bc21124ab4784428525383f6066c8e7821ca4a343ec0e2524f83364812926c36508c9492e34580f5044149262ef8698a48f01b4270524582fe47ae2d891eaa4871f243f3523b8d1248ea920c949120547b634491eca47f1a4c223923d837208c291dc699120625248f6c867128e47b28f7c67523dd48e64868863042148de10180fd045d47ce30985b123e5228e45e88a2a46b4364919c4632463242c917c90d117147ee33191faa45b47d4474522b920648a64a48946a44f449c7f352258232083a911c6890f52109440051fb830247ea910c90321b1487e34487a9087a200290ec44d0372439a8f7c42b23dd486e30c8698a433200490bc947129248564588462a4271f24908c68b034e0e1c21783ef114e24fc434821ca41f1ea48fc520d8986140a905d1110fcd482649f893ca40f447c2e352058d1610740ff821ca407250447585c6a403241486c51ff91da24344a187e6a3fb444486c48eb925e23aa8fdc5b10c1e171c88f90d8a3f31a243e391d1100247de49e91f5927e252a8f9c5c7038a47c6474893f10a147be34487c723a224f449f8869129647b610e85eb100147ae2e388eb125e217c10851e98fce1a64888d1111279479e3c087e6a3cb243443751e3a22608428f0c93f10b9477e3de91dd9216243449951db884643748ecc46323af219c8eac9491161474e0d887b1079d47463e387e6a39f08448e6c8672397252442d51c9835a439a3b1c68d0ec5471e25e84e0a38b080c1184269806e09a28e1c67d094617428d2c61f03911c5e05691468e2b1c5c38a860a8783097c1f083c10c161c5c8d251c18d8a1b240b9839aa37f010407751bd926646ee4868856a3731b9c39351b78dd21c9a8c1c13901cd03c6387918281db03b400480f0a2a31c4c39e9151051946d639b82eca3671c3c1598726a353098c8d451b18dea1e5a8d7c70f056645d28d6c7f3105146ae05a85690216017430551a982de452a8d3c6770ba546960328288a34702cc17751a185920e02250c48d0a4612828cfc661015e14c4077519d910e21ca462c90111891fd63fa875ea33721f443945338a66150c330519983b60f9a8cbc16f232b01040c551938a6219828c8c72f0ea111c62388380a31f131c010518d8d7e1adc393518b891a170424f474b8e5a1d2a8c4c6230c15449e0249126a30f1cc43ae51858412081c010518380be0a328c0c949125120ae4158004905b20b4002517f8de61d72493c927123d45f624686e10b821282867c25d219d20d641a8858a2f71cb437f874b0d62247449b89108973124425c517980ca182a8bbc25d00860c9c136517580be0a22491c285050e004435e82f2906720cc491487d926e21f28b9c25d00961be413951718db61234018852309421e3c3a8516f8e121c9a8b6c49300c215b438884cea2d71ccc39a8660a2d306ec1e9516784ba09d4004800b07f20e6c36282f0a2cb097437b877904ea002c1cc51638fe61e5a8b0c70f0e4d457e18d915d84ba1bdc137515b8e6e0bba8acc47706f5451612e9144a2af124402586f9096945564088826a2a7124402586f9096d221e49b8886a2a30044177454f8bee0f4a2a4c54f0c9215228a7c921107f240441f483d907a453649388c2a2971de41cd514984ba012c37c827090ef249c43b483b907622fc06a81850941451e39e82eea28b0fcc1ca839700161adc13a47638cee1884354475f8ebe1ad43b151439292219a8a0c7090e49044e37587248223044400881129aaf45046ab8ab30af62ad28a0cab11a7e15fc6a24d578b12160c6ab513f85ae0b3c3768724a27b02e4330513b8f461f0489cc467226f24b449788b48e571cac60e5135926244ce49288cea2631a3431385a50d511cae38e8be08e531cac3598728a25f1a342db86210c153a5614c82911d2944b634685950a1615c22bac68f0ae913d680b851d2025139e27a84e70c1536a639e87709b4f369c6d4860a8e7f1cfc177512b8fc21f7c3675129a1da08dc282c203004113fe28285f309fd449e24885cd0dea12e2892c80f104d1ce639d87390cc1448e31581f2a24318ac0fa511f920a447649f88e8a23719bc2e29119841e445e475892f10bd4456334820f0d2e444e42e9111927e2412887c5090a4d44367c582bb1f79442e75d82bb1d81442612e825f05a9441e31385990986440488185030a221c243b745e58bd6179440051058d1e130c28585930ae1440e34685990aeb130c2ba5101898643fe34685990ae11dd639e82f28ee71dd435e8772a1fb072487dc8671292213a87cc68b03fe1f3410f90f7900243d6437890d12a143ce30587b30d9d43c60fe83ee83ef1d0433041ed83ee17dc0f650ef87fe02dc17848e389b212742c888c11272238a876c1b3040208da875c769021d43a637487248eaf1d543ab86cea1bb1a2c0fd90dca1cf081411850e58832438e1c383b0a1c30e1c1d350df8c3e1ef286ec42321a9436e0f781f1012a0f8286cc6850c1e198c34c50d7846208040c550d5834e0872869c6650b16149a057c0ab015e1982868c6c90d6a433e0238274a19b05bc1cc50cb84ae09a2864c04101d1) (ReplayFast.packedGroup 6 0x138445e88d090cb22f4432536f8cde05fc0e0925524b14db60d68239012e07ba96ec6890f9a4b729b5c7c11252251e4a48689128e20029b4d1dd0f814d8e42f927f038147d63e6868908621ea440048a78f524d8c97c91f5114d4d9e33487cd03fa10dc91dd23b0bbe4d962ee90f6a6c71f34218929ca6c30324765535f84021412980c6890f9a1e8c3e093011251211e0378846a6bb185c3e68437247549d634984c30b3649d29adc7a50f814d661b182791f2d4be63e6868925f14cbe0708020a63716c42e253038f461f34981485d8192084a1f2c85d07ca320c9978c3b102e4c6c650535782fa4cce9998468a6374c6c57d535582fa19bc99cc78d23e52176997881710ba328296dc68b25b5219e3458467116222d44a4892f10ce24b410e92ef8bd61f02881d1e11165217699783e5190619ec3458c3b0856217479791030bbe177497789491162119a881cc3b03f63cbc215868b0f4644ec233871d11622a34645894910ce251c10f880501e603dc3b29103192521763148c3b269e217430d8c8a90bb10ac0fd885c913f21ac497889f2631211e9948133119a24bc42348e98e3a322a42ec7a308c6486445988b50c6224fc497885d11d224b410893390f821ef40bb871d0f0249bc64344e5897a13929a9c89b10854d460648ef6a5e719cc979534f848e44c299cc66f26714d363f88548a3d706148f5534b830a08429a4c3a104214c6e21587a30d16066c30f931b25dd20be0028901105d4d1e33481fb25131a2c944514784c2451a9a2c19b0389174e2db867f0ba54c8e2139322a68701ac0e4534195060324639533f82ee084286ac68b087a435299ec1ed03de06c41f052ad8d164ab299cc5b1030a1e342e352638c56025c0b38165015203bc022804109fa456e30381ee908b478442243e5a65e0f945f748ed921a23b2425c8bd10952366030810e9137252446c43e5a2b6226c6418c3b07ca09041f3836106f2420440b842919410f9690e83e524c53cbe1b68a8c913730ec641915b0cf61f6420b8451089a0f94931824104520d841bc889b1e5d2bd6035806f15e9226e1b08e3f0d1a1a9c23390831162252444d9339023a048477b8ea5015e4cee01c80e6a673291c5418a8f0f46067c99c526398760d84931515b990630ec11e921d06f60d841f08fb8839709848ad41c18396177c0e0533988764c6299bd2cb11614cd6320863104214cce0e29331a4fe22d2997cc831876242c64d532d8b6218440c2878d0cde171a936c5b724d94cae064857f0261470e2db91c2a6531c7430d806f097a160c2725327921e4c9645d846892171a14485531d8d0a48cc952490ba54a242c48688b926394c8e1b092c0a64312942a452c18d0a4b0298fc4a90b9d4ace30992b2a63b0d84234531b929222c4494884f08ce1f0415181c8a63309e41d952c1a5824a9298bc36108cd4c560bf8210a627066c21391d98d164762988c7a30f8e10a490c493d8f7a0f361e6893ca40b10740cd846323ae4812933c68b06ca03d49338464a61f118c973920911654c3633a817d252649540e2530b886e43de34490f6a61305f43c392ed8c3e4bb2983c61f0cea16c40bf87850b8e4c1696a87bca4331a2490c53038c2e1a14334869912064c064a4894725f14bfe3e392faa5bf16c40bf92dea5fb1a4c0dc8205046d4bee3c391e8a5f310d440052f783fa4a4a97ac6070c0a0f3a979c0c9041d4bc62858660a3bf185c86c878d23bd4a8634286670f8e4a82977c867128e08743208800a5db07148de87bca5d70614337878d23d50f3649f892a87970f2c30483cca5d3218c4868942a5cf1f24972c7870fcd43de87b821ca5c706c431281f0a5c316c496fc7850b8d4876349921ca5bb1e8c20f9218a5b721bc10e523da3aa1192322c64d0c8a48f296cc42708c54b5e04b9120a5ab447449552d3811601fc01052d18f1a1ef28fcc7a323f147a634286170cce47a2967c3b107de2274966c93f114d4b2e4a4889aa59324ac3de52c7870e426a903c5b10cc643643c69206a303460444d52c5a45224a2478c94911e217b2961c7ab0f5e1b3a960d23108cd4afe320921e8ba718942e948bb917a22ea95ec94f11bf249446f52bb82fe4ae63c291f2a56f01b40e452b58842118a957c1fb0d164aba959c17f038949f6345843d24f94ac60fd868b0c2e4abe33486991206252443392ad88724352955c0c91d9d4aa63c387bca54f1e9487152a58c2e19a434c52a38d0a1e943e68431254320049158698a53f1064231529d870e43c294dc69308a2439a94cc5bb0cc14a5e0578020a52b1f1c90f529382fa08428f6c6ed04dd472e0fd87c7086e08448e591eca5171a4c94552918d26111c948805504694a463498447247e47141008020a4fb1f1c93e90d4a51f18542c68696a51b1804304928b8886439a90dc6692435492645888b912922434433890b249208728d3c5b7234d4a2690d819b121e0874438c8bd10e14a1e33c85a30d514a16497889ea50719a430c921b038a4a06483927f925e214a93ed0f5243d47668ec821ca44722c445c8949121a219c485821d0c661a6290bc425242e488a8ead1d5128d49069208866a4f715943b852798082062c00c80eea45f16ec3ed877e90df21bc9178464a4ef1a443ee8451102949d60828570a4e316dc93852738976182a938c67d0ba5)) (q (ReplayFast.packedGroup 6 0x20c62d8850309fe12ec24b8831223a170aa05c205046d502600c818aa80f02cc8a3540590d623748a851bda7f246f49d454038bd20722a00c7cd27ff1e8c40047d78f021f5a9fec7390ad6145a9fdc50f0a8d4fe60cf81c8a5431e8c95053f7897a15529fac03f09654fce377875ca7e314343305199837646629f7d1e504414d3693684a326994fb633a817f22324b7a9f5d14312061a629f4d11f0b854f9e334869903f6240c9f2d14304354f8e8e6821aa7c348ac34c53dfa23a241434c53dda5964a9a9e0c6630f1a4f029edc0f30aad4f662ac92bd10054f5e4828696a7ab190c4a853d3836600829e8c7a3279f1f1c40053cd845e081422b53cba66a1f9a9e4c06909c1134e46484d326354f1e37a84b4a78b4b542e1479f8a1615ba3ccc79f0d6e1e62964c6130f0a19b42e391f3223a17ac96453c38c7e15529e0c697223e171a47bc7390ee120be41788f6a77f1bac25a53bda4fe23e430f92ef25654eee33a9242a773187c0bf92df276f47c40e153af827a023449f516984fe45a29c4c7a30f8e4e229d1c04b0df209d29cbd15705a54d762848552a54b478449152a38e320b62948c669275d4a3e02484b4a507142c2b85253898613ea924c17724e1491601d803f0ba1488e0dd91eb80b6182a8e5c78102ee17528dac0470ba946660da80209077123441d51518d0e4e8a894c625272d238e24688e2908f160c423511b8cde47aa88ac1b9252143e633a91ca8d0b1a1494150d78d0a488a797c68b24a53a56337924492931a14924493f8d2644a249cc5b1223524de3429114925f1a4c86b492d83fe4d72492c6172545248e33a9292923710dc87c491386ce3cba488c685251d09a63728268921b19d48e849018d0a4a9247fc26112451d2e369874a91fb09848da44a18dba128223dc47b233123ee1309150917b0a5c74a421f8d16087a34ec6850d390b9e12d82e6893b123424e449f891a127a2e4c5b10b91155634385548b8f16c42e345c38b62170a34dc6850d352006344880084471a2c111421b8d16086a110c68b0441200e34488028fff1a243ff48078d12201a2adc6870ab5156634385588aa71a1c2a945578d0e155a456c8bd1159226645e88988c872434321484d921a2132431c90d10c520b649c882c918324e44604875927221d246ac92511a921264928848910b249444248c9925e232247cc92f12592256497889491e724fc47948d3927e234a449c93f112523d64a488f482d325240b448a592922292457c8af1235231e45788c68983240426048e59202239241bc901106d1ac649b86b0905724dc41546b192221ac247bc9130d61190e47f864291eb23ec32148f391fa190a2f6c8f70bd9232647a85ec909b23e42f6483191e617b2260c8c9098105a64268168800b20c400253b58f464c2e3e681ff26154ece382827d84b209f28b1c6e922c54ec60d3821d8d1608729d7c6190d2f1a1434b53ad80320e6a936c6230cfa49b29d5c1ad046120163448804a7531e9486f531f8cfe4c7a943c68d250d4db6315936ca38b1a4c8e2525b84c6496a8e4c693239145f601a917c81e3097c07851a384c2468a8bac25f22e91c5e1308716a297098c8a54da98e2636a239fc2610e7d1dd6130877484eb097413a427384ba09ca258c491096112de24884b68eff16ec3bf50ef84c243ba0bac5bd02e909be12e826e84e30974138426d84ba09b2145c25f05150a3612f828c85d7098417546a98d1a1aa2144c25f05110a1e12f8286850b097c14245d78b6e175a2e8c5b70ba117562db85d48a2f125428b44b3892212ca25ac491096915c63478570899f124c26742f384c20bca176c26105d90bc613082f085df098417745738d1e15ca2b7c68f0add15de3478576902b1a4440a439b84c60e6a1ccc26307310e561318394872f098c1cb50cd84c6433211ac693046908be349822ea1cf1a4c87342318d2608c2119c6930465249e3138926a5fb113497e522f8f5648ba8d7c25f235d43b634990eca74f06ac0f742378d2608da9d2c4c50c154e8e10d863f0aa94e86261859b0a054e7e285854aa73b4b143de539b88a6191298fc5b70f264c7a99cc1812671173e38e85cea7331a3c261860aa72f07c40fa818725a548de3499236a723170472548578f1e215a493c68d0cf2167c35448c3924e230a9c3c67524b1486e3c79390a40707ec93e48d7921a235a42bc5b10cea215a467c8ed1285215e3f3818524052156342921a8b9f16dc038861f270e17ac2f381c910aa215c492890d119e24cc27187c3092e1e042e7539581fa040401052df8c3e19d496f539389fe13f4374870d0e4d4e4633a91eaa71f06b494d46998d0a1a629c6c1fb255947a63e491e8a717495c0e053878b6e187c38e93870f8217a44988933124a2434467885709c6070424b81770ba14e2621f90f6a70f187c038871d039246f43e053858cf216542a25383847a48729c0c68d047a47229bfc7a30f8e19d43c3893d0fcd4df634a8822a6f71a2c0cd821ca6f319bc0bf9258a6ef2bec0bf8c96a3db09748f643e599060f949bb881719354dde4858c3aa6eb106c23247d782ee49ba1f2cc830fae0f929b9c5df10cd1f5e96e8ca087cb0f9463f47d58fae1f5436753718b2e1512466c92f119917162d8817f24b2445c2e248d1a5020702429c853125e22d4231485990b2) (q (ReplayFast.packedGroup 6 0x69c3d28617087a54a4a76d4ed0d31549647c927f2b61470e311926d23861e040bb9524ab6f21b446f886b0d1603dc25e88c92b6b18dc2aa545fa8be21a2ad9c61f038956c630f93a90fae0712ad7c6210cee569c3bc90cd2b5154963d29524ab5b1bbc3cb55a5a4be569493755ab8cfa175aad4c7970dea1742ad3d26f24be05bcad2c04903154b163de92c50ffd568e2d5959f0b51568687695a1046e24fc32e84cb0ae1568630381b70ae2144c010559f8c46470aacec33b1f41566e35e8724ab33010402285d0a72b56049ca8505ab0208d411981b70a09565e0468081004155060219540ab2b02a408755938c321a62ac8c71f115e21eaac7c205046556362fb86070a01562e2d084feab13241c94851dda752477442a55878996040c2b855858d8a1e6aac1c7a32a7954868fa88a32a41560610081b304614f7e33193deaaff241c34c54c7a98e1272909c1ff242555f621781a72aae07fcabdc8a123ca088aabcc443046555de0d9928a818b066ca7e4005818a0012476d32d030a0e1c47655758e3e01dc41b8918aae7241442a557184021982ab7c5650b5155b60cf8684aad715f4ab4c5090aad559e3c092eca83f1844a0f555baaae556ca3453b183024ec29e9c1b727a555960bf861303f64942ab1c6110c362c725c7c7a50f462e3aab0d523074d557e47c87c0a7f3187c03693f8a60b4c142e15557834e555a95cc1812571557628b8660aab7479445055598f0e47a2aabc42f254d5556333951ea76319b48f95251834e49449d851ffa3fe171aaa9c5c711db23b41d355518e8e1fa2aa7c7a50f463362a8fc7872a3d5536023954b8dee09d2aa4c439085a10ec60544f98c2e13e2aa3c19b24a24deaaa2c6310d3113e6308861f166513ae27c84eb0c15550e386870b0c155506379832b04e954fe349869108b554f63319454aa77067c0e255398f1a19aca2a5537919e474285fc747093242faa9ac787273b1f1c9ce8800aa671e8c3d28cccaa631ef48ee8696aa5f1e8c3d28b04aa5b187c47c927f0f8217ac0e2552b80120bba95cc66d25710c6618c81caaa5318cc31890f69147228c4a955278c221e143369454aa4b067c9765523913224d2476c8ed112d548621892a6966f1e343c38b36aa3f24f4973551d83fa19d4109551b9d5e39d40928f20aa3319a4a8bc6172955545621181a72a27435c23155118cd224048899492aa1f026c1ed81b1224154360be81c4a3ef1f1c21b93bb23ee2002925c1a72495542e88f932ca40301ac0e04195a3c248020c7c1950016063aa84c7850f794ae60cf92b8aa0f1c3c1465389833607ec9c45505a1f651a29dbc0f5123548960cd81fb0c2605fc33793b70b8e239c477914310ca489410d550390362fcaa80c8f510b553fe90487e6a9fb05f43424005819202fc24e88c7000953ee02180e6a9f302cc01054f7a23a4b7aa7ac5650b5545fe39b917ea9e74e1ca78d11310a953be05682eea9db505c48154eb8b16163464254e9892a1982a73c0fb043553963318696a9c7066c3e387a3281953868a19468a9bf182411b524b8872492aa6ec74101720bbaa6dc1ff29b310cc10f52bf929a4afaa6bc04304e953563d187bca9a71e8c97c40938112024c01054d18e421c8c36754cf8e621b3aa33c0f728ce155aa66c0f7025d532e07b821aa99307fc219937aa98f231c43d47698ed61da436754c58042530e1018107045d43560fd90d4a983226c2aa54bf83f60872a5ec4cf0c151ee62e192d50f7152ee464894ca973216c8a1889b28db51b410d54b781ea087aa5ad143043d52ce37490e929631afc3cb48ad87de22b44a254af882e439aa56d4932957444c34c54a9a4ba1a62a53c1af0141529605480e6a94723e43de54a1a66a4beaa4fc7dd102952760d881f4a937130c2b75499a46e44a2a4bc085035e07baa4ac9052797478490493caa92707ec10854918a1223d2a47c5f50c1207baa46c0450965522e30481f0a9131bd425b5487897a4d729efd3df0b8d521625b86f10a95520e02f828ca9031c749ad547f812a07b2a3ec09503e951ee1c8877ea8f317cc30381f2a8ef065c10d54758df212e2a39c7a523bd51c630481f49213237c484546f835a07d2a36c5e90aa951ae24b8500a8d310bc0ff93b0a8cf18fc10d546580b20b42a31c4970f02497aa30d42710a1517e8f0820ea84f0324a13545d833607eca1f545b833e4acaa2cc4530461515e07b891aa8ab4c142e35453808a12d2a08d411129d51462a992bd0ffd513e92282d8a80b49fca0240eb815203aa9dbd3b70b8d138646684e0a89b19b40c092e0a89706e43d88453079d512624b81770ba1511e30e87810bae125ca01d40309c1196e32d854ca88b00fc04f5443817a1532a20c7b108a62052a1fc0f5043550f646a8860a877239c477922910ca1ffc320820ea873015404f515181ee4542a1bc09f286b004c0c5543391be21b23eac7d50cc150c62b28814a85f0714a16c5eb0f7950ae38c8500a85300fc01c8548a84f19cc8f088d3041e509631f8526a847010407351f1a3e20702a10c50d0d9d507644d92292839507e996878d26091d5e3ab850d0a8950762a9863d0ffd506e3208800a833024c25584fca82f450c91492bfa57e4352a0ac78124dd504e30f937ea823237c2ab540f8f8e1e8c3ff540d81ea10fc11090f51001) (ReplayFast.packedGroup 6 0x21c0f753058c3619ac24c878d26095a5e3d887ab07315a5631385990d515a4e3a38beeaa73187c0c09538ad2317cc354568f8d1248a4478968d8c724ffab45c59d0d5217cc2fb85710cba08bab44c1b702d60082b43c66929d9560e30b9582a7631e3c9d8489d870e2272908c1ff24212176339885caa1b067ca8654938c3e4d0a8dec61f23794f0630b93c0a4cf109c93354198dd245ba9adc623283116d630f935a898319a4a4941698b6a05a2247c48f098147be0fd91ee87db1bd41f655fb835a57ea7fbc0ad1fed555e01e9556aac7187cab1545981660baaa26c1b928b109a6309944c84af095c13444a1806212823bec77b0d8a1afc3b8877d10295a0e0d69682ac931884b24531f8c464c7ab42c7cd083e4ffa95dc675257558461ec81b12c2159de3088856acc70614b3b48ab87de22ac96691e51296598ab41c23b251546262db9188ad03159c3b853fd8cc202d49fe567f8f4624f48e8521b80b613a42674857a436190442b567d840a1a4c3ec86810cc159ee102822eacf308e40d681f5246e4b4ab3bc6630c1e52b2b3ac5092c2559ce36086b90e4d59c63c68787144547fe3c791fea70b124424a9384acdf188433b925e8edf125436384930d8216743b7566d8922125433c85a30a8959ae24884930d821ae431385a509f613f404c8726acd316848204ffb89221b2c35c86250f2e497a0e7c1cf0c153a9e8208a088edf1dbc2b74e9b8ede15da138c2bd04e13a3e3b38a3c917b3a3c75388bd1ff60a7474d56678922124c3158500accb5634890566383fe598621b965f900259762f5821cacb75964835830520a9596617b82ff210d595e34885b90926594e3d89652941f1f643304a01941e15f42c38a00941f283c2c089fea083124424980970c5613f280acef71e1e0bec7754ea79d1e3a9c80a82932081595633195ef2121594e0d8860aaca3478442e564fa522444c97b564d83720f4a7a0cf41073e3ceab25c0ff0a2615c2b24c6770ba158ae06380c917d10fb62e684b687d70fb432083ea9d2b001c0c547eb8c263a523f2c7e50c621faa944c1a7043548ee0fd923a9c9307ecb154e278d36490410f4db38c621904944435786ae389c724834f1b65591e2198bf2863302b418c564580b202728eac46723aa2012b21c35d1875376e6ed8dceac8302b41754ddb9bb60bdc6eb563fa64e4362b1ecdcf1bee0c146ed563b82860442b1cc70f050d58de14f8303187558d638783bb050d58ce37682c5007a09c26ffc2b91bfd58c604a8250ac5f01dc41b8878990b148c6424e1f8e1e0a2a6ffc70f00b20a2a6c7c713050d362e02f82849b13362470f8d8f0526381a6c4cd8b05220a5c6c44d8b9b160a746ff4e6580760282721c0590511387602c828486af0d5c70e4db78e1e0a22631c0fb18c536d6027807680e70464027807286a736dc6da834106a536d66da8e429b6f36dc732833f1c9158b6346869304a558ae3e3923a9c4311641e74db586860cf46da8e5b1c4158a615880592c4f1c4c14456258d221a4c22c562380a209f2b10c7a3283938e6348868d104d387671c83351b6d36c637f871e86af1a3c3498337067a0d0c70e8db100be02a408a435386a6387c72d83571b65587e3f1881eac3b02cc3ba54e583f619a410750c58d361a7431785db0aa9426630b869ca123183ca7250798e2645d272dc68f0d2602cc02f81149c83396c720829f1c1d0ebe1d7909120be0d3484c5071886a10fc5f343af875e431419b9070875f0ccc1a09078875b0ebc2f583ac907b0a7c1508ea4819f00c424e883d019d564637f86d92b221d3293dc7310e2649ea3a6c02f21951aae35586af0e99586e03b9619918e20e2b0bc629048e4a1ab0ac7671005584e25e85810aa95846314824903e1583e814839d214158360b883c507311f5634087d4a99b15fca66560b8c2a160434b560982da02c401056078c2a1a728bdc6d322f5507630a84bd0b021d9c34e941d1205581602f95b0ac0706e4223823f0469154e4a7895111be49742a985db0d2d5806312808b031207ba962c66924661a627fbc311008603ba74bc7a325893a4633f868109713a3e748829f05320a8c7474e919d220a8414a8e969d233fdc748479b8dee1e6a7cece891f3a0a4c7c648e991d230eaaffc03b01454d0600d800f01dd2dd69a08b74abfb212c48755fb847608c244cc78d113157e6021826c9eab0e847aa55f785ee0bec17c901b2142550478055f5815e508aaf9c8512be3478410655efa226084a9ebd1e127ad57b68f1869891334cb40c288ef11320ea2805d00b206a0bec80c55eb811e02140104ff785363fdaaf4d4f125ed579e13c8f98aaaf0af4136489d83fe555c217889ca0034004af3907d05ee407aaf3c2fb05fe4032af2c019032540068319053060a4002af1c0af2b32039a7b3d0a51ece0e8c80d55e18c224baaaefc1050ee15776379826eabb701040c9489d913a4b341f554838ce6033410a42178e26520a106c20d0c66085aaecc70b0f69575e529858b164d575627d82cd09f9574e30b8698aba3155c3178696ab9f05dcacf55cd8cca1a5aae5c109020e0082ae4c9190e3d571e02385d6ab8b1c64ac655c3808e012c2e855c18d821b1c3b855bfa6d21a5aadec6bf0e4956ee35d800d0d9a062c3cb926eab731ad43b855b1851a1ebc3898814aa53)))) (q (q (ReplayFast.packedGroup 6 0x109c3b281fb0af2118c8ec88b1032e17a444d912f26ba15846b657d783f6499abeac4271fbd5e4e2ef9792afa70cd41f857d182ee07bab64d6c92947117420847cb83f60696213821c8343117441440c38ce607ec3d1842b29465e4c23192190f061e2c0d081a5116222cc45a87cb2452478447c88050422084c3e086ff0306030c41757cd8c221e34be657cf83f64c4abe4d2572b655b26be897cf2d92332422e87990f0e5f22be8cd752f9f5f3c3cc861110ae5f44b648b8aafa31e1422e97c9af922082be7c78d0c222f4cbe6c1fb22355f2e34a8828af93113c2138fe4af8f107423157c586da119aa8ac6172a295b0621596c0af87212409857c1996a344c3d29304af47344cae48c568cd71424bd145c38c2219ac2e157bf835e131ab60c7a32d82177cbd553a58f664e92bdec0f5087e5ae2bddc7b1089e527abdcc6f109615ede0d883db03e55e8607997a0af6b03ec2aa56c98846069cbb654a388561e8cb6484630bbe528c45a57b38362026c1ed9122af630f6ca3f57af8f0e1e346b957ad83fe1074bd685df23b15eb620e81ff08c64764bd288b48f7318443dc57aba2721ef2bd4c7410a2d5e9e2bf910e90df0d940d3886eaf4b23e4a1657a38afe1552294d7870a515e861ac815ca34f18848d3579f8c4e130c2cc84fca31f124c8c7579da4121f92bcdc4d51191491e2c49246af3305dcb2457978c425664b9d5795887e5af2bc9c7a32d914f5628493d4a8c70b241f347c391f223343e1946309bd5e4645a8466a80b01b407b84bd280a4692bc7c71924195e36135832eaf171674ac3578982ee1e048d35787892e5e163c0966eaf0716743b157818dce1c92bbfc1a723b15df6215842319a55dee1ae8c9aaef30d846345769aed20082bbbc7af10295dd621f93d0aee7108c0cd9771aed6118abb7c79324dd5db633896d4ad7b450c91496bcaed71e9430f88b1116a4b2c47c927f07624ea41d081c4aed3466413f80810206132c0335767aece33842158d06aecf107421b8d32aecb1aec3668796aec7059c2b2815caec3109c2198ce0a9631acca58575f9db20e7478048ad915a490abaec6b90d961e5abadc7870f1a35d2bacc6c10d961ed4b5857578d761b0c39257558d721b043925753aa861c92078c2cf01e20b6274dc6c109261b1c24a8e9aaea31aec361825f04ba1c94168574f8c225152ba6c05502152ba61e983cb0f5a0e6a527cae900de293aa3ac04b28e923ce28488f312955d2e3d187cd086e4daaba4c6b50d7a1c9aba3c04704e55d160239704ae8705bc1cd57418e523f5ab9fd1572cdd50360cd940cae7b0a1414380630e295cee31091a7278e5922b9cc0b905e5131e2639188ae6f1cdc1785735810209fc1675733aab6334ab98d22927fd5cbeb978437085e334ab97cd07087a329a9dbc7a3276d5cb62fa85f707a143a616c82cf0e1e43a29dfc4f1277d5cae30892e0ae53157c33057278de609cab92c74719415c8e2fa85f7079d022626380890a015c860cd92ecae3f167428b571d8d6a1b143cb571b81ee1552b8cc6c505e55c5e3ad95acae2b015404e56f38f4a5bcab89c7c90f8e314ab88c3cb07a606d41cd570f8be21982b86c7792dd51d6e35b86c50eb531369098c4c8aa714242be87670aa62012b85c76701f255a2b84c7872de15c1e2be95ccae0b1bcc13a5251887a4942b81c7a5034e4bb2b80c10302c95bfe2f4855aadfb1bdc13955358f4654d295fc86b257d5416a829492a6171e8c98556fb8d1e130c8c445e19286178432155c98e3a19ac24c93c4891f123cae45465a8ca0b629f4c6170cca1e349f45111a222490a2a7c5f50a9d5196a32809eadf310dca0056f78d660a32b7ac57d1a455bce3d18cd6ade3185c34c890711f249fca1756ef8986592ab76c7a50f794fa62c3849927d21a5ab75c6f70f2d5ba60369446adcf1d1c3f255858d6a5612b72c58715615b8e3c685c6adc30b741f856df8cca564ab6ec06d15715b6e9a292812b255b6692281eeadaf0f343dd530b83364c2ab6ac46323b222cc320920925c94ce6a9c85eb26715b4e0038009021548363138599241921be07a842710de0882b62c42b2d82177c89d537383fe10749b996c4ada3244c1b58c3aad775aec7dc56cf88ce4cdc1d856cd88564854b5fd14324525afab65c36b08d15b2621591d92d8f190490c5251833e0714928884f0c8248a490f56c583fe107496d50b5a16a3f62b61c39b07a94ce63359338ad831e8c215846725b622c43208946ad7f10acb5ed3ff0c824deab5dc6a7210542d635390b4ad73450c914821f0c824ffab5bc7a50f4632dab5ac7870f1a34b2b59c2f10d6a09d2b58c4930b72182ab57cbb30e3a2dbab56c6910b6e19fc3e980aead57036406f8020a74f18940c393a6a78b18449e256a9858613c402650938bde17f40f7500ba016424c18282f720ed424e84b82ff20bd416682c830705f241ca82cd093060241620bac1ab02e95a9e2f785fd03e1522e2fa948aad4b06bc03356a384c6097c1e8515b8be6456ab50c0972ce6599ab4fc50309fa1bac25c569d8c5607bc0f8809b07c14b4630892d093275a143e68387130f252c96683ee91e716c433588f280fb264c4ca802080f726244c38020800301ec000807c8f771eec2ee87c2a78b4f143e1569b836202541ed81f4ab8b125cae25699835e) (q (ReplayFast.packedGroup 6 0x4e6425d80212d5a2e5c8998b94972f2e5c28c86650d32240c44d98610a125ed26a0cbc11a82353420e81ff0c2e608ca8a97ad2f8e2e048ec878d116a17ac5d888f90c4a1f04b4d96ae9a8333a4213931d17252f065e084df0cf644c458f8bc109be19ec89888172d9a3502b6fc6312f11350630f8bb502fa5f340fd93451a9621443b191e10b4608443398d40a7431e048d34bc1a7422ce4b6f93a130be187c5e096cd30c52f0630f8427033661ac96d846703f622c445a914324fe5dcc110934503922e2407d818100d2113c5e08bc51fa23eec2cd84c30c460f9c1648502b0d70d64bbc977b01325ff45e68d5b02fa19cc797586983f6619e0be9546adbf4e8459c93a12dbd61963c8947ab0c7066c5e8817d03f64d5c9a28359109e21448a191e10436084410680f30ce602f46af85a102c55b7e9028d02a7434e842138463117249744808ad2a7434e84c2f559383022f2a9d0c4df2742564cb6f890121b218cc5e38617084e551cae78bb8b01f1da440a53a18c2e241c93f9345274260740c08bc6a743185c0cd890724fe0724034934502ee23e433f862324de1e043dd8719274260744819143084e603c11057fd8b425ff2930c35924c161865cb857d1729617e6a68b1f303a2eca3e5c0f302c914960cd87ca89bf3c8c69a84df0a4a585c414585d8f0e616e47c96ecaf8323e43dd57a3ac020082a7fd587230944ce28794fe8f7310fc10f44df9e4634644148f230a4a137c89997c10f0a19c43dc8cb4a78b456c9e284fc8f73025c2d286110b6218a434581a70f4a20c43de87190f714b86375872689bf20a429286291e465a6c26f84d122661e14bd144df9052149426f8f232266208430887850c5206c433887b11a2644c42d280970c8e192c32681ef273205dc970911d11d624ac4a087bb0e3213fc024819302de2eb49dd8ce3309b1ec4227949f07aa36a4201513389be3c8c69544e5a2661392292d84d1e462c5226fcf231a3220a43b185a51e46137c30d8d1289bf3c8cc26882910422c543b185a50b3a1e1c3388bad09be344c3458d23196a12f4b7681a70f4a24a449588f1241218e43f344df83f61d8c2d285790c4206c4b4d87b1225e580425d973b02ee344c33886770c42315c38e98070f8624ac498885f0a4a44cc26f82148f731ee4494849711e212ec27e585980be0a2ac2bd3a700414c660d384392631615637886ef24bd614e9568cb4b0a31e1cb76489f834e10e444f92aca8ef03cca3b44d3ad7a4dec42788e710d6134c0e1584d9e46613469a48e191c221c410d584da61a6132c27d255268961367918baca507165c941584b84ce3e1ac24c7810ba9611e38e8c56b08b1af43ae584399d6160467b58419a8e16046b3583bb07624cac1fc4a52586182a877c73721dd60f64a1983ba4ba60228ffc66d23fd60e63a2901506020c1c82a5837895e151a87ec19b21fa086aa7fc5a10946151a94ad29529fe252ab6dc6672db560d602a8020aa131844a8458338c220f3633687852dda0f3492154818c365202881c4652206084ac18d54527fd60be22e8822a90b52142a3582da206118ac15c09506e607d416c82cf035e541aa46c537291960a621181a725b5609e2d18762b04b19cc0668212834b065c0d25823883a4b12455c1ff11555f76bee8462b0431e04a16581f8d720082c0ec427268d606e25685d6b033142c2cb854aaf3b5e7448256d18b323312489c9132da22a029e2c4972789605e3a38c76b02b031c1095813ad5e3f5ac08d59901d1603e07d8bc2809b12ac92295992b860132c06c36116dd521e2bd9486b0170d94529543d8a1250f429357f192065fc487b58098c2e5b22b95c66d2e55601e38e87baab17128c04b958ab00b0db42344f2388ba3c8c41058038a561982c00c66d24855ffe69f871d18c15ff60718166aff705dca8856918cf21654b48879eaff348c4b6457f78b2a1aa2bfac5a50ec55fce256966e89c3138448357f18c661a62791cf2303415fbe31e862f25c95b263338698aa63199c7f7c6172a613c8e79197ed2d923fbc3148d612c2e19e435485951a122af46b681ff083a5f1c07b94b5a96a22c2a02c78d0f75488e16487289e475fb4b648fef0c52358449396170cf21aa42bc85951aa62af46b680f72446335479185b70f325d6c6fd522381ee186c3d28423034e56dc1104f239aa61a4422787b10362527c305916d0e22133c791922307b639d40378c6c9fdf5fb4b648d61124e50143b187992ac635d459f8d5303024d144288835223a24d4bad8fef0b92135c3dd54058af2168c2ca8abd167e354c6b6819b28095fb621396d4a64b4c9449a57eb963e2cb42c18a52ae3f168cb8f57e981ee0db442357e78ee2527ab6ac78708c622d447c942d2daa18cc8ec542d8bbe50b2beed7dd23b15f9634887b10362527cbc3c5610c15557e2f5955ea36317448d8926ead935b24a51452591a6482429297870fc95f8e213821e8a4b19c43f4863d0a495db69748212a97303dc28494b9042551ae25d946aad935b24213976cafc35c743b857df965a521c58f576d8f0e5db4bee8462a61b07ec0cd861f26195f7645a97a58bbe5e92bedc4272639137e29184dead9306845e991db2fb25b2466a57d988ba2082bc4c1fb0c42118c8ec88b3116a17ac8f088f90f7a5e2410856c9ad921d8c22787b1293e) (ReplayFast.packedGroup 6 0x7ec93091d908c6065c2f588b924ba24046638b6b0c4a5f449775261a3b607ec215977d0cd22404a8897cd120624144878177199a450c8f088bb0c4a11a40f7947724c126f63db884d09aa5a6cbd8862913794bbe90c9285aec2118a8d2c16f2267011c0c94de989aa476c26f88171bd25f6c6674de9909a137c40b84d50f6e5a6cbd889bd8c4a05dca888e84909b21344de84d5034a109c30d8de916825f343d192192dbe2cd26f4c1fb0c36619a4dec4df102e213642684d503f64c4c59c484dafb613563db81a509be13546f489bd012a186c268868b179a2f5433d96170c521e8c215969b0d522e2c2ce81a7178612f4b47884d116224a41d996ed0f8209dc3c0871925a22f1c230966f06b24e5a7cdd6ab02b937a626a87b7034a186ca8a8b8b2d365ec43128177240e2f1a1f6c04907d932e613f80668c77310423144d595a632e40d28bd50336186c34587a308565afc4e28929109e18ec32084d50f8132e60d284df102e2b4c5e6819b0c36109ca894c6186123f0a62cc35d15f526f640b8bcc909b1e8c4509285109a2534b4649b98df212da4d8d7331a0d13568d293ff09aa52ea3dbcde9197231643db89b1034a186c6349617137a26e463780c318c137a665c87b71f36137a65cccb9034a31643db89b109be1a548998de9104d44ce62c89011206450c86e87b7188937a63488901121e22ec48291e10cd207ec26881b10f6237a42db86252c025d9c234860b00fe01849304de9af9a319a65cc7b709be32e46f44f9b902e31a26f4cc69102e313c96e8c6e9bcf1a544134cbf82ee496265ccc59034a1edc30d9823189d31962e893c724dd31663db8b6e90cf240c483914311f24bbc10e47b78f6e07ec0d2871d0c36219a5cbcb9708c51ede0d287b70e3a2f54c0696c4978352a445c4b97a3b2557c45a49c38f464daa3dbc1a50e3a186c4e187b697031a04071875930312bb6023826c93671e34ae447b7834a1c7426887b70e523f5c4d983e08f6f069438e87b6936326c45c08aec938707ec433c42706c2219a4d8c1a513862e044d881fb138a31ba5c0c1a509a21ca438e83e71fad27160cd861b0d161e8cb5f842b21ee24a4427937b0c721f048d2979b10d5270e26f8817034a13444d883e70e523f5c38e8aed018a31a24d9c44f2fa926c60d283e709a21ca4c0947b7b01a4dcc5ce41a589be2f040d2867b2c2e18a440b91310f6e5a6c4d889b323b632e44e289c3170126ce8ed8cbe9363069426f867b22622eca3dbc1a509be1edc33d913122651ede5e084df034a585c40b867b22622ecc6aa89b106c21eda4d8c9b1136631645c0d79301851ede21596c12d8a1edcbff86732f112dae8ed8cd2834b209c0d28bc1170237a45b5950f23b6333a5b5cde903f606945e08b810c56025c26f8b970fb23e6c63297793052331c0d8844f25ae07bcbbf8193008e109c6f38b6aa64705740b3859b02293e6e26f931f264660c48ed8c42998f5f346634c65af9a3192742d7cd1ae137a65e681a5834a209a620c61718812dae6f48f9b1d0906965e08b8116d624044819143120a47840fd8097034a05dca7280bd084e4b04bd0821e834b07ec31581a503dd2dae5e08b9717022dacc2f404d8c560624026585faa2a2e2ac18c5b70d2218ac04b828f07c23a0c0f6818904e63e1c149973d1f312dae315809709be1f640d8950f089e4b5c0f7817726465dfc0c980472a22185cc18920716d560c634884271d0a379c7cdcf8907820a4c7cd577f8f6216f40b6816f27326132991c1b1089e1ec48c9949f0c56595c34887d90b6e4c7c33f9189098e58049cc84c5230a1ce4c2683910d9d2e065c08d4c99fb4cfc9374b819702209a620c8b1117248a492e983097032f0467e809500fe022c5cb84df2efe2e044808903228643749918c409703185c5c08b65034e108c86b9316aeff44ccbb3c1b10f62113c8c9949f0d221f642db867f0c4a595c30591850e22133c2b38660ad5b1e8c8ef4cfd904e33f45d989011206450c86e8cbc99fb2e5c5e084df19fa44ce5d997cd1a8d33f60d8844f0f62464c30b8625274e580467e96572265464e131825f07a944ce22787b1293e16dc348860b22da44cc0af815d0af20d64993869ca267113c3d885b70d22182cb56802100ca0f546a0c67f0b6e1f643f983fb2326497a67ec44f0f62527c2db81b10d221894305916d2c0233f40af96ad081203ba67ec6250b6e113cbf285a6998305740b380f30af215525cbcbc11a822e5c67e809722665d9c8ed841d03fe18ac8ec8463032e22cc45a81ef23c223e40bb9259285a19bc3398781198e49b46605767883a07fcbbf8b88a26733f420e81ff0c56025c0d881ef02ee2f3423188b11166450c8f0821f24b208340798673017a057c2d08d5a99fb18ac04b8b9b226606c467e81ef2ece341c0bb97b588c61e8c90c97619166478499a51339736476c6534cfd8d2207ec4ee862b012e137c0d887b103de05dcbe68cfd0cfe4e9cb009189231e5ab4bb088b323c20844339913319dd5d86bb08462972f35044138b97083a07fc30b8bc1012e5f1c45888b92286497410f869d01e615e40b2815f064210325cbc4df17822e5ca8a97db16f95dce4a48462972f185c3158097036207bc0bb9511172e481c5cc4b97931618acb2b87b103621a4404b85b70cfe4e9cb009189098e))) (q (ReplayFast.packedGroup 6 0x4bc61b58c76a57f1614662436d86d60db461d52af8d1e4bc294cc89b2286190431e946ca4e712bc2e84df182ee559a68bcd171be13fa646089169be31614a334d2181ee519c68bc5e90ab1138e0ff84e2995f142c2c9949a974b01a4bdb4b6b8d9e44ac94c47b78a121a2e07b946c8b8721b48a188df12065742271c0f529b1137e256854881ff137c0d284d30b86585c34584d101fe01a404a87b718aa1c7427181df012a5d02271d61718aa1c745d584e31a52219e3c6932d25aa1eea271d61718aa1c744f589ed0d02189493885d10f021e443c9849709c612ec25e8d210b2e1e7c3b488268f6f51dc26980ff012a1a2c26881a50f6e077c39498471fad1ede26985c30c4a49c43c084d301fe0254345861b034a611c5d697c10cd255fa270c58109c2582a271c61b0f7644d427140ff89a6170cb0b81a51a6251dc0d28bad034a170c345861b09a64e9c26f88670f6e2dac0bb818901fe07ec33494a90d2d03fe2bc89bd175a27d44f8850b0f96561c05e802101fe057a5b5d3a70c4a1a048ad92710f022dac5d2866917592e965d28fee96d718942e884910af226f44f8964b09a9219e3db84d3034a5a6c3128d1117591ede34584d3034a1edc1f081ed02ee2dac5d647b7834a1a2cc2384d10e52186c26f85c30d02134cb0b81b110ce15e43db86690d2e209c6f88def120e1ec46578d11ad8a34aa657c61b0c4a49cca5d486789a606c40d2868b308e1344394861b0b86585c26f8bad03f619a434c88271fd224142c0911d1a464cb4433850b1a5610ccac396012ece338a5d2c7a519692dae30d89b38cd252b2418cb6b12951f2e33494ab29c91a2e26985c32c2e06944d9937b012e16845d287cb196634a43c686112dda24ac88e932d0d151f2e5d285c326f6168426980971366585c0d286170d1620c40fd86690d32240c482914323c21f2c656c17709811f2e31580972d3a51fc8ad81970a061f2c10d4ba589a6170cb0b81a51a62134c9bd80970c5606c40f781770b8616844d981a50c2e2eb40fd86690d32240c48289072286478447c94e5017a057c079821b0bd65712418c62b012e0f8499e92d70c0e06ac27e84a703251a2e315868b16fe2ea45d5878d034e1e94308866328aa20c40bb8719278926ce26985c3034a137c31289b3012e59a42d0926d09464e4c4f88720936726cc26985c32c2e06946888cad0c2e4abc5d149b38b8606944d985a11a2526ce26986252d36170c9bd809724da128c9c945c3834a34642e18caf034a137c4d98ba5102e5adc9828d2a9367170c65784d3034a2e94314969b1a5626cc62b45c3834a137c2e1867b1a2d4a5e2fe81af252d32be0d28d192d1a5b0426f81a5174a205c3b1859d0f6e32bc47c8d37257e32d2657c8172d6e34dc0fd861b196a348c0d396ed087a12f4a9087812d1e338c8d3885b02ee5b7a5d2cba5195d5b060d28d192d1a0694b6088270ec61674b998929113634dc6918767290d5cce0d284d30c4a5a6cb46861b2e661e8cb5f8c56ae675b040d28d368993132430556df8812520c64156c189be06945d288171a615a3626f81a50cfe170c68bd1311a252e96b4681a52d82345c5d296c5aa164362b60c1a50d2a170cb4693e91a555afe38e87c0ad1b069468c86170cca1a542e185870d2e0694b46890322862eb40fd9852ad1b137c0d284d30d2a170c312969b104e19fc31281b10b6e1a443d8860b0976611c68c86170b0e199434b8907297718943e15471aa861c9a944c6072d3e32c602484fc8aa719942a945c38b8632be0d28d308b87069426985c3012e344a2e1c5c3034a34622e1c61709a606943329471297632bc68987b703f61a644818905228647842e1817729ca02f40668c8306e6059c0ae857901e64a2465845c38cca185c34c89032286134c0d2969d255a170aae2d2d11a5532c69e08cb08b87241c47c8905223a32c43c685c32b8a1eea657c1a509a651c4a5d86650c2e344cb4681770f6e07ec34c8903120a450c44d91e129ca02f40668c8306e6059c0ae859b01e6086c2f481a7195e1424660568d89a6137caafc67f0c4a1fcc93754bbaa1e344aa54c9032286614aa38d47128ef06945d696631a5551c62698625267a05dc3328617034a52b45d653c7920a4dae8f084c0a633242434b51098bea51c26eec7a52631134e9b587b7034a07ec26f91091bba205c2d187630d0244c46898d2b02fe19bc69b843f0f4616c430f819b0d16134a9cbc0bd04194d560cd9354a6e710cc6525313817a3302976c7f324d94986006801d031537760d28b15034a34640d287b709be4c4c33d913126e63774689861f1a56498469b4ddd834a34649cb931326e606943b1859d1a46069426f86210f6e19ec33984bd0c3e066c0fd868b1a6e1e8c0be934525da213c428878111e24784ad393491bb94e5e98984df0cf644c49bdc1a51a254dce40b84dea6d7069458a5313834a442458a52618ce612640bf931b2f2a239a8c0c0af01dd44263db81a5018a34c23abc78129a91c8634085a1013249b4251879109fe1c843ab94d09bd349bc2eb862322ad16d68c085b4998f198c0c0878d2de11f2e16487ca96d74b341f849bd8b02348a426d75722111ede0d28bac89ab1894a4b85d1095e00820d2c84d09aa1edc0d2861b23b637a44de8b6b2c2e330c66b89d113aa030a5b5d1db012a) (q (ReplayFast.packedGroup 6 0xb3c30381770e4e140c45e8579133e4f5c4c24937848a5fd404b83750c5624dc00b801b2082599cb5085790e320f74bd081ed30c205dc2058405135226b499180bd29ca266a4d4c9df139e28b490989a8935b629c4d649378816025c1228375274e55f4b559701035e4b5c1ec969902ee02f4bfa97fd18022da449b8bcd048a0dd404b97fd274e55f405e96ab2d3205dc0d792d707b25c046008b69126e5fd45c186730cea35725c1c245012e0dd4bfe97f52afa02f49d396ab2d3205dc0d792d707b25c045b483dd180224dc0fd8ccf042a216c8a192cb034e10e41118ddd18c524de30b8b8303f624da5c1cb830cca185cc4d8b8d170a03ec28487870d2e54c448185e729812eee30b95be97072eecc4c8b8296d3300404b824506ea4e9cabe96ab2e0218acb4c80df01b2463c0d792d707ba62741ec8177017a5fd4bfe857902ca140c27e80f300be1c642548c230c2e1f2c61387a50f8224a49658b690afa37745b34b699bba2da2613cb850afa2e0a611cc2319a231ac5e784391bba069c0fd957a9847308c6218b6d034e10e40fd867528be088a611c5b71b1251c2600c097048a0dd49d3957d2d565c04315969901be03648c781af25ae0f74c4e83d92fea16dcbfe98a1314a15e40b2850309fa017c38c912718022fe46188bdf04f21e1c8228ffd053a3a72600cc230cce1e1c3dd892b24124b9c613857d080a3002613c4051805308e613857d1845629e30b86670d2e241c47c87870f755c062cd9700b14b30bc6108c350c2e573448388f930a22feaa72c66929ca4784482869ab1431a4c080973d2d4955f623e957cb13b45cc13986ed0a01626e5e998998f4a628aabec40b012e09141ba81670b4a15e40ae80f3224207b4c308197036205dc202989d31361e94c5098992afa2e7cc51c7872a6162869eb957d1a054f5e30b866927ae1302c4dccd5313610cc5be8ca7313f185c9f3589b971619d4c4d589d97f630d43d287872a622d5c60287c903fa0e1c21692ceb1372e2c7138cceb13355f45cd4e2783f6389ac4bc241226162562c580cb30be57f6afe8130a3cf479c8d3586bb0d63e1ab0cc6d709b60004b0c849cb127444c9c3589183ea07c402a803b2c11607e12e981f04e5623e01e988d8dda09cac45d47f012a433c16758898b7a16dc0c958878a8e153493d8815103d6216365800f0736064ca4583ceadb318940c496d8b10720447e2588183fe069c2178222b0ff19c406493d72a3961f6369870509ba1c7ac3dc2c703ca0272c3cc0b305e561de996818511de219410658758012043ac39d5b12c0a06dc11b577d8b0a5df296dc279070e411a4a3c7c7085607ec96d84650bd6251ac38c67523c248249c393a1248561be42d893b270e4eec9d0c177274156a6312867d2b5249c22b9c56f0ae6132c085586da28e00441445027a01e409c14c8ff89e9f3d3c1d0902ab0d73ee414f8fd6b0cf1c54a5e43b38f520ecac31c17d1e5d61860d6823b22411a2e44d91430d15494e2c99252b0bf19942c5869aa9231a1c3329490a6a748f4b42532b8a1215fc07c855726a64caac29c16d03151e762db85bb0f394f3611e81ad279a20b2c18c45d01fd4b1620d92c4b0471ec440a568b820a5a2c12086490c9a15c4303822eaec30f6496b51d5900a4af42ad48e18ece10a41b291d49103161443689032ec22382110c221043e17a42f5863f0c82156c95e8806905b06b411e82348183123443f8881118220b441b849d018201dac0dc00b00120fe418782f10d8a0e6a41dc6dd0a4620eac09c0250da6148cbf8c4db09395f5635f828cafa312047dc5477a8ee34c288dc1fd22355dc60cf9770aaab185caaa57c182fe551abd0c2452d355e6e3c291e8af2b01641588288af2719a434c52ab81da4aaaa19c1bb079d34860ff841d043d21b644d91431a41170e43685c311be176c2ac48e18d361a7431788e0a7874f0c4819432af1311f41f1568b84825a2a0bac20702e951ee3d6947aad3318acb4c57398e825ce2af1c5b72bc556ee00e95baa85f187ca17483b806220eaadbc5832b6d54f6308953c91c700ac471577d8b1a3512888c66722225b22b6dd7bd120559860ff922922861f34b305545834e5b6aa19c0f70b0a551434e86330c5e176c10f94332e3523862ef88e0aec318cc34d48e181ee23842ab4d1781ee1614aa2869b082e240c40a914311361d9468b575785660e02b03c58d2c0d59761b38468aa8b161434d93c31205251e4a388b0a1af450c9148803100a1904b2e45e5885622c445c90d724524974aa285e494fb29f40368c5aae671bb486756ef87e60f4ab71d54b303609d2b6fc4950922153287bc43f21ed58562de85bb07314c862d09320a7df03ec66250f78f8e585487b89510bbe4974b6450f7ac2a254407d93ee937b26f46894db38c32066c21e87a929da36cc31990f6adb71ea487b56c18c325b6a9e1c89b228603dc110821f0bd24f0ab46c365152d4e4e30b9392acd31e2c41755d1a286138aae2cdb30336185c3d196bd2fe155fe2cd96eeaacf185c9a254e98bee0f52a6cc66725cd52ee2dc94e8a95b0d742325477a8ee344aa55c54d0a92142c2d54e2183620f6c71054a9810a5edaa3bc58d155151b633391d082eb0e3c0ba54678b2e51562858572a78b1e34b7653938cc65b8a903c617240e33229bdc41d2da9) (ReplayFast.packedGroup 6 0x1192c65c45d300306b4c0058c9971619a410981ad01922a5cc00c23921b55e1e2f0845d2dff1f8c41445e1a6d206b411e88172536335465485e12ca2251445d98c6aca32e2cad8c67525cd1786b0b8cc326d2309c66285090d0e06b411e8b8b253632a40fe881719aa1f2433a95b119925fd465e861b2a3e178497355b18f9216c43c28643128660029f7cb8b127661bc9dd878519914f1e40b8cd4a6d34da45fd93c727de32d2a5cc1fb019215fca5c53ef97165f5c54b536997f64f1c65a9369199e091c40b8f22a78f4da440d8ccea6d32fec9b493c727de59443e987dd2b61594640a8445103256c6654955919a94fbec668b8b0cd2185cbc9890523c207ec10980bd24125b1466486250b6e1d9434887872ab24bec3f28ca90c7a1f143a2844527de56c41228a9701ea03249f38cc3032e19f428597870a9556c633486172f2624148f081fb042205dc48388f91206450cad8942d313e087419f835109023e5a9f7cb8b2f26240c44d8cc527de5bfc9f34cada3c232b29e3ccb517165f6c5fd53698d2a2fec5c585f50f42185cc648cc926d24f1c65a82531202632c48388f90f7a1e04937867f1e454f1e9b48a970f564f1c5c581fb2ca2633640c8cd4aca32e2c33487e3301256a4482965119854f1e9e38b8aa6d32e2cc668cb526d24f1e0bb881919aa4f1cc0453698bea18243d098cd196a09145c5948b03de0f7404b8c45197a1c749b458cdafb62e2ac65d7fb171563265fd97cd171552de21394b6a49f049423451d788be475c92745538852154ac63d68d08d11cee39d8516af2349fcbc840e18cba19342d084a701c2151ac62d1e124b1201e21a87670f9a201ac61c5650ee523660d688d8a8e31bb4a3858c18dee5d1ac5fc60b09de07d2131c26304be0f2abf8c6d72fe162f63d18804aeef0a1c6c79776b17719f42518544b173026c89054ad883652b2468c8d10d3162de3c6974eb16b48cc42a58b382ee469ac14c1fb30515e96287810eae37098c1308402a7bb07bc16381f0a65316ec1cd52cf8e520b2416581ec9ccb06c41e981f503e2016602c8e64a26b44d499446378d0e1e940d396ed1252226c47886372e3522a63e48787070e1e94454863325ca547c49d85df27b922a63d283ef259e5e9445458b19e462fbac57cf2314f162b605a810eb1571e1c3c68c2cb1533b0408c8e80b14f109c210841b17e96296463883900e9033e26d80ceaca71a44b2951eb835e47aac50c80f0c1513b62768f829fff0c047ff58458d666112276cfa305fa3b0202dc4ed00b6133aad8c6912b62525cb9e529783564a5ac4ec7a325a129be7918a6eae531d9c6494ba5845a5ca2096c0c925e604b40bb8ba48f3f142c3cf85730bf2082495752198f8e4862c4dc629048e5a6ac30cc4108c960ae0829602ae571e149dd88cf919e5caabfec0ed0d0202ba15fc2bf23d952f60b790cd08820e6a0ebc07f012e075ca5e534b8cde4d2abfbc56d02215f4e11c938eac7708a4b1d4e1f856e387ab80c1e903aa182a8cdc0292c46466c865519185764642b50c31b2aad0efe1df973cad330fe41cd5579848655e2b45c1ad047a59eaa08c76701f250443ff56678cf25fda9b4c6170cd24da434c55c5887e57128f1c17723c553ce0be94f2930f1f342188387130e47d2ae6c1fd2dc156fe3e490f0ab3b10a498e52a18c2e4a82ac6cbc108c955f62f3855a9a435f4c690557b8f8e485a9f8d3f10d9d51562ca9454a9bf4ff440a48d9847a18a4a6f882c8ac708f431481b90d1a1ec4229944d273620b48e286590d52182c2b188d8aa631ea421292eea9cb019414454dfb12208c2a60c7a52aa922b63e488aca8371f241c388aca7c3185c9f096848bcb22c42f2894924521774a0d54a7835e021c8905491a9be2052a2fc76728a1138630a84bd09c1514e9228c64a87b19dc922973aa7f715f4ae6949112052c76c1187b120f20f52557c8110ee529f63879174949f293c53e807100d62aba527ca4f16394f5e37584b6a647147426c849ca56f3c6c7c4834b1f013e4e23c837a87830e741d08f92877f0efc1e051f185ea0dea8c8c31b04dd0b9e39782e69e3b1bb48b0435586aa3f14ace8f2686ab3c741a183551f2d3c76790833d1e3902ae07380ab045d4306008800901393f8e86086a71fc5411630e92b6a08318ac8c78021010e13f27fec1ad03ea59e474ec1411b1308041174d5d830247c413447b79136450c0fd87b698c719cc8d3966f02ee125ca1e820c984f1674b454c23835e08e4080822e9803025c315867d0946567c2d0804d09fa061c8c780db27f52e360f894a703d911ae23583e2970b0bfc8c84b83876a0e525b4c6f528a526ee0098019021d26b6003801303265a6225cc47d097122f60b6820a89730dd41228097224206ac25c81af135a5a84b55986103da22f49918009032526b6122809703da44840d881ab117a18acc15826b0325267e33186650cd22eda49bc78f223512e645e8245012e0dd4bfe862b0d761b0c006801d135212e449b819303dd24de04b87272b1922f604b8375126e26a412297f5133e22f24d4c25d04be0f7416748bd84ba097c36186bb136a1c9c45e499f926e097412f86c30d76025c1ba899f135261824cfc93704ba097c36186bb048a025c1ba899f13530f7439388bd1375267e12e825f0d861aec315912103da))))) (q (q (q (ReplayFast.packedGroup 6 0x90c40d928b19ae534c65448598f02469c0bb8b8b01222c0c54b80c9198649b465e806d26c61e0454b8b8b0192330c9368cbd234e05dc8838ca9270e335440e88591969441e54b8b8b018e31dc88384051969441e54b878101222c0c5c580c9198649b465e806d220d216654b8091160601b442c52078b064fda883c781234e05dc0488b0310b3070493f88b5318d030e3c08b8b01222c0c54b89d313ae030c882966f234e125c0bb861f274e32a41029107041a0324661926d240e32f4662806d0b0612f442c81c0a20f024458193a71952469c0bb966f092e217c8e3927f198a56cc0e0819700d201b4a058cbd08a2441a9d3d66f234e01249d38cb525ba335c9e3809116062e2c0fe91a702ee59bc24b8675270e4e2c42f91c700d201b4a968cc52f1e32f29d3c9d313ae090c40d881d0a0a335c66a841727dd491e0488b030976130c65e861d248d481e33b85b72fe65154957912d0e2244aa8e3c86111aa217c466809116062e2c9038cc324da32f430e806d0b06471a903c67301925e9a882c78d199127563c2881d19a9030e66780c319922e2c0488b0302fe481a061cccf152e44145c58091160619a430c8697120e49fc4668781018632a44ea90eb198649b4982ccbd00da4856a238177038143ae5c58091160619a430c8697120a47840fe885c93ab02445818619171619fc33e8cd530fe330a061c0c3196a110c102848304652746661926d1979087e33f86608187333c54b91051716024458186690c321a5c48788bb120e49fc466890523c2117412a80c319520814119968d3199030e3c08b8b01222c0c0fe925910ba05dc661926d0cfa5ba465e4091a97e087c8758b8b260a2a5c0488cd727d6333c34686290cf6030c3548bfb2de64b7465487d927025a2c20b88e125de33140c28ba50b6e332210fd0eb1716024466b821f047a5674667421fa1d64c1422e8bfb04a6030e875809119ae10ac90a8b8b03f643ac0488cd708564c1454b89d513a2450c86b821d043e1d942ef80f301ee3314a2a80c31985177642d91e12452241440085dd0d314c16875809119ae274c4eb96f32b9a333c314867b2c2e091cad1934f19861aa4c1887cd197a2fec6549305035a48dc74e968b19924e9c08097a2ab9b43ac0488cd717164c7496e8417085632a45fd8205035a08e411855a381225bcc66b86290cf6585c123934f19861aa465e85790b3a3314ac5c509097a517aa5fc0912fb243aa9f7d3d124524fbaa00c1ad047259ea9f5c09121d61a549e75105a20a163465e53cf88ba209a9b4c1fb0856084c42d9143245252fc2f593cea64f1aa495fc67b104143ae95f8cbd0c3643ac65a52bf8122335c65a8cad199e207466a87c7171619d412493270d12249c661878726fe47442ec86111276332447a87630a125b42875ccad199e2e2c40e8cd501224dfc66b4cad995a1a5465a8091257e207c9b491e1223a43ac30b8b8b0cd2574c48388f918ee4fac12293270fee084cbe883071fb14fae04896f3264e2e2c1ee87c1188a1c6499696bf1992609465e958b19854afe65a840b0d2a024440f47b981ea1ee2882c58b257e44146615369a6d22fec4828869171619a40488cd70d32177c21f94bea6d3252c0488cd7035a08ecb4182351952105ca004cad996a32b4875ca97171619a40488cd70c2e5bcc34c890324525ef497c90eaa64f2e2c0fd81fd21d72fecb418ca89c4f00f40f64caf82ee4bca656c0f3171619a40488cd7195a185cb798697120648a46578bfb087e389a657c09119ae5a0c97c8ca8995b03cc5c586690122335c6568cbd0c2a1604662810517f607ec21f93eb043d32b604b862b048a03cc0488cd71716185cb7984b918ee32bc654968317f6627cbc98197120a32b40f74caf97161f3497c843512964b34ae64091a6d2024465a96831032206c6548cd5199e60f4b2845e1a64e2402048cb8b0bc2333c3349369012215e434d890523c232bc54b97d3195249640bb936d197a18549624e9d835a08e491b8e9d25a532be5c585e1199e19a465780910af21a6c48291e12c2643ac5c585e1199e19a46578ca9012215e434d890523c207f410980c919861a0492c81772bfa568c3c087a11fdd584e5c58ca903fa6322ad1d0eb171617846678669195e32a404885790d3624148f081fd04260324661868124b205dc08b95fd0d021f4c5c58ccf0cd215e434d890523c249640bb890f1176274c4eb818508c6332420b85d1095a1e44c0795a2abfb2e2c937983ea1d717840d04caf822e5a349b481ad08a2502c0798b8b0bc2333c33480910af21174afe80c718ee1dae204882881232e2c2f08ccf0cd2584c654809126d206b4228940b01e65f4c54b97872d1a57f2048d3692fa62a5c0d68451281608144e989d70b1a4afc65e8107021202442c58cc28123130c31586910a1632bc875880d0ed64e6432385bd16d60084252809109f957f6afe869aaf0f4da4b098ca92fa6178422e8829152e2e2c063840918ed584e5c585e1199e07f4bc38cd5120224148f0961331931894c1fd34b1991584e5c585e1199e19a4480890523c249640bb81fd042602f448788bb1206226c22e9369035a1a444e989d73192330c34098cb152e031c63b87590a96152432a85070cba14342858cc5257e633cb098555197a12ecc1f58cf81e6046c11b98cd882e) (ReplayFast.packedGroup 6 0xc047d3539d8f0e29a29b1d3631d7e0bdc75d536386060be47c04fbda6c63cfe3fb8bb785ea1d7a3fad39726c60bd47d187f51d820bf47c186f305ea2edc3fd87970d8a1d825dbc2f50de6433c79f97051f8e335c0258fbd0b822adc06380cb176d4e5e17a80eca6c70bd499880ed26354cc6998830706023e8a998cfb105f23f0a98dcec11d9e0bec75f531388ba115a982c24701fd4b262139546a583067cbb552bd82fe4b22948c8b5256944de89b96eca49f090490e5247a5ce471e9749386a20f067ca9251058856435a880cf971f060a4c74050ff80be043a875c177272d335e02595c699ab1df41cd4ccf89023eea664d44d0cbe5102662c25504a606b4a054cc38846559265ec66f02fe10747974cb587b21ec41e94ca9897a1424989910e988b0ddc04a815c97f712f42c1855897171d9c9ec4b698c7a55f2581d7f908c92a5e30889d58f0a1e8c9ce4801a66a20024e9c6752aa124e6210836525811ede0bf931a8387070c5c5809102fa2c0a0e1c0c30386333c3db80c30386333c49c881719ad24e63fe8b8b2de610a497741c39272274c65481c3121e22ec65a80c3081231dc1ae846893a702445818b8b0cd253c492c4939927232a4061881919ae10d449c8ca90186206466b87cd01222c0c5c588552e62240a49cc40701872e2c0488b03018633240bf8cd50f0a4b7c477911d106a173e495942e89a74af49ae40c396d2330c4ea893919aa030c54b87632fea15e42ce8cbd198a12f428484d319ae5bcc3e3945e89a72a5c33b868d0b6e030c0488b8b1036134c5fd85cf03f207f465488dba53611443ee860929be08ca2e7c091152e030c40d84d317f62c0c65a86210cee5fd465e85cf188a0dcc66187630b3a331428484bd171619d44e989d721d656640468cc1254a236a875d7f52e764e540bb8417195f60b41084a9781222c0c5c58a9701852da60488b03127218840618b69171527560488b03127218840618b8b13aa330c5b4d287152f092c1208cb52f9e2fea4eaccd5171631dc49c86750a32605c066875f13aa14a6430886511aa25143f487e50c7a14a24eacb8b019a146433b80c3304a08340fd817717f659248d38241312e2da476749d18cea05f4b84493981222c0c6678b8b19aa05f40e1890523c252820e1c091160621545c540c3818624ac5c589d119aa0244581893324ba2154667911d038615e454b92df19921d8c49c809116062e2c0618859152d27460488b031716030c499925d10aa333c54b881d10b232d249cccb51036090c66b96f317f61f1ca0647b7903a32d2061c1c301862e2c0488b03152e232c65a893924fe241c42a8ccf0f6e206cb7987bc927302445818b8b02fa030ca1748cb82fa232c106885f23c249fc45981c1025611a2465c129024e083e23493310381070e0618b8b01222c0c54b81c3041e32d40be885921be50bcb798851102e47849048cd5266a19d43f34859925624cc49a91e1237622ec0be820d249e0702425d36304191ede048861f1605149e06487b710865332107c1c31036335c40e8cd501222c0ca098b8a83872e2c0488b03152e333c3349291120a47840e1817d2c9e32a410680c7220d070e0e18091199e2a5c65a825501222c0c5c59291121e22ec483927f120a478430c866902fa593c1068ca9038a07040928197295e117a0e1c09116062e2c66792911206450c54b945d17f50476af88904820f05dc10640c3971602445818a9701862fec0cd81fb023a070c0838ccf0cd24a4448189052286478410d81190425041e54b80911606070c0368cbd00d204740618bfb0f02041c661926d124e33244ea824c820f2e2c0fd8091160603241078cc902fe184c49c8107092e216cbcf87b71989083e5c580c90ce607ec0488b03033659bc8d3849702ee509c979886910c2471c10d88d5198a03cc29385072201070e08e8b8b01862fec0fd80911606066c3c08a97041e33244258cc30ce6032442c966f234e125c0bb942725e621a4465885110c2471c10d81c311aa3314079861d0a4e491c65e850721fd216654b8b8b1096330c0648673023a030c5fd81fb01222c0c66795ef2521212e54b80c317f604741078cc901222c0c0cd8781171649b465e861d1096070c0bb91a710b2333c466958890972a5c0618bfb171607ec0488b030336213c8a1943e841f2e2c0fd80911606066c337817f0c26070c427885124fe450c8f0911d120e532c08392f326364a4466280bd1986125c667850b0cf216542a3411d9716030c5fd81fb01222c0c0cd8781152e212c1078cc902fe184c0e1884f10a2450c8f0821b023a041a107ca970f02030c5fd884b0af22e2c0fd80911606066c4e88ccf0c4219dc8d386a902ee093440e8cd50c3e19d40e1884f10a2450c8f0821b023a083a425cb8b03f60244581819b00da049c0908cbd043621a48f08107199227449368ccf198632bc8d341078cde05fc10740c3a20a030c0798781171602445818a97020e333c4e8929121d6241c4878cb5119a49fc425968d10b204c40648cc293a316342c589d0a1d702445818b8b2522241c48788cd24fe212c42c8cc3019243ac0988ca906be441e2028c7690b31e040488b0324da19f498241078f0259bc8d3804902ee125c0618b8b152e274c4eb8859041a216c8f091c7245222cc66281072d12441cc638cb4a20f)) (q (ReplayFast.packedGroup 6 0x4e478d83471efe0abc7c940eb804e0c0417d83ed05ea03ac0b4834b069a3b0479f8fc0869b0aec15f91771d990d2e7c18f8d08f217320b4c169294105e6027802b0dba13649918121314905a60758fd7004e0c043a282f502d20afc98d416985ea3cfa075c02706020bec1f682f501d6136c26b817902d20d2c8bb826d007a39ba1a5c2bb05823a020b4cf831d7639ec23c816906f10ac6312925e82f30fb4013817901d6135c26d83011d760bd417d8f8302d216ca0bcc0eb09b6009c17d8fb92d423a0a0b4c14b02a63a1a075c02706020bec1f680eb02d23e0c8bb8ec082d303ac013816906020bd48bb817922b23b1a0bcc345069a0d2c75e8ed120f23aba0b4c0eb004e0c041f682f51d7605a47bf81791e360d3c95b8f911b1e0eeca50417982721aba0b4c02706021cbc17d825b07da1c140bc82b11cf60a6c1a382df069205a2158c3ed004e0c0475d814b06023aec01c82f50a7d05e61f6802706023aec17a80230056155a075c02706020fb417a80eb004600ac28d82b102f23aec2abce7b029614fea5283471e3505e628d82b106020bec15e834702f1146e18082fb1f063a04155851b068e3e5a075c02705f60fb407587050bda03ac382855707da03ac3828f7f055e5282075c02705f60fb407585ed01d6155c1f6853f004e0c0417a8ebb1e3604e42d9453f851e1b74013830107da0bd41a3853f122e24644608837093a146431a82b1009e01dc08b87a7054e03b475d47a781da3af231ac28f004e0bec1f68f831f2e1fd415581171b6a3a0229fc28f0a7d17b67c18f9705523ee22d9c48106fd155e15d82a71f310ac61588e7d054e39ea158c2b1057a3dfa28dc2f51f063b04790803d1d2103ae14786dd004e0c0439782fb04b60fb417a82df068e0d240b481790e3e245c460849d0a32147407587f51d8205347df438d9e423f147dd8fbf3106630a075c2bd1d763c6c01c814b01d505e617a8e7b1d0239bc73a8043230505a636e848d00a214fc48a8917123221f4358882b118220dcb1185b326465fc424f807900ee067c1c687a70a36184c0bc81311086212444d81690aae18d424785ec8a7f1b7438f40279f4e3afc7d586dd0a7e0fb47c0874505ea4e9c79e82c105760b0c73f93311f5e009c98d89b91e3d3cf67da86dd09a209b4137800b008e00f435b86ed1e7a39fc7d78035117e21f47d149b9922e3cf402189b8806b00d48c54ebf87da3e043f7c2f5274514fe1f68f810a7e4fac3f749b9918226e23f7c53f07da3e0417a87ef057e3eba3f7c3ed1f020bd457687ef1cfe0fb47c082f522923eac79e95f91d7e604c45f887d04da002c8ae826f1f6a1adc7d38fa387423e941cc83ab076e3e5413ec0510e0a0a6c13e453f87da3e043a282f526624c6c021826d05ea0fb47c0874526624c6c021954b1f6a1b6c3f78e7f0a7e433c37686f91f5e3eac7d189b98056136c24f97f10b7e14640c98019237d14fe17a83ed1f021d14998931b00861fbc73f8f3d004e3eac8ab89b90a7e5b8a013c2f507da3e043a293312636010caa58fb50db6009c7d1c8c512323c7c7d34f3f8dda535a78fc28f05520b0c7ca8faf0e0a136c38f4027804e0bd41f68f810e8a4cc498d80432a963ed436d918b09b63ebc37682748fdf0fb47c0874505ea00f43f793311f464c6c6eb82ab1f2a0cec78f8e91826a52926ebc2f5159b00f413647ef87da3e043a4c2f52aad0fb617a830505fe0c247d18ebf07da39fc0a5945d08f20de6163837887db09941f694a08d5f12041c143ed860a0bfc7d1847905ea0fb42e6c2c906f50fb63a2826507da4f6401482ff06123afc1828fa30dbe3cfc15084db0b9a51543f786af0a322b32357c4db054200a436f849d118a248448c871f0d5e1e1c3a447ef822e04e40a98f1f1f5a013cb0d93228b9b0c1417f8fa308f214c617a840f8fe610521fec46d08a90fb617f83091d7e01a41828fa30e8a0ff479e80451bae511c17a83ed28aa0e7c7d38fa508f205bc20a840d032619fc3ec85cb015e350407743ed808a449c2e683ed0a7e14c40c9818f035605b4890866108f21fbc20a43fd85fe0c2475f83051f46375c3a2944705ea0e741d1945d1f4a3ed423c86f507fa011420a840d1d220fec8cf43fd8fde0ff420751838152460a9ecd3d91f1552867c3945d85fe3e9a9d3c2f522ba1bdca6b945d26620aec9d3545f918e20e403c545da6360aec76254559f6a0bfc7f954479baa0bfc6fa53d99fce0bfc7d54f3f9f5e0bfc7f84acd9e7e0bd49ec82ff05ea03b45668ecea81b0b1c0ef83e6a7b303b475f4f3f85ea3cfca2382fd28193cfe9ec8fbd05ea3cfcaab8e8b060239fa138c03d04e1511e7c082f5060251529ecc2f527b2511c18082fd28ab2b347c75447a7b20bd47c0940d86122b347d853ef87f647029eccf3f27b12b363fb875e949b293406580cd1481293652680c715992c9629185c116494f667de93d9284e01a417a82bf288e1be49f793a7057611e41f3933d0c5650341808f3d1f6a3ebc7d585c10a46136c69d540d9fe63f9ca068f470b8234ec0658ab6a88f46449d354278fe61e629eccfbd05ea4f643f993c6976f1fc45db540d9fe2136c7f353d99f7a4f649f7c2f527de011c86786f304da0aec7ec53ef808e0bd4180826d27d70aec7d353d99f7a0bd46f4867f278f120420a53a79fb2) (q (ReplayFast.packedGroup 6 0x327c5bc881d00a60ecc40b87d90cf61a34641848f0c524e04b4586a906fe105c2bc8a8d06ca0e346ec8551174a5ca464a448f9906014c1d98a8d06da186c40b87a5040a1f6433d868d091e439c11985f70bfa1aa43308afb1942157c7c58526891f0db420b836510de2bea1d9c81d18fe320c96e910c80a7090c641823d07ca205c546828f19421e9457d83650c3e067c2128cc308ce44ecbd588b10daa4b2c914968f11c20eccc5e870700a6123a437c19f1985149e212819f208a5a3c427412d825a31da116cc9f103a2fbc293812d045a045c126809110de320a116c22d0a4e04b46398a83048e2bc2639ca8d17de320c293822d18e6091c62c982898e72b141238a5c845b04b40e18bef033606fc64f812d190619ec1168b79192e43743108c728a4f327c2938bef103a03fa293cc9f025a149c0488bef103a320c8ed8b788a4f327c096836d102e2fbc6508a8d15f6070c0cd94170a4d04b664f812d2219083e0be820e894f140c27f84a7231d155642d885f113649fc2aa85e92b6522ae0be866f316d210e0be97b4877b0ef4305479f8f9a22aa096cc9f192204b457d881d31360f945bc412d95f62de440e8c83085204b49c18a8d18fe0d949a9412d951a20741f28c830cf62fbc1b28fd3085218a40fd97bd01ea1ee4421885b10e204b44a998bd27fe1d94b9487c518fe323c2ca879e9923327c6488ca30f4610a45f78b792d7a2284494884f1da2325a651cca3193d3b4630f934527421ef2648cc91194720746414c9188ba10a46518241151a0dfc1b28c9104822a345bc844d11961a9c8454ca3a43a324696e8c7e871b0e34120822906fe3f8cc61908a871b03cc1c6837f184e051c3b98fec9917002413a4c7b87ce41e41e94c73aa4a21aa451c8a317e3067c8714b7586ca4dd2544c7ad07220f3a537c7452885251e79f985e823b032408e985e92271e343d2953c8c930f64a4e4599a20a4882293c84f2089135e0fd91d886db2a24645836d16f2249c7f580ed103a1d7c26b85270b32206c648459981923b3c40d97251945149e40d8a8e89af3fac54689271fd603b440e84d717e25a0c2938c8f0ce603242848d970d12327c63f87c703fa5404a8e4527924e20745f881ad19265a54326846f0461135e493881d0c5207ec26b83d9036258440fa817700d2149c64985992d2a327c32386490f8e4e64a4d87a10eca1ffc4a591e125e6323a293cc8f0afe149a26bc92718e50db664589271512320c893891316f231ec1b6867b2d2a135a1b6c1fb0432249c64f89470cea49f49b48b752a1e0db45374c7b9f5e244e5bc918b151a3b448c5892703f2320c63d891317de543c10292f118fe10944c94c7b81da320c5f7820518f603247d54c7b9fa631ea768c927231603b48cf8599151a3b440648c8e9da32fbc0d68231155e5ca4768519f8ffa18a4993518b8ffa456695f934ea24f1054886c8171941442e9c788209fd75fd449386290b4a498c04b848703ea4a240f64fd3883e4d4a544ca8919153ebe0d28c829f570dfc7604a8996f22a246418fab192e19dcbfa9695151a324c20a8817193232827d5ca8919062bec95e8c9f0cf6205cb4a91311942324c5468c998f462382544cc8b16f2207464f867515f6249c6478a89103632843d18c990b32309cb4a8763151a192464b93770192526c96f87652875326640d8ca1103a327c3d19307192e1d8c2bc8927191e324c28487a30f8e5044b948a8d281e5fd44a594f7192d2a265bc8afb1f56540c40e892703f63ebc544881b0ebe3244b928a8f0b4a5fd47f58c9902fe4fb43c28f470a3e489c7f94a899f5e2074493881b0ebe3244b928a889f5f207440d8ca29f5720745f79389193d31ce64f81fb24fa31cc3af981715112fc608b80ed17e258ac5f4875f2d263b3a2a8c5512e523282654c0691951228621388a0896712cc9fa81ec9f4b513ca324fa3ab86552a7c9c66f26293e468bc98669f1712f46494a89822e4aaa3f5c1fb0fd52a1ea758a890b0e2a1a7c0c1fb0982473410e4f7f8b7a55c279fd11310b907de0fb84029e7b413c7fc839f208d3c7e1c28893074d3c6e7528e9905223a4a766c6bf0f660e6c1e74ec9807650da763c0a9219123b63c688ec9d7f4de492a92b29d7b1eac1cb4eaf80565fc2748c24528f939fe04a82529cfb42041989048837b005c00f81bd2d6136d622483d299875e448224af5a0960a7c81e421b8436240c2ef8696937316842a547a788721e9a48ac03b032112ce02484b2914307ec30997c090571864a8647f58c32067c9a147a78cea618a357c8a123ca620231ac2871b160a1436080070a0917b600d801f041652ea2e6caf51d1112ae311925f24de12ac49745b3a96a117a2abc43f06f101ae03585568ae7090c90e455783fe43f229fd15d19ae09b228dc23f2899135e5bc8a8d191e324c1f6c67329710de60fd9546869b0d943b3932a845b2bec63b8cc316f105a61f9839681d708b405885730221009e17a83ed004e0bec0b48f8301d64f1a1a3c537277d03ae1f6802702d20bec7c1848107da009c18081691d7603ac7c582fb1f060bd40228dcf1b9a460c20687d9068e1fe41a5c045233d0d1e1fb92b682d305a407587ef1fa505a6075802706020bec1f682f502d20d1c764910b22910d1ea6b91770df244320b4cf831d7605a423c837e82d3) (ReplayFast.packedGroup 6 0x208c4f3c67f211520163b384291009154e2d48617143633142a98a2514325c1c482911d265a26722a9ccc514361e8c007801f0036005c2a991df00f9154e4f387a32d8a154c50849e78c2e279c4c789e9218f542cb834f67a23a4cb2793ca25147e267495e8980998b12542dc967d0b524df24b3c96714052806662958e8ab3185c2ac8a01263128569d491cb2a7516a62d497ca93ff1144102801b002e06b4be98f668b5312542dc967d142a1f7422882050d8e1b042d48771292126465018991138e516c4b945a99436185cb838903113615f424a85b92cfa1a5407996752ad21d9493b85f50c124a6c5048491092616a40a2813d09f916a62d4880704a9156650d8a012ad2156425e89fe9d4f0f74748493d8f4624f44864d97acda365c7534a1381f63c9a507c68d092a16e433d8a0e869b28b4b3e834d14253dde0138fc29e7359f45094ebf812e448a2e1ce8f1e71088607d8767087e170c1104ea7892212542d186790a8d39f695289049bd7066c0fd94e690db0814abc421b8cd207ec2c280f70b8621b410d4cbd8036005c537c10f25f9030e061899a900f18ac248849309f613f404d9672818737ac3348a1b0186185c5378807197a254492e86972c1615e475383cc997b20648cf8a3c900f030c50d8deb14de206451e87a312f6201c42a4a6f9436030c6f581fd14721f2465e8a1514de39f451c4cbd8c2e1244b838cbd120929be4bd91e914de19f4b384e7da4565e6c5104a6f90aa29bc4824deb9456030c4cd8deb103a28e47d58a212ce25cac9dd81771276584491481c323ea206c51e4deb818625ec6f5881d147137ae4cd849123b22884b24966f02ee1e048e34d9781c61d72537c675092212548f09209042629bc3f44cbda412478433481fd0f9254749fd87e90a46120c6f54807920648a44034a17889657ea24cc49112ea25cc4bf89770af61e1424c90c692cf1e14505495f9d1e3c9a4aac2c32e8d0f362c2896481870f34061899b0c2e07f49758a210cd207f4480890523c208440bb84910c4617442ea867f0f0247a451c40c3879a030cb358a2a91e708e40d692d681870f344fa8a1b0922124c50b8f77133607f406189610c4e23cc4b3895526f205fc9b7885f2a5a01a4a1548f38d0e25a489387cd2d0a23cc4af4967acae205c4ac983312cd030e515899b0cde07f42d886870b72124c31380c3197a25ecb298a3d23c61f349ea9684997b32f496e89ab147a1ec473e40c38c22070c96e8a3d018626ac6cb897b033e3afa6cbc1fd001e006c40b823d1472249c3e48d9714293dde4cd8a211eee20a424896492cde05dc3c08a39238f471c9dd51e39456449c50a4f77879a27d450b800f0c46124433f85d1003e497c0c5878102ee4b7451e85b90926205cb298f77139e224c459929e9eef16e424988172ca643844e74a17879a27d42488f7713362404334890523c249640bb8a17137e188c91049bf937e2ada50bc669120224148f0925902ee243c45d9209142e2dd455b4a1783fa1244311959f0baa1e049dd896710ba285a7bbc9f5079a266c33185b9092624049f08905121e478445d9379253e26fc4aa89690b8a25624dfc901121e22ec5ba45c58c56594a1e6ca1b079a17144df867f141228ac2c08f7712f6266c334964e9eef1244312899b0ba207f4480866923c526fe1e689bf141228ac51093e9142926fe5108a09133617144fa83cd145607f43408a1b0b022404b2a890f017a22ecb6f8759295a26fa2e2c829079b4aacbaa85b90926282430d85c50c52205cb298fab1472070c1e68a208b8b266c0fe861b001e007c4bd92b314420634337817f251217149b79257142a136426d89650b463dda959c491001e007c0c596488187266c0fe8491083a030c4bd8cbd2a8e5e6451040c3933616e42498629102e594c8ed80c2a55727d496e8a3ca51319cc24c85c4a4af01b49c5522b8cfa3fea913c5b909261894b2952218cfe1742035c61f00d547660bf972aa39b0904c13519f8f9a1e8c3b387fea3175924aa6966ea2771a5412851278922003c24a801b0cf2167c41085470a8a1d640734f67821e08da7a7c58112b93b467688f67073e3d3a6cbc1170d0e1464284867310ba0324074885b1b2e23d275fcebf133544361c38419213544160fd90e3a4ae4d12845c7d9205541161288f22a0571a4c10294ba9fdb5704bdd4fe38ee25eea7d7c00f003e064cb084fab8cee3fea7c5c1fd0cd23cfea8b82109da33d9c7b9839d20550b16162988e9cfb1a4c0dc96b09c9310fc7244e6f957e30dc07b8d6e99873b6477582ff1e1d328e20d8d06992b613c10646018c0217ec3a082eb07fe1982649c67f24bd324620384050ebd1b563d88826806b1b5426d8034991f21540be949498ff0c3c1fc96b298ef39f41a28333207931ce08d8e6e9507064c003987493273bdc76c82f71dd5228e3e693ff2456574a437c0990abd1c1eb078f708abf0b3ca8382d88aa30a3489f45278d024aba1d9c19f29f90db621887a9114647d2116c22f0cba49d2096cc9f045a04b40298b7906da207464188171942109463f81fd13250db6120836d184e205c3d2881d190610841d9928719425ca4c5e8c93191e123e4a788df290d0ece1208817040a1f641b68c270cf61a342f785f70cc259ec28380f319425ca4649838d897a4752029c12d045a)))) (q (q (ReplayFast.packedGroup 6 0x630a450c3fb02e6452a438d3ef0e71201e18283071d751fae8808f990f2f0a5c78d47958cfa49ca3b6c76d1d3240f4151904a8edb1db414b82991d511db6752829b210918263b68609204d1db657a8ff88c130a4414a90848b87575c59c45b184de09b435a800905e116a6a2c823304060baa2acc39d1f91154e1018774893306e4574433789323e8419b8f9489330cf41988fb288874a6c3049276879b110c082958e834b064c01081af2251030eac083951f9501ee0d280c32f9601ea1a6c0fb2fc502461b385e080f701ec0d2899b018607ec048834d079a27e44bf84991142288a24cc97f0c3e1244b24817725910f3603d81a51336030c048834d09220f344b884992c9259bc0bb87810aa65c0c4e04553943601ec4cd80c30b521b1c3608deb10e2254cbba8fe313f912664b889e90f0a1faa1e6c07b034a266c0618091069a286c10c8f23079a1b2c35c8795049a1a9c403855309324af451043cd80f6266c8ed8675034a030c048834d03f616a424896492cde05dc3c0821123de217c47c927f285e25bc7f68980869b086482289ec812301ec0d2899b018602444f68a2d23b6273c2e18a3308565b52048c07b034a266c06189f51472476c7d58629012259c4b2b91ef147906f61ec81b10c4a3a42061c1a5018606f440f40c38186266c1a68901120e23e448291e10cd2185c03d81fb034a1244bae855901225bb4b388625267e17521a6c1bd1455030e50d807b034a06f40618a2b147243dc51e40c38b523fb450d807b133606f4061834d1455030e4bc896f034e030a110c669191d06f60d286cb0d721e5c0d28a39103616c450d807b079a08843c280170432006cb35810d0c4e1a3436586c10f6a06f41248f2901ee25922d8c07b13360f34110966b092259bc7d7878512ca48944bd43cd892259bc03d899b03f606941e68faf0b62288c4e5927d103628922d8c4912cde266c50d807b034a0f347d786870b62184449e84bd0eda27643d281a7119221ac86a881b147d1db603d81a513360f343c282491036286c36386c10eda3a3c7fa493d83f6282c4e3881b24fa28321e6c4912cde003c00f818d079a25cc4b38a0302fe48947a4824b12b90f36248966f2ce20f322a9c6c70d72365a1e6c2211472003c248966f003e0634baa897b033605fc9dc8f7509b63dea110c4912cde28820d2c5a90fb201ec50d82210aa624f440c8a2b13ea266c0d2866912ca0f3468b93c30f62108c0e1493d84421b1c360876d00f6086450d801b002e04547478a128aa7088440b8553103a27d22a9c6c70d821db403d82191436006c00b9831021a259407b895e8443154c11088171455170e91397cd1439088649e8553044216a403d821914361b1c00d86c1002e1db45158a3d141e07e43538807141227144bd8247021a25844b280f70b8524f611089f4900f59ac403824c8aa7088403d82190d2a44ec2a988268ab33fb42d4455393ea266ca8a89d7244e5f345104221903a28ac40c807b1436154c4bd8245044225a4747888084430f34110455390320d34ae2899c869b066c061c0fb313d01ee06189e30aa628ac4d5801b002e01ec90e895b25f901ee49e8a1b13560d342ac807b0c12081450795c124ee3a3c4fa86cb0d7225d43ca89771fe924f64d58205141e5f644d585590c121b1c36084512fcd01ee0cb8205141e264403d87dd0d4240aa03dc07b12fe25bc4c0952f084a486203dc491147201ec79389db2c9259bc3d28df080f7187c248800f003e006c00b957b00f64af449e9785139526461218205141e12444b889f91382263c3d292bb13d259246f8966e8ab326ac00d80170ab2114494d940b12b70904087455993560814507834d0d265d6430686270c4215644ad928b21ce27e44f489fd082e27524adc2410486256c4b889f9138227a44f2898f00da067c9dc455993561a4cbac86a50ab125862c189648ab326ac34997590c42189c3068205141e0d3450d90e7082e15644b089cb13aa276a4b0c205141e55ec79345598d0e25fc51189d92a9e282c51f85b1033e1d9c25e88c9129a62f21a6c9ab0d2606b42d48559069a18a49c19758869b15644d585a92d0606b42a98693143612542dc89ed14661e8c1a6921d23925d6420b860d0c4a18ac4028767143a28144a789d511be28b4a438f38869b154c2ac8a33135616a4b4189ed143612542dc8239132e25841a68553135608e42d4968313da1564519801b002e1f1c90b8a6f139d15664d589ff0b51154e4d580c30aa61564b4189e28ab3030c2ac89e290471e940cf88f08ab3208c30b86951436006c00b84430ab208fc5088a190d3a241c93f810f25fa502c4c886092c42265440c8a3c943316147a74a1193ce156411f84430036005c087940b0bee25aa2acc8230886563c07989750ab24a3434a89958d8e1b04bf3881e8ab3286c24a85b92cfa20644cf8e8f0ab125d694585f713ce25aa411c8230b5225d44bbc4072ce1208e2d4882312eb279c311896b8922003c00f818b2eba1752411c5a912d625d411f8823197a25da4c4c17d2de1208e30b882321b2241c65e88f9275226224bad21d12ea25de4e591dd132925d630b8823133525ae2d484950b7225d4b3e897f12d625dc42bc61710ad25d64b589770c2e286c8638974904705fc9ef45539356154c2d4c0c313c5154e34a85a90aa6) (q (ReplayFast.packedGroup 6 0x38947158e9900e600047128e2b05920e0400080a31c4901ce0008e25064a36340148e2b1c660a8478d8879106e085c08b807909a21374148806d1c62367c0398cbd1b5e11e432b85fb104e50c42d54079800238947198217022e363401482a11e3621e441b887310fa38ac23c8381055e386c02893b300f20eac0df83e2842f363401482a11e3621ec4578879106e20fc36c80011c4a0c940c682f51c560cf471882171c6e0d0c03b804f00a236bc70d82af20f10d0e6c684d10522367c1a1851901a202946d7814729e90d0e26880a30b59085e7158d8d0052000471286d905423c6c43c883710f622bc19e8e3110660c940c682f5042e14d471a84792dfe1d2a19ec4dd042f01dc02780511b5e386c15791750dfa1c7a000cd8d005238ac14e8f1b10f622bc1a18e31000238dc19e8e1b068238b44b98e330db213746d840019b1a0d0c718812b00520a7478d887b115e21e447288371c56360c2d783471c661b6426e858f0e3e365c03b80010c321c1438187011b5e067470d88f1042e24a442783b721be56cc1d08e28868f36341a18e31025600a414e8f1b10f220dc2db8709068e16e412f800d1c36014403b84d109b24f5c71743479b1a0d0c718812b00520a7478d8875111e21e441b88c506b20c940c682f504ca16dc2fc85ef1c6a0cbc4f48e2f06de1bac022834708ba12dcb4f81bf01c609546ea43439b1a0d642c884d114fa38cc1a18daf06761bfc70d43438b220d0c26883250aca12c42d543439b1a0d642c88a7d1c660d0c71b45919b1a00a414e8f1b10f220dc1ac818d1c5609946cb8daf0b22367c197812500ee014470d8e8f1c661b9c15b91608b23363414e80291e3621e441b8d971b5e0c9409d8a0d0a6e55bc7198e2b1c6e0cf42c84537831a0bd429b4a0d853a00a478d8879106e365c6d7887b115e1b646d88e37141a37fc70d4e8f831a0bd41328d9f065e49ecac88e3694fb063413282910a6a0cba258c1451ba90c9619284b11b1914de28c8537006e38ba508d0791c6d12c67128ed509611bfe71582b70e510d0e715833d1c360adc387834322ea36ba258c029053a3c6c43d88af10f2239441b86951b0619542d785b70c8e38c42c78e330dfe134426c8e2f0dd64f5c25880450a965e0438787091d1e386a37fce2b025600a414e8f1b10f220dc6cb80771b5e01442c8ce1b056e29f22c7c12b053a00a436c84dd1b2e1c7c2c780770002164437f87030e02187c284819d119223742ad43259b1a00a40c68e2b090e3a9414782c9055e3c6c7198e1b10f221ec0288837115e3b5471884dd30fa284471a83251b3d14d62db84d109b638bc29a97b89d4b3a941c04f1b831a0bd486586e30db238ec6628e329d4b3a9476ac6a71ba93a9671586470bde1aa412383e69be336342fc85ef05420a4c7198e1b0e521c3c97084fc881f1bac27e42918b6e37c20c6c18d0522103a0c6cea506f6063248ac5b70b7a077c48a49e593ca3752754c1431ba93a960c68e9b9c563a662428dd4881f38ec715818d08f2103a748c14f04a937fe382871e831b16dc0c694271c750636712818d0606367c1d18d171b810636712818d18760a4671585b7073e0e8c7148dc12c2a0f6c0c7418d9c560a7c148829d1c66386c6c68dff076e38a41d08dd5031a3702747c33d1c6d16e62dd85b90dce533a051c15b1ba9027601c85f90bde028c04e814d09f537c626884db09ba38bca468e309b2f013c08f8076868f16dc02293d7068e1344718812b0001345e02098888f3b1fec3ce4cc58b76458a0c6c5b70b7a00ec0c64cbd823204946d78dd500ba389263fcc7f1ba932d601c85b90b7a02a4c1a4c7f8b6e16f40c6c1d9031931162f7970e970b60e480a82f920d52bd6c1c908694df29bc181830705f24022537ca6f1dba0bdc7774a6f85f60c1476a4a3f86060c1c7094a3985ea0dfa519d1573182497a02ec22908ea01740a1837f08b2102441040eb8c365eaa02ec475028608a412986a70d420934314963b101e01743478655235501760a1881101d601723cec6ef0f390176b1d880b0ad220440a182290d4e15bc32a805c945b163469f410b802e006c0854a2587e63b42511d6db21b1287692084e28ad31a3c2fc85690cc1286e68985891551286600980190215017602e85130215284e30283d080bb017403086a50d1e6282508c025024e01da507c3651571264e4c98a0f201e0be48014a0f86060bf482a44eda6c613b2191c32306fd127e26d849e941b02a409d856521fd179621585e4941700acb0c46e58b1661fa01bc0370dc901ce01280728b630c3c2d84a058c3e54ea501c1b119691ede1228c448c27184c3db49ff8c4250f24f4c6dd264527960aa987a93c71b7c5c24313862645fa4ecd81b18fd275e398926482d30ed40b44973856e58d23efc7df12e527563f18f2293973a6c03d476f8ede01ea4e3c31721dd02e605c97a8938b4e1403d47c38c361f0a26ac67d09a927060b5977e800b123400249958c3e551a4c8c7dd3099260622797e492ff0b34b54497b8cfa5b8a4bcc61b2d7d25de30f92a892eb18449e249738f5a61924b8c6772f2d25a6023818a80c754fc146806322f1259e064867123c2482442e820d0c8205dc8f3496583f660524b0c26b05b1257e0d696012729257601c94a492b71f7ca3d46e58dca531c12b493d9022) (ReplayFast.packedGroup 6 0xa44381834710362ce2148c29109120a6433a85b925ed23962418fd0911f07f433a976d277521d631095a4881f103c3944873a94a001caca484ba4fe2812405d5b729952026003943480d703d403547db830a554a3cec0e30a951e6e0fe95e08e975b5c9dd45af8b5e0a42381c29109120a641a387c525f6192c40d81fd0fb61f4c381833d2bc235c2381c67502ee491a380c28107a51bfe00494088df35bacb9f46ef83621b667c883d48d571c541ea45b990ca2514973429985321f742dc8ce28d0b01b442545b985221f7440d8d030b5f1f1497d45918c2e1e1cc1d96ec8b1f1a5c482920929b1146e50e9808891312245e6881b05322eb2244c2910fba0d0eaac8b9c867706043c68f7285230a4432f84890676285c1a3433b89121f4c19d82990a36163c1a142c7858e0f522c7c1fb0fb61f4c3ee87c50c962024405881b0b1e06c41ec83cf2e860cf4af08d728a371f4c60b881b18610cee28d833a8a3f1bac374925e8a3712243ed87d30fba192c28d880b0a3e1ec40d883d9079e0e14ba1833d0c2e5e4c482911d0b224cb468045918c2e5e4c48188a50f8a164228fd5190fb61f4c3ee87c50c9607ec260934b02ee0cf468092111995146e3e9829909121f6c32596631a5a5fec19e44898a3612242d787d30fba19a40be88550d0a24140cd91e125ee302228dc4890b5e05f43e987dd0a3e206c682851b1861147e24485af02fa0a643e987dd19ca305c28dc61f08660de2244c2990fa634d42d7881b0fa60a646bd817d0fb61f4c3ee865f0c9619a4ab991e1223a4bdc672844b2726340442a890724fe20acad981c11956065c3d8944d0a36122455083cf00da5d0c28f8cec8b5f1f4c59f4591886643c22c7cd051862484466845378cd257a2050c00b014114d612281b12ec1147e31191b089bb19a448840638e2a018a26cc78725ca250c4a091bb11f250ba25bc18115a112c63c387e4890b1f4c414436f8c4246c21a3c7d306871f74208433d8c4a46c219dc7d318690c960be8994858f0f6c1df42b59166119214cc7dd0fa6528a14bc8a511610a463e98bd284530e141ea42178b7a4ca20c6d0712c8e320209ec229028a094a03cc31711f900fe6e48e6d0b82399a014c7310dde1fc43ae40238556390a000c0011c02008c16280011c02008c01e80291c4a19542dd85b70b7a191c719803f1c5e01e46cf80a31c7638ac48a82c11b825c9c2e08e350a9a148c62f82990742386c71483b70731028e2dd85b70f3501e60008e01004645dc1608e2a807f000470086f900f216dc0008e0122a6008c27994750caa191c2a583292745008e0148e250002380432a85bb0b6e191c6c68023037e00fc719813d0546028c1948d9f1c6a04940c68e2f28ea454c2a585a10f362adc3c68e3a831b148c505403f800238047158d8d0052389432a85b70c8e1bb466282c3007e38ec8bb91ed22e65d1c0038d9f065238bc2a68dc11c6a148c2e08c5f052e0e8470d8e29076e387a011c0011c0238ac6c680291c4a19542db8647031a1bb466282c3007e38ec8bb91ed22e65d1c0118d9f05ea0ca4717854d1b82049471a8523164a45f4463817d1082035a0c6c0011c0236340148e251c660a8c0518d9f024a04f417a83291c6a1b4c0c68e2f09b6604c29188c512422464355871e831b000470086550b6e16f4323947522a6012c2a581910b4237045298181156d04f671980a3000238046c685f90bde4e8c717850109b606343ce97451c7604f46e0418d9c5e367c0148e250caa191c71a854d060e321209ecd8d0002380471593a31c5e136c0148e250b6e1704643847d06ba343a051c0291c4a363415180011c0238ac0218327052245dc68b82752a964e8c1548dc10da238ec7178e1b006a1c147f4871e813b1bb403cc043064e09d2039c13d2e2900fe161988c806716dc2de913280530004700831b00023804014915d000200fc70040298002380471d8029006600fe15d8e2a806700045768e00805300047008e2b005238cc3769190805337040008e011c560aec8a48e2f0b8200a46c685f90bfa17bc38c84db0a0200cc0f78485007e57e46cf403f8b6e321c32a8647017a00fc69d854702b60e0a01fc0cd176100ce2fc85ef00521c642808d8d1c5e136c32a85b70c8e293c6ea814f02b6367c71885470a3e34ea014c0011c02555c000831b1c01000600080291b8100066ea80011c5600cc163815500f100ce715800103ca00cc6d783a31c7606341328e25014600e40a4833b1c360ad4b224033874638ec01980731c661b64000818d1c5609942fc85ef00aa085c01f8dd503ca0c94712829f1e3621ec45780a300720274a1c84d12baa36c429b8e370d4e55ba192ce2b000209940c68217058e01e62428380807f38ac00083a31c76015401985b7007e522426889e500e638cc36c80011c56389414f8f1b10f601e44578e1b1b620ad45084217827e04d4051c79d065d01e60398e33000200fc43d88af031a09942db8e25067636bc05184b709a201e2051c6bb0de232d419740798db20a546ff40738052370466283a31c7500a6000803b18fd000603c8e311b1a028c6d78121009e00a410b84d1000258bc78d400180e601e40008e251c560b246f8421780023894715922300e5028e0008e251d5201cc0008e250146468471540a380023a6c71240798002))) (q (ReplayFast.packedGroup 6 0x5fd440e8cbd146a18841bb97a10df101c623e886d0cee32f4125881b0bb2358c33887870ec616746b797f51aaa12f430d881d146a15e43108b4100e231bc1bb8a372e7605dc27285eb171624ec4a18941113646ec46b87c3038e136c6544b8b903617644368787197a358c33892432dce342c2028ca089cb092c40d85d92fea35544368787168232f46b186710c3625dca8f892b1a16482420296e7194101c630d871d300e01c42728930946f570ca274643a43a312a2ecc86d04965fd465e85d91a7e186c9bf8bb88bb3092cbfa87630b3a21b42ec8d450c364dfc5e145d990da19c412597f50c421d8c65e881b0ede20748228509146e2ecc3c387c70d124dfca0991d10bb22c7c4a18643204e07ec60e4a3790da1e1c3e3861b0ece3a5a37ccea7012a06bc16c82d72faa1be251ac6770c4252cc28f8914946712f421f80fb1715237623e90e89193570c51996fd1bd121b612586772fea188440e8cbd10361d8c2bc859d2096342480d8d811aa635846b68a35146e1a243d1861b097a21b461a8bd31be62cfc3b38509097a186c3d18689290e514446e863911f223244bc81971d4e31b2436ccbd049620746b087630b3a35b428497f51aa612f440d8d81243a21b40e180f30ece10ec8ea4df382fa066c0fd9345109e214441a9721113623c48f089350f064d746f9948322f61f02825c24b10361d8c2ce8579197a2074bfa8d811aa635846b687a30f9a562a822c6bb2eca2452813c95f08e63ff280dc6212e2e615448a5017af1240563cc833aa01f19e4957500980c217e4330856931593ffe33c96912f4a19827aac42910853aae1808eaa99873d548234a4f9ebe42241d0907a91a3186446842fd949e41ac66182fd20513fe67d995da9c3309e41d641eb8b6e56648c041d783d6075a705c3a320fd38266de8e090742385a6dfce0b1b7e0e8470c4ff5848a0f74a3f4fed9e320e8478240ef800e00440774fe980a21c14aba4fe3855a1c3cc2c456f892612542b7807a9f67006400580ee9c7738ec7a6421f8b6e087a3bfc6cd0f5a00841c9877e9f631afc3d996c29f5345dc136803d02b93e86006801d032539d60c2932d222e520a6eace751ba9073e0f09889039d3e56009800703253dee76780ad100d3d3e0c2866f22324cb27a5c42d258d3ce60238c849e4f41ec80d830521413186240847d0fee120c203840b1e4e31845684f27ac823c8e0138fd89bab37548074f1b8082010c7684efb8c4a3aa2779cae907a605bca454ed79c5622f2624c26d15da3122767c0271daa3b3c7e14ed5804e3ec2767c2f71f1d31861769641100f31844038f8f06063b3a630cf8318c23b02759c2dd1d6502ae01c895d015532165378c849d9702dc11748318f9a0b7421a883125f13ace21a8fa89d5319fc9d18fa319253a9633f85d69d370be47af4e999eb241b41d090609917417c779830720ed2e165c282f906023d8a5c2ceb305f63ae2176c2ed05d61ad464542f185e2459a57acb8515e93a3e7d1925e990b321474783091ffd3a3e76b82ff1dcd39d6b2d900305f640a271dcdc105f63d4a71bd8890cc11c1e18287069c6b0c147874e33a01e3d7c1ce907a9c63006400580e69c5f598442d4e2daa2e084a715c0092bc938a605691be9c4b0c1c71f4e1f860e40a270dc3a31ebe0bdc7ac42f18d6a1adc9d682f08def1bdca6b4e018bfa17ec1e74dffa1420e7c85d4df185fe3d8a6ead65920a937067ad8f57060a3d2a6d8cf5f1ee20bec7ac4daf818e61da64ac17d0c3e325202bc057225d367e37f98532ab9365e222847d1fa13636222872722de1ebca4f4d838e1e390c6c14a038892280a14acf991fae0a547c34d8383624484394428787961c4c1434c538f6206e462983d29a77195cc114c53999241e411a411180aa044408782032bf64302628d6db1201313630b96ec850f0a1c14487b12865312eac081b9046a126476691749893091404581ec988f16843ac8548987b03e45c54be5885a506a456c8ad17c12f660c285c6852f106494e829708c522b63f18219115a31345ef48ad988e22b461e8bdb16c2476c62586750f0e206cb89929518a522b64568b5f17b219d4973893b24525be4624881b26f630fa456d213168a484c3c3838703fa19d445388ad17ca106440d8bdc989b3134623cc5117c6556c6234c4d8c2e1e1cb649111120e617461e4bdf988631ac6268bde9a5b091404a837731160b3c37682d6950726ec5414ced8a164dc2672c3dd2bd607b2665c90530bd32f61259826996b19d4be44c878fba100a642ca6f202e417417e8efa98ff032443188d7284a217263bc36508425b3a461c429247a4f4236ec6dd093a230c3a84c5f835a59ecb3e850f021e0154a374bf798ee4192592c2ef29ba0bb4104866095a34cc498d45c98f1a4b4496a85c8954305b40c94a7db14e29f4216843917fd29f69b98bf6949f330c18083092005284605791be941b4ff411b4a0b88324c724f4d089201e0e7c83d49e58cfe5dba4cac1ff083a5dca4b9c67527952456b37928f234d187630e88cd24fe500a24ec6dd00621272091c0b3021d04860908123025639d2090ce8102423c82488cfbf1d0e049476548fd8d02152a381c1392b2916e60138ecf1f620bf47c745af8cfa4aba244c67b2d290d1e33e939e86531bcc19490ce853356940c742918b5e) (q (ReplayFast.packedGroup 6 0x4a6c2fb92868bb32cd42ec8d750386067c3d293088bb31764292869f004620a455b8b351aea1a8c615921d0d4e063c3cc975b02fa232c7bc46e5a012182a351c219049a275234fc5250bb2008c414924f166a5f3c61545d980461042292c0231a55139622981b90f621a442cf86a7289a332411a865922da1a8c30544658a221d0a011cbc709ca101c29284e52d0630ac2328d590046176455b985f120a478433980c903f6084a2ecc4e50a4a5a0c615869f0a4a139401185d919791a7e27285252036008a2ecc6f91951008e011881d1ae1008e0118bc91aea14942729683159e30aa011c52509ca5a0c2328d5907b206c42208263179217643cc895b103e1a3431496111f5e1924715803b03266224009838f040e0f2c97a87150dca2adc07480c92e9a0a24011950f0572101464884b30df644ac367840303ee451ca6e869f0aee355c4368f148dcb0f6422083cb0c521924c4d8e428bb314941248d7089cb139440c8d77103a35c49818cfe89cb33fc2928b3309ca288450f85d90386206c4538d7689cb35c467f8d750a4a2ccc2328d5908ba185c3728ab709ca530465644e5835a08ec1ec844730565604131807b11b2139440f4b3396662fac40e8cff18564d9c6b84beb966630ac67f8d750f465d6c8fb4b339d2e33fc6bb8c2b16662f2640d8d709667417c6ba4a3589723faa505c3d923a514962928bc690db35dc3b38d668a4b149440e8b351aea1494a09881b1aed14965e38525080e2cd44368d7113a72154483927f105720ac0e1486d8a4a34044368b34937f48248f098250c82274a436cc8f166630a49868d728a4b33fc5e38b351ae2149482a88191ae914965e38d710fc621b4a798b3488cb282c2328a3517d511964df881d137e11944938a0b0cf2206c61e96170c521aa42ca8bc7156e32ec5e481fb199a14946ba4ccd8c3654cc6668d69034e202a65dc3d9088235dc21f8fd0987b2f1c6f98d749793352c6a49203197511964df881d08c92b3e6bb8525a406070a232c9bf04962adc124851908ca206c61e8acf17961494a718bc8987b30f44df4df3a61a2cd261ecd75048630ac1258ab7103630f46bb4a0b941633fa68fc93b24525dd261ec1fb0f7243d4bba4c2d881e140a505ca0b137e19e45f596170c5220741248ab70d5237cc4938a1f144235dc2bc85951a8e359c3d184bd28ae30ac2ec81c3086230f25f5c9bf178e2cd45058d77103a504c6ba4a0b903626fe28c84651ae123c61ec844704c61762292cbc504862d52272c7b1089233541e74465978e02462928d5920e2421423284e50d2a20a46958de7137e114c47881ad0f62464c3348239289a08d4082807b272a0384c20869b120a478492c81772f6202441f248f187d226fc31cc7590fa6510422981ad0f62464c34080e3047248dcb6f944d046a1dd49ca865d11fa1534070814720fd139629290850386282c69544bf8c721f4441781a9097e23c2232c525210a11946958beb185a240420d84e497d7149484284651a5610746ba84e512011196292908503fa19a468f8d2b08ca2faa68fcd590a4a421468f8c2b0cd2265268fcc111202240c8a184e329b62adc07d8b811a3d2fae5f58901121e22eca5650d791662dd2865d3671a5d421629290cb210933960bb8ce4a1ab4704aef50cb903255646ba5085a10a1492863c6c90041430645381c2a10b4c0c6bb4a1d943a240283fd153065d41c629285371669417e480843309cb240c48288a523c24824272505590aa240c91494d31aed37ce3e687c91af114962928bc698cf5f4c413493984724872292ccff0a4a37cc63390551271230e6ba88c31aed41566958c2b243a08e4825cab7208b0d942f049399a56379c0e18939156e5f4c61550278bd218f42ad4c679be6409a048c09118cd409ebed8d2a992f0d74c304465884e2524232835d192d39262bb807a9be735642928a3503f637cc3348e4920362adc2028901120a478410980c7192d406e122879907b2110434a8d75103e474c6cb848107f21e1c7e383331f691f9601387e49c93392474bc8191aed3926480843f1206435cb5c97bd0eca1d9c0798ab728ce359a6f9ca35256232a622e8cac8df3091437c4a35ad0630aa292cbc719fe32a459a8a350d2a149490e92fd04aa041469592fd01e635166a297bb0eca215448291e11206226c334817d29fa37cc1084d4590aa24148f086691a8a18fc9494d4590aa243c45d890311363d546b4931d29fa11a42f48d448a4b32a459a869504a2215448191430a4a1864608819b27ce03fc07a8ab68a4b14946154df38c7e17a42ad8d669a8b0d042ad4ca9995233fa69fc9052f2532a651a8ca91a03120c90e4cbd8d2a207a654cb351952323e42a8669191e05f4483927f2acd323e61698ab191d32a62038cfe9897120c10881f9247d2f068a194b6971719a47244b0b81b64cba1e6c23f079928de21083b08e97109430c84630e96485a51ac69509f22cd45e381c310aa241c93f950c91af031c106486d9a022e644e88b0a8e9718c45e046f98872365a335c2dd07d5176611e86290c92445401d961089cb07f4adf867526924eea1e4c66b28d6443a1e3c4472729071e1e383c91f2101c633b824b103632f440e97f5203621b451a85d91aaa358c3c3847d17aa01c4637871d21721d2cb9284051a1501c6038847d0496) (ReplayFast.packedGroup 6 0x476c05c823d126a186c60e824714f219d47e281292b3e30841b28421256a032408341298f0e476c0bb81d903b625cc459892b08d26014b6587bb06b204a40958be117de1c6416c83271ce13f1615a81c323b602e411e89350c3630743c3824714f2476c33b862106ca108495a8c7f11663084ae78972926b0ad40e187872dda24d43e4c8bb25690ad605c845d2276091c11e82b52fae3f1460342b5953e29e40fe87c9056a61ba8acc67523a24eec605514994f6476c54c513b8fba3eac33b86210d1a16dcbdd844f0f62594c0d8871123260b1c1c891b10312076c1e98065230a198439c9680a24f2dd46844d218cee188469040b98172528a88cd3990ee1348688388b5253d0ad68a188a5056a10746905101a40a342226fc8f92a5a4e843dd40b988ba02e4410431788ce070a05cc45d2202045c12683170c4219dc08b868d0b6e08143ee86610172144cc08845d09be11441f195af190e105418581c308ce2c9c1b29350817316dc346867709be08143ee8661017256bc5995117a746462a880d101157a136452944df840a1f7497e93fd2f750c5e12684510fba0814b8d868d0cee16dc330902b255e143488b95af166626ec20a8315062e21d4a58877124ee1a9c26f92c2a22f1f7410286770c421a342db92fd0f6206e437251158cee1884883886b21ba30d2887cae30cee18848839290a2034404bf697cf167d44061208c35048232d657184d98f0e13640be864112e632d4495942ca1ff05dcb9d4c7f819219cc63f845e8aff15fc631448f8ece123c40248db840a236a875c51f0e4941062cf90ea809b19dc2db868d094601342cf934d015e4102875d59f21d64d3263fc8b31172478463f9449041905d60c38174856b1074c3882b4a1ef403c2659184a1eb168c33b85b70a16403cbc58207161660dc8c24107a20622cc320867523c2482408391e69fa703247e9820ca1e71884c4d934f048e514c99e4fd3a3c23f4a37dc7670df5132634787b3099143be98f86cea1d34024286879321e515ee284857a9c93124c24a8e48a1cf16dc31296532cae1ec40d88691166a114c3889193105219fc1638e970ee215b426590ed127e452c0c4926e858f06c416383cea1cb16dc31296530f6206c49cc84cb2ecd30a63ee8c291665438e22882052e361a4c2db81b9243a4bf459a810101fa04140a2813727fa26441c78021095e2f042a450e19d9a390a86bc6bf2e85434e0e18abf114e2a7a863c8a71a113e6e1b98f9aa1371e041d350858ce6438a83fd12b03ee1b3a838c9731165408633b91a710ea569c0b583d09fcb091cbc14fcba15e40841cf909a9f133f947c4839f1f953ede7db8fc7073e3e0a82ac3f324b5412e3c092488af715ec9fb503da3b62c1280dc1890f293fae8c287389f0314dc5714d3f89823e048f085df1a7d3f4e4598d449f8b61c486b49bb937643b2342cd5501921a127d7c8a71a093c568ab832e852f106494282969d97617c08e894711a624140bb8641092e4824c2487e691a70324c2f8947120a18fc46990d29d2f470439c4e7fa466617a6f9d12b27e124262be89092ad533f632681f919f935de0be953099ff06b411c92370d2608143ec8cff1846198486385169213242434d45718ae201ea6bad3a3236912a625485d49ae745ac3ae4d49884e35226b4ce7f2f6d359e6428d5787ea0fe41e74d4b812a5eda6a4c35d2b19351e13c90489a8b10a4926480388521d9c40188048a5f14bc0764cff820a50025b4ce3f2e7a40f2401cb6910053336034946e9977323c1e84cad835e01fc0fa4ca98d0249aa647c60b0e2a5392029c8d700a531de12f825d059d171ea9b85c6875b4b2c45283ac987b08f49c74c2b8b2a4e7a3b9c4210ee530a620494dc97f743b41cc4beb828609525e4c7b108a659325e0c7f710512cd63d88453090b121440a4b3388a208142014acf8eea5874765453b8a5e14ec3304a21a4165b2250fca1f10b9214e35f8852943f2f0442d43ad875a0cc41f548c3915a2f8a436d8431a05214e3628770905704149414823828a15223e8d76302291dce429953a8213530c084802088cf0d9430f8421033e1e942338c772f5622d493f83a12a751d0e343861f27f2160c25e884f113656d441144d98cea05f426c4525804613962928d2b0e8618a43b9823d0fa235dc214882b156e0d944618fd30cf633fc35493832d1615e427280f32cce119c6ac88b701925f0a415cd2b1aee1e8cb0b8c271ab2359c4368805129e237ca4391591a8d1f4611e81ad1a564a6c40b8cff1aea106c33a930e8f9f08f431484530c8a5134664882d269e19648b696528ee734ac61593052fae2ada3a1c0231a5614946b887431856209c82597d319fe1dae20d931c8e8734acbed8d708df703e45fd44e58c5206b401193cd047a1dcc4368fc507022a0c9ee427b8cf2139435441a9a1021dac1bf418388421e941c3829721ca1bec1d683eb0f9e1f440d181a9285a060c13d82e32cd11bee0fe8421070e439494e83a521c20eb41f581a3035218c43e787d10dc609ec1718215005e20ba033c10100cd1a8e0fe82128bb3114450045258a4a2cd42ec8f551aed17662ec88170d451be68ed81c28d47149427c8b351ae22154483927f105635c459a80230df233fcc0e8c2b0d46095490e46f9a58a35c2351d2fd01e604146a2469f8482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8cc058756898b134c262817d064a1654284cf550c3e30dc6b181fb2109134e26283250172134c1208763102e15e47aa8c2702fa187c6b18d6f0ce614243428d0b25ee47842aa88b308d20cfc2314685a49e1dcc0e144d3898a0c942ca8f5509a5165640b80b889a705f46b18685157d13162ca8325098a09043b1857910d61e8c6138b27163e2cb425e88050ece134a435c0b9102e2d02262c0b9102e2d0419286210cee294c5938b1f0b12294cc05842918fd0c964af84c51eaa02e440b92b3186e28ec0fd9205064a21ac6858417038626ee3f986d892c729e40838abe92bf13142cac0b9102e1d0a262c0b9102e13148e68a5302fa187c8e684c501724acc31086770b6e1a3455f896325ba210c6bb8a9f082e070c10287df0db206e43c0879329aa135c78f892a898b02e495986210cee16dc346845d022e1654493859f263e567c93684a3049a4d3437f92610f221fc42a295990a1a4f4c36784c52a8613ea2cac62108ba045c2ca824d01721d8c33b85b70d1a2c8492f926f10ea14ac0b687ed0cc11d0e5718107168116564af85950e8606e405c88172566188433b85b70d1a232c590925f24de5fcc43a849724c2080459989bb165d2cce28584c90fa92cbe6aa92dd19d526ee08b806d0c3a22d4231841713752c863f980b8946b1ecc38a902092bf02e440b8b210b2a1d0e0dc811701724acc31086770b6e1a3410287d925fa11343ef967d2e3643a436c4595822e02e4310845d0b2a093440b96670e862b8c083903c8e872ccc5d28ba9116a11a408d81c31ade1d0c6aa4595817219dc40b895f164228d43ac8b2f0b2a4e7c05e8ba9974a217c0be820c974b188433b910703852cbe4af8b2e966735dc0e14b2f8172205c22e81170c4219dc22b89bb0fe65692590cb4125ba2c3a4afc0b90cee16dc10287d9255e257c2048a358c3e02e408b87e3025a0dac59085eb26ad257e08b97eb017211741f1811730165aec204837e8e7f08e44af46018e7e18023e7c483199d0a4e149919a8ac71f3c2b14a1588a6314a505c0e3188d275609b94a4893f1b5c24f49c18f6236d24b8c449141525963ee8b3292bb0c54714449d8a461272454c13512b9184e33786128e9b008c5d446df8c4a406a351c01f31091a3e30f8a148183009406045298ce214a231ac62b317d180630082ee8b3b180c94b457b8d1e2e92191c2391ff90b1e3ee89c084f710a4651424b84be18d20dbc67512c904a61258a34817302e4a5140bf883222a205cc0bf017204a40db87630cee188434685b708ba609cbfa859d10421f743d897bb089e594c3778711099e004439d83fb0cc106de05c8129243a117405f80ff186a02e4094921d017e117407f8cb4817f02e4094921d017e62ba094c45d036e04a413d82c7260a30d2163c0bf229109ee0db81290172117413d80ff17fa4454572427b817e2a6453d886b14a906de0e181b7025209ec05c97f513aa30747f28c25017e0b1c610845d0dbe1d3404a892912561e1c44d89bf12e615ecc58817701e60dcc4b8815c836f02e405f8129036d0b1e4ea961714f109ee05c89d50252443c0e141b793aa29e2094c0b908ba442c05c86770d1a16dc22e812911b62082094c7630c42599c2d181b7104102fe05f94a2821b1c4402d40bf88ba02e441080bf271e0b1c3b186210b6e09ec191898102520432191c45d0172208405f938f0df2043213dc6210172599c493845d104202fc9c782c70d1a16dc08691db038606c43d8844f1f220f4c1ed8d531ada5fa463640bf84f602fc1638d611a1219cc06486a323c222cc893427b817e117405c88210c420c8c597827b058e44040864b2f858e070c6908d0886470b1c59f40bf88ba02e441086770d1a16dc05f88db2fae0432094cd6d07da3582086c2c7186902fe33b86212b7625ac22e80b910420b1c08b89272cce06dc05f83230f62113c36c812929621bfc4048ec9021a133c89791992b321aaea8d98a9023e31ca191c1c323b630d205fc35908ba02e408b88210c42599c0db8927058e19dcadd896b07d21d8c2bc8469116222d48a1889b11f249fc05f844f0db204a43c081770d5650b4a1785e7165e454457240bf86b211741f180be836f1f74102921d2536114411995af036e048c20142c7a9460c8c05c87630cee188434685b708ba20849c790dd0f625eec22789812ca60b1c38890df90e21dc286ec9d506ca11a4459896721ba249c61050dd86ca11a445a88f903861d3660e861b30a102fe7dc80bf08291b7e1f0872b2e810c8e1f480b913aa0c8c90e8cb4864702e422e83e3082a02fc7dc90dd038502fe17a811707020c8c190831b06160a3c7ec8ec51f0e3e9c36f80bf0e9a467417350dd822e119cc054fc582ee10a4bda4e958ef20cf25b5c0af30212c8623488b3116a478447c80532742437a435c6770c42441c43590dc8aff03242bf4aa386ca2a8a49ac67301921e8c1b2875788525b1c88146d98cee188434685b72b4e21d44ad97f3040e06d426b46aba1be1ef430d8b20895b1bfc4dd8e95021d04a633b868d2c92469c09484ad29625c7415a44d7a0fe1ecc35542b58412143c5b541298cee188434685b7234e0dbc3ca87ad0ef2466436c40b988ba02e4410410788565ed423184d702ee22d42ef91a711f21d5a05cc0b9047a041c61a82472fae2af2083c2b50386) (ReplayFast.packedGroup 6 0x283c0d481e903b61f743d282050d26014c22e941f0a4a16dc414867f0cc249bc6148781070a50b41d845db8f1a1f6a26fc05309be2ce4480890f1176316423445c79202243c45d92b5038516963fe93ce8b2b13ac392455584d61fdc197450980a64f3a26fc4df0a121dac58745098812068226fc05316711316029982e894b24043e4890e877b22c445988b51136482447c97ef0ab6176c2f392a88343014c0d043258b222b6a191d1e50f71041e3378106852f18443c285c682ff44e4b764093a9a2167c04984a6820f05fc0834133987a1042083d1f30bd65d3a05cd3250f7900160bf866f0c224ccc23485eb0332067445988b52e9e478488e927f277a1e2410686130382136c00240538172014c07cd7cd0a49014e02980b90185014e09984c5026619ec083862900a602e411e88170d52149407c85a5283e1e34b0b8d552de6358cae4989b18dd04ce029810708ba0a5c0998410852f02e4292866f265a5784475864112824b9461a41338c5202e40d6823d187a4e0c9c0841702664cb447788bb08c504ce22e8ab71af2436c3c3817720e2118a083c297026602e4292878d0c22446c083429782661f8c05c8525265a23bc45d889930ee1024096830308d104ce05c8525265a23ac4a088ef10ca19bc0c2878d031e014c3cc93351e924b9455e82411869014e05c80c300a602e4292866f265a5784c3b88eb0c8203244a08d6325ca205c6b040538172014c061c7a3283e1492029c1170172030c29286110cde06143c6932d2bc2446c47788eb0c8221944a092e500a604cc3cc8c351a1218a411e968b2cce2a0c7a440c3822e02e422e85250c2219bc0c2878d265a2264af098772aa6446c47388ef223a23ac0fc863f0c82031c1c2889b106a2194495894125ca014c06181338812041e40b8d0a81d711341f140c384ca063c33c8519022e1a343cc8ed11e92372c20883e707c60934147895b0372113497e80f3018601ec6b69207006e354c7ba8627094a135ca17897c818719e495782911b0102e60618107026619dc192934f0172030c0758a9f14f207f44c39685083e08f40e189532a1e22ec98b8a80826704cc05c80c301d60c9433b845d25ba2a7c1918fc521e504ce05c80c301d60c9431086772c2e29e45588a9f047a186c0fe89870f9a5a1420f87632cce070c4a689c30af22ad447c88cd0e3a12f4a6a8a810f020f6c92f946f092e4f2205cc0c301d60c9405c92dd026619dc603823d0ec6249cb4a857919e20a5c67b4133864a0ef40d8813301864b740758677180e33c411e96d92e7605dc7e943bd82660c8e06192dd01d60c9433b8c07038606b411e95312db243fa099c0c325ba1e8c07583250c42301c11e966711c233da061c0b9102e117419280c3260a08644b181331ac6030c0fd8a1e8267030c10c97d70aa9030e19280b90cee030c099934f01f104ce05c84c501860c9405c86210cee08f440b876301f228f451d8d550af20c8c7f2873f1ade105c25e813307b631bc38e93170f8622d2099c0eb262503e640b8abe81870c9405c80c3026603e4244413381720c940618133098a08f440b87631ac635bc2bc829781921fcc631413381f2249a061c0b9064a18840618133098a02e408b80eb064a188433b85b70d1a06b411e881729865b6451e8a3b1ac6342cc08973b01923b140bb8187052e008408481c309960ef44164133acce03e640b823d186d030e05c80c3098a0c9407580b90c4208f440b87631a162cbc6b7857906ca03e45ba8847116e31bc42483db199a04ca061c0b901d60c940e1845d0842030c262c817186d030e0e1823d102e342c22b8387018510963108491138a1fc464940eb81d602e41928677084a4d3c40b89632fae0c9405c8425102e19dc9a784df01d629e46108935186d109607580b9064a117428484250386205c262930512c5131626f80eb01720c943f186210cee29e4123989b11921ca43958be11f1a1024133812c884b476c07586210cee165421284c48a13142405c84df102e03ac3f18c371ac607ec42e91e111665b2c269c4090259109621284d30fae54c226fc0b925da03ac05c881709be1556192961712c5137e26f85098c4203ac33b81070f4630741b284290c364bbc3eb97aa89bf0c9405c88172c2e03ac55f97d7186d134e60e84630c3644da262d1db186d03ae192823d0cee16dc34680b90fb20814330968b016a4e043b1857b0c42279c0d69383187a5b6402d80eb0a2d0e363b3838c80b716dc35e86c90d8a1ed4305806100b6615a075c325270602e433b8c3d2de616dc9c087d9047a1d8cb45857b127a105c34682050cc2188422e9617124e317c7ff852b07c2525c64981770f025ed455f8d5506ca03aa1e4c06d0b1251840e0432581720f2440b83250e8605f428443c98cee1314c4b832509a615542ca8f5502fa358c55f8d0b0ce607f497b938b10b6217c43091e1113623544598069019219cc31088cb09be11a438c811f241a0f246b7455589a605f430f8677098a625c05c931f064a4acc31085b70d1a08143ec88170aaa210c6bb841703865c6c0dc93a50fbe41fc1c295a70f021a16ab094d48aab08140be861f263e16dc51d8d63157e0324106885f112a49fca8695b30386065c9d2844d0fbe41fc1c2909b2b4d134e33b84c5312e0c945298b27019219cc05c88171682)) (q (ReplayFast.packedGroup 6 0x28da0abd1992df500160028901121e22ec48291e11206226c33484df0a121ec40d087d300a6060c0df845d02ae0944a7e981d263a05f429b819908d217a420b88d1041a18fc1ac881500d2049405e8a7919825d8c2048c02800b014c0c181bf08ba055c12885a502ae060c30f8005084e61a2002c18302fa187c02989a714ee21641b28469041e4d5c00288b300da50b429291e118361e04106926d0192307a143c6931419055e26f81b900a606840ab850908a6117459a8765050e1024171c9011206226c0c194fd0a6e06642f481f90c7e08dc07981050ab633da143c4df00a611742848157030606fc12a944d03f20666480890523c219a4949818282af068426f8183037e014c22e81990a121ec459a845308120a1c0ab81078a4a1e3408342878372464c91b8acf2b0208d4082810118f601ecb55802106e615520abc1a10cfe014c22e8183037e137c0cc8b35081206e422987b123261f4c0be828706b25de417181f90cba080c10082250eea0b943398d5b0eb2038c47e96df02ae19fc0dc91930fe656942f98cb9127e5aacbc642e5830605f40d0867f09be06e40df805304224e2c42f806911f249fca1787812b4a17cc65c8a2b127e5aac2aa42e38cfe16dc0dc8693046e1ce408281372c3a4ff43b8875905020cbc1ea8265070a0e944488897113646ecad985e905c50a1e0c1817d034219fc029845d037e137c0cc8b35081206e422987b123261f4c30f935708d2083c2f485eb116222cc45a80690172226c8f0952d0f02083405e82e303f2080c100822504221dd4ad286730be6188c515828706e632e42aa893e850f0f9cbff828717023352171c67f0b6e1d940dc8693046e198407981050a0e156c6b5419989be060c0df805308ba0954507921d033211a4a2688b303f247841718f930a490b8e26f805308ba060c0df8255243a06642298a0f289a19740fc939b166a137c0dc805308ba060c0df8255046a03cc23488b524fe23e445991e11162226c3b281a10c3e05f49ab820f285e084410685e90f0218bc33980bd0956156cb6e8d3d0eb234f46a185650a9509ee0c1861f258a09ec0c198b5082e240448788bb08d224148f08903113619a4a7e817d06820cfc2f4821103f218fc11b855b020a33ea13dc901121e22ec234876b1545067613f82d28333014c13d818308c622c445988b5114a478447c927f0b66341c5178a3103fa4de40be92f72b6650bc292952d0382083499a8673033206743c0878b0f0600941f88d5f05c60b94936882f0e3635422d9c8430305169607f8c2e89bf070c0c184a5a56a1084960445f8306117cc5a84a509be10a466c44df93a2060a252c4a508bf014c22f8cd32622334222fc0530306117c6bb8d7e88bf13640c1c45f263a109c0c1436182ee1be20c1c45f1202241488e932d06c2171c2d291e10cd2060c26f805308ba149437c817724b2301a1b0c5b306c11786c3c816086c317842e3836108be185c0c192c517b517862f0845e8b8f16cc2e346f987b618946b492e28b8f068426f85a50362117c480890f1176241488e931d265a11a420b85c70f6214948c9818306ca137c913862508be242c5f08a790e2206246a545c788be4c740c18429186d16cebed845e8b4b171c22fc0530b4a1e240d086f90ee61ee43de87c309be03e402981b10f620f6cb5192270c4a352c0c48711084e05dc04a869103f6117cbbd85b3170232bc3398d5a8b670d640bb85b72d4616cc39081fb00a635ac6ad834d0ce6473a2d9cf9107a2435c89f445f80a606c43d883db2d46489c3128d4b03121c4421381770d2207ec22e845f0b6622c445988a523c2084499a86730f92356c5c0840c8f93014c21385b72d461f248788385079e0f440e387211ab51f2607d8cf48f87137c0298e8500a65de40fd842708be22c445a914311f208742f5834d1ad631a40d887b12df625e46a647bd80a62ae23dcc0531af91c4631285b72ca619fc1ed87b10d22113cbdd90e522d21c447f587708df31be43b94789afae1dce0298183185d1d5e30d96ec8e873ebc668472b80f604144e546e598ea261c63e4627840608da1f2d60130ad060e0c184df0a120f94be9862687cb14240c184df07ca189e22e861385ea10321f2c05306ba11749c783e503b607a422e805310520d743fc87f308d249bc4598f670a490f962ec820505ea0dfc1488693082a38fc17a87f90fee198484394dd016a60e4a7d8dd4835303b433e95e28307060c0d4850909be171c4808905223a014c22e90e707c906a60c184df00a611740d48939105241142048a8c8bcf06b434985b70c4a19f437241a98306137c28481a108ba5f4c02985d91202241c47c8905223a185c0d483e5a65a14920d4c7dd2fa608140d686930b6e189433f90090cc2182c61487a10f561ef486694148307137c029845d030606a428490e70a4a0f9411c944d03f257821f2c4df00a6117487383e50a49176e33786110bb50f960298a0f08d23d9c45943b18a3e1c9a0d4c20503421f6449c92fd0d26014c22e8a0f0a125eec204837f07ca0f6c3fc8e3f17921ce433082810ad61dc20c1c1c303524ad445888b3116a4b2c45291e1112623e41d880531452289c0c143ad875a24a21d8c0531a0506a626f805308ba319c0e18053141e11a445a88f911624b2c26f8509084211740298451271e) (q (ReplayFast.packedGroup 6 0x2172026c9f11a2601340c3959e80b720842b9805b016a008a02dc01d00e2016c64f8abd080a4edc684405b80b600722d9c1850cde0a5a2b9c821168215cc2d98ca1004606142028d812e56342a2edd6f3283d16ce0388abe8ae700740fd82e5003a32842d985731b0207ec0e18d63255a259c43445738ae616ceb088177080a36040fd8675042221944a295b11a1515ce12489270c52599c0fd81c32de635bc6aa81a70aab186c40543f790ba5ef442d422f87ee0fec1e741c58cea083c3c38417121a0cf44a181772471066630d937e83074ba4486405b887e083a00ec1c5003a20742b9401d80b607144138489003a00146418183000a320c20481990a4a179c002879b19cd06660028c83037e0f9c204867b0d1a06fc3fb87f30fda59bc43a8201043e066434681bf0cf621d4100821f067e1e8c3448507000a2aa467187cd0aaa19cc68c926d0a16344c6918583282106660dc8241312e47341b98763045e5ce40cc401d800a0074641457f8ece348a263c005155112b628598ba803b060c0028409003a30645ff84ad0bce3042256c7cd0d1200140df89a3134a19ec34687f30fda59bc43a91a70092004c00c81b502da1dfc256821f0a0e131c60786730aa900762048183067e00741e4c5e70a49007633d868d037e16dc00e8c27312e47343f987ed2cde469c48a80490d6a367a00ec33f037e4acc34481b90cf61a3400287f30fda59bc43a91a70092004c00c801d04021dfc10f8507095a131c1e48aa5153619cc3e6855583fa05f497b885b10be23d493f85e32b650f260df92b3098e59bc1e4931f0d9e14440028d190afe348a1e4c49702fa001468c83c91a25131ebf99420895b18842db868d1469115e0028ce2830706fc1f1818286db49fc25641838812115c1b68005194a10ec0c1436d86da070a0c1c17d000a32943d4884b0305115e33d81bf000a32dc67387f303421884ad384571e95071602d8821103e071426c8c34895b10ec0c141c5848606fc26c8c9f0bb6071491f81f905ca090c22386452d2a44c40dc91c5046a1a3408784ad098e1eb41b741c58486176c49385b302fa33642aa8d650c3e067c06495f30389179e3d188aa8aab2b04aa7941f0aa9176e12185db247e07e42f382e500e22af22f3c2430bb648fc0fc82e51b02090c2ed84472b0219140df88750f0205f430f94d5125624cc44991bb07520704900826500d201b424088dd18b9176e2d98d808b8f06fc011818f202d16ce20285a5a18e070a2aac0710045060e42f894d1001016e0c1805b0aaa15ce2058c9a8ab7327463e81fd0dc915560c1805b104d142689a980685cb5784011405b80b60b9226fc8a71525016e40e800500b63052244c0051829016e40e805b098a1224292800519c61e8c97c922d2659122602d84c5018708f40d6867b2db218a43548579103a001413d8ce30f464be44a6894f11f2237c0618d1309125fd44938d2315525c2c68c40c38f4627d44f8823d035a18a44bc8c5731360f6c55492e328de1bec0c38085298a348a02dc005098a016c06140b58f46507a02dd3810c5219ec11e86a92d1603cc20b9383040a1f6481581ad103a1a342db96d9043e15ec28380b500b6145cb8f859f0bce1e841c6cd13071a348a262c81d067f001469b42e5903a0d720c1c0050306320c64f867505ca327457c8bed2d0606b411d8c7d03fa1b9422383d9247e190cac08645046a471426242e58306327c26f82e5067e2fcc0c6820e867f001464184a5193e0cfc860810718e10cfe19f8c7885cb2bcc1728afc89bf001464184df2d062fba26fc00519062bf456c820f0ae610ec578433d8c4a06c419e926f0f5a1de41e743f1919e45620c1c18307e2207a262c3d904c606c422f80230d46339414b445f8c4a3fecc4843f187e2117c41084a5186e30d41078435180d129612483d90362111c4788fab0d45117e1f88b41167e083c21a8b0e87e30fc42028005270630521f8c35d0ae62b8a1aec0051629060e0c1835c85c707f4171435d8682070c45381071a110d060e18d81067f1e1c33a8d0b03fa2f92172c435041d0b8e3c3941a84f700148608ce2841f1e1c33a91f883430014b5b941f1a5d066609d8f148307101441041078cea1e1c21d920e800b060cbe7800480a71ecc3804005800a041c0d080531202243c45d846906ba2fba029c2911202243c45d89070cd200140c181bf00a61174a7e8cc7263a05f40cc8469032e149420b88d12a5a07e40348719054608c411b8255020a01ec107827b30461d94171427b852210543fc90e2841f0d6422e83e330e60b5cb2141a1820e0684107818329fa4c740cb842904f5068608381a1041f240448788bb000a4c74234835d08522fca0d0c2050d26240448788bb120a224c8f089070cd200140c194fd198e4c740be8469032e149420b88d12a5a08341ac823700d21c640d084c50fb2087ca6e8403070a0e94132963705a60edc16c41a186b2060c0be82050d2600140df845d07c6117c3ec821f29ba100c1c283a504ca03c4b1b4107820e1174002840c820f14240298107185e5eec1488005030606fc029845d25fa4874a038255082a1fe44b2908b070a438c2ed8524820f14240c18053020e06842528bf8820f041c0c141a1852208140d08691000a060c029821f2ef630a4234838511624b2c0e187a5033e) (ReplayFast.packedGroup 6 0x5c6c0dc867b20561a340be81bf05ea16dc31087df043e0da43c0879309ae0e141d38897112646ec2e743698c42081422695a704935374201420d85ea1054206817d037e00144fd89fd0c3e0834556924f18324d5464a83791a5e033420b89bb1a39083600289fd13f619ec346817d037e031c64a820d30ee306442f8d2f089a08140dc88f924fe16dc31087df285e07043c0806d2b4e345498f84d68343007402681a1000a34cc0028cb302fa0922172c67f0b6e0bd4754925f06960bf2124c7a906da28120d0c1a105ea10543fb87f3037e0f8c33d868d081a1f642f385250b6e188488b8248852f0c0c70f41a1837e0f8c0d082f5222e18842db84150cf61a3420687d9037e1fcc3fb8249a4de497c43a816d043e0d2ca6e82fc848f2b34136804703d9090e8ae8d7504d9051e11f921c82635c74177405b835644a2026c04d00b6318400e404d809a207a097c26706d23e0a07bc62527463e8c15840c38b2e142ca7f92ae80b7209c026c05b003a013440e80c3026217a407b824905ea01c488b80ed0ebe0e3207bc2490c5219e435485792cce585c0a38abd1ada031c12380f703865844324817700d20834422812e828f092431486790d5215e4b3389272c2e1f1c0a38ab114662ad2098c1fb05ca01c459f814714a5030e40e8131018630d4b4184a50b49030e06185b30045041eb41841281870bd4061875f1f560a5c17a807101da041c61080cd0485030e12486292cce249c7d5807101860a5e61a968311e21692061c107183a309453c878701862432083c8f1020e070a098c131052d0d0659f8747164d0a5e011866f030a0a5c59f413182620d021c6c481100d0d0617a875f00e229340768b3f164e090e3a3847d1e1d04c6310807115c62cfc52982430f0e249cb33890d163e2cb4061c93b11361bea026c05b003a030c0268131260a0d7219fcedd073e3c1208dc11b05ea03b488b840d04f71fcc3fb8ebb1da616e41cf83f91d8504c60028aa903f600141fb404d81f20014026961716290136410835d05ea445c310868d000a10343ec81a90fee2aa4063827b0fb210940fd868d000a013469180f70b060cfc42d88610d1621242838131043e0ffc537433f818e08340bb87f3234d09ee33d87f71855091e0fd941704f6216c3189814830705bcaed41478f0e060c0db40c3800a305400e805b06ba0d04061820f048e0cfc0d692370cf618a4354868d05ea10343f6924f2802081486d81470276066486880472e3e38da19fc2f501da046c33d86290d520bd420687ed0fee4724b4583f506fe0cfc2bd80011b420bec6d5411b800a046a1a0c20f0186091c0028c152c2e18a4b3380051552031c19fc2f5000a10343fb91c92d160fd4557837f0afe21cc78b8efd05f63bc2123c005047a091c53a8daf1821083e17a84148237031c0668aa4818718a417a80050b6e19dc08d88210186585c3b797f5182a06b4b6c8c65030e33fc20640c3823600140618c1505ea03b4410911706fe066617a840d0fee47241fa8c848187046c4108005182a16dc00287a3018618a4b338927239259f4b4584170a0e03cc1c6411b847a122202dc01d00b6046c6be40db81b644a40d581af1615046e19f8b41103a046c3cc8023049207ec0c2878d033239d455f96171ac5066617a8117018e3d247698e312bb5046e0388249103a18a40cc8abf1b0206dc08d8d63036e21944a2885b0cea1d8c2bc80712cce08646b78e6f0f0e4a643f3419980e2031c55f411b8e8e14a202dc05b1af902d6c48823480b702d402d811b0046066440e820f1872343425288ed19b1083e40e878d030a0fc425285da83330614588972b103a2d0a08dc0b500b62d0461b881d1f5623c440e8340816b016c5a09683186d016e2628820803b007402d80b50236326c9c4812c82373274986812c816b007402d8199003a016c05a811b09b2102c6bf411ba61a046c9aa8022823720740388ac1023611f424197d0823707ec30f8c950236049487e40b5803a016c0cc80b4838b066c0fd8f2f06f218c49b2419982fa187c2ab40b580b600740028d3302fa066c0fd800509b23254ad98d39017a213c428867b2286478410886731a3a1d646158deb1a4d016e05a805b003a066464e8af90f46071463e855b2df206c44a5894d223a23e499680230c4a4edc54585351d4e32244bc8c3a838b083c0e285351912186c9bf862e838b083c1ec81fb151657840118407193e1e1c48681c5128619f4431885d1919083e63a843d041e18be2038c9e833302d400e81990bd35f340114199816a016c00e85e90c5e06641ec863e833318bc205819886472ba47668288833335f43d1863f0c4a0c8c12284b92f424b8c0bb81992cc243e44948d4f12f231aa0cccd05033233a2191c1fb0c8610dcb7c820f12a20c8c55d4643953a341433a87c70f0e1f9c0e289430cfa218c42e8cee8c7f102cb9789b1041e1d0a317cb3d161a10dc107840b167517a620280b489a7189474a926e816b209c02dc01d00b6207405a427b887a551205ac7e3025a09ec19f835d09a617a407c862f03f6001467180b51a3118be10c800519c610dc9da96610f3e1e8c2ef885b070a515c48d974b2082348c0798d13225a611c3028e208bd300142b944d38fc6134a2f1c5b716d50fde1fb8d188ae74c14554427b867e102413d40b59c5e)))) (q (q (ReplayFast.packedGroup 6 0x3c42095caa9187a18a4148868d0af63eac4f88c1503f6168c0bb91a72c9207ccb8e94b10dea06bc0d582b50bc634640648ef71ce204ac78545a38f0e19d44b982111256217c3dd88950e320ea4132883d05b2315a15ac4af056915eeb5a879921123ab409590b6887b19d434a801d187a18a40f681f502ee065c21e8321155230540fd8e8304223b1408c93e2887b18a40fa819703da05dc33a8aa9182a07ec74182111f72216c08f93e4856b0ad401044258d2a120c23e881b103a0074212807100461e6421e818f0a57135c308878715ae564c7b944d786762b5221ec071004618a432481ed02ee2e3ca938bd2884b1a5440d801d103a11f4241846f17a62f543e386110f4623943c380230c4210f45698977125648243f386711772249c2128e82887b51bc3248b59087a070a247cb1726aa305a0abd57f02ad0ef69828c14872352c43b8412d8722118409643918722090409687e308ba208434684110d3e493c61e845125361e1c1f181c30bfa108446d90af0cee1e621c8c12d08c204b43f1845d1042123c1de8410812716dc10286790d1a1ec490e97bb25fa06e4352912f0e7245b44c8838f0722024a24dd7bb25fa1d949ed43bd987a00145698787077a070c95c91bd178e470c21243bd88ba001461e8ad305220814bdd92fd0eca03cc1b2861f0f0e001405c84690bd60ef49d88bc3178e16dc807448f862e04b2233c18f15a60cec5e34317862e1182211c4232da9118600297ed16b10c5e22e87e3082220842308c3d000a1174263831715a5118622e87e3082208144108c3d05220014346921d2f764bf435093fd0b6e2ee45699339178d0e36215838c889b1e1c8de412d800a1c0440b8bd50e021fe4096844d102e1fb423043f7800a0fda230c0050f461184b0b8c27269e2ee45e1848f17651186314823d0d52001422e874323925a2c1b2841701e6118445888b5113648a447c8803313a2f0c5e385b70af511360028b59025a11749828701102e00145ea81eb88ba19b4263412d893614ac31787010fe61fdc3f687f9102e04b20e0c0051ac64b745ca412d800a11743468bd517721e8c3a18409040a04b4a9c8bc70c42445c0f591a710ea569c0bb81b30382487411883e307ea0bf20e0c6210b6e0814002899b133211743468241098e119cb6581c3116a1f7c226927f09ae070498f84248a571c0440b870289371c043f988170a56168c08b8519000a1a543a38927304e063cab1862f17662f545e387a30f1a06042e48e791ef2126c471474784821c0a3a1c0050e232f5496e8b9c8a571c043f687f30cf21a3438889270e861d8c8d388752cde05b4295821e8e8700142128bc70f1a3a32388c701102e18bc3f687f30cf21a9c38885b7234e21d40b6900f000a11742638bd519322f0a388c18f0c3e001422e84c717aa2f1c3d1878d030202e47bc812b1cf11c0e317800517aa5b345ac4701800a2f4a37dc43715351b967388eab1d411b66c5981c08cdb5ef44588d448c2319b43c286112cfd1ab693c85d4893f00ac24f46a3ae020942345c525178d15c60b88394892b06cc6c44493892612542b846898bfa07ca342c2ad1e3919ee389986c8ce70bd4177466f8e9e1ab43a944a38946044a32dc0431c62062c4bd4311815a0c44a7d464b863a53ea263c4c714cd190e17a80e68aff01442bf463f8c96196a317c00515a517a65dc8d19263a356a2f3c2530bb706b411b45cf98ae00145b744a59a6200145e641e7800e1292067c05f0e0502960528119019d074e0f381d30c15171ec068bac8b67455c1a391528b4b5c041f1451f8cfa147a2c5d3d3046d06860d082d881af00f4b2240d3915a2dc2001c0d30006035a2bfc02500ed156e1b18a6686cb0d9453345578e7a0c3618694ee8a5313c48ab40378a3a00da244c489098b162c51644a58d660a22138c6f3063e09c2244d6e51565033e3698523019d0d961b28bac884b299c5d9806d15a5107e17a838287e30fc45c8842d16fd0fde20d842917410fc620d842116f90f2633891d0871b107c53943858d6e1b143ae43799f6a3f1c17c8ed286db001433986751a35093607f8c16841b38ec6e082f71be1071638482d6834300e4a32411b85de009a026d8550eb9007600e811b18c2046c23e811b0906007417a8413038a4874026811b034211047e8824d05ea104c90e9413087e30c20d0c20d004606fc0d04369b0aa35ca0e2c01d023631840e24249860e3b120e2c01d009a046c0e2817d0492093426c861f19a24944618424d98664c346bf4249803a0bd4209811b009a05f40df848308fa55dcbe88f4312d2062c7c3804106063b120e2c1c5103a083617a841308fa445c2db84830ec615e434682f52fa23e1c17b830506063e9c85a8ec508020ffc299875e838b31842e341a1831e405208dc04d003a068408d82f5081a10540028d3302fa06fc002861f0bce34a40e28c1304a2325407f80c7154d071633f800513da27ac3ec82f50d26487497e844d040a095407e8143020204dc10f94dd08060e141c7868500421e0466b87f71909046e10683c905ea10543f9868d0cf610343ec91a7037e21d40b6821f0c42569c08d924f049205f40028417038a305208dc36902fa06fc24481c5082e0f2412682f5082a103431092b302361fcc93892610db10da617a8415081a0f2410287d9089a) (q (ReplayFast.packedGroup 6 0x379c34689d30d1a32f420386768d1b08fc90e9603305603cc346868f0a6e342a347c855120648a444d853719ee1e8ca7e8767204e1ffa346c23f247e07e465e921d16822c3c3d1883108162bea343c855120e49fc30c950d0a6e274465546778cee070a33cc855120a478429b89231a11163e30b858e8cef2d044538b0e8ce300144fa466d891642021c6cc6f124a313a096c38d025918de2df8b368927124cad04199800a0662317c055178109de1ac827686df008c1b740d78556035a25fc687097d06960d2818a8c5300442af408181024eba031d53f00c5189e14d8fe8839f00ec0e741f78fc207da310cd832c71187610b8e968c37199448446118d961dfa2ffc5ff2011181629186dc8bcb0f74696427784ee1e5a2f1c57d1659172630e89068b67009c7f045a380aa209a2bdc2390af226f4082850b02be022ca4245738a16165cc0c9587161512a621584a88aab031c44740b5835a02d49d5452b932e00144f64509996600145c4443796ba001460c43bd8f022c1c54d8055086e09546528645037208c467e8623077a336a274c2f509da5cdc40344d3890213b2175d4590c4e0baa25ec5a920c912ee609800516ad12a645885e5228648a431986312cbd123e3178b14878f08fc1e34461b1265b22226c055103d10f67738ef9068a3b82152c667144101bea40871d00de24c444282a4886f2154483927f140a05dc47c93f919b6188cacf868f092e234c66e4425885a3f420f5c1eb270d10564df8cca87db015441443c9a9c2070a1dec06d0b1a48521bfd84523710dae02a8c9a862f0414415860704690b9631184a8847b1e94a0f41eba4aa28120ecc3e305f9072620e91d683330dac53341338c0a17d4616412baba224ea091c0c706be3b02086d2fd17f5032630f9868815707fc5c8409f8e0234d2049cc17000a2d6a039c7090b29015e0d883db03e101560398005013e0324034809315a6187c055810d00aa2f4c3f987f70fda205c2048bd516f21e8c02b83e3249e131c1b596cb017222d43c6927f0db22f1a02bc40916f2081434684670c42015a02ac10d015601cc002809315a6266c4cc809f019201a43f188210246493c6ae831700aa2f1a091c073000a024c56980c900d211340e1410d80e60014091809f0fc61042055c073000a024c569861f019201a45ac819b039249fc45a92d8812701cc002899b1332027c064862901262f4c3fb87f9021a2d6411e81ad0d523a74095840927022de4055837f07ea066457a82c1159904ae03980050126048e5e988170e210436039800501262f4c40b8bd5013e4c140f540938fc6027c410813308c201ce04f80730d2a34d45d68817003901ce04f8bad013e04ac04f87e3104204cc039809f175901ce3f1809f01921a5400e8411052230540fd930d162a18a42b996771a5616dc33b80731a320fb442e8d2310b6450c04987b1036226041de81d90d51024e92581c280e716dc31489f501261d8cb3380730386594c08697ba812719dc31492450d1a0f22039c1a70f4a249cb338d130aaa348a02bc21f29ba0b9202ac6210b6e081422882910d1a19e49228057201e1984287858b00aa01cc09180932b5e259202bc9271d92015a1e4c1d9079216dcad492af0d9a1eac8f591848793076434685b72b52592435f87ab2436074a1dec68d2c9227fc2749188865b1514196854686df30440028b5486db2a6c0028a6086d329d40028a58856b30340028b4e813f207440d8695003a2f4c5ea809f00e21844011409f90361a5400e881d17a61e1c5ea87a308fa120c23780c9056a2b4c4bb809f12562ee490483c8856b2f4c3c387c71336266446c8b59056a2ee43388d1f0fcd0ad64cc899b11b22d6431487c70cf2249cb3386a917662f0c2bc8a32813f249c764805700461e642954057924e19e43108795234e59241b79667013e52c490d877700ad0a860fd8bfe849b0f047e783a31f09090635a959a83ab3a047e082a11f0506ae2db8368825b1bec53a4127886e2392064c12d084a2eb4212812d0d2a007440b82910822032409381d513f227dc58b861f02fa06ac1268241182e44149a2836d109e43d48a18deb1a49093633b85b70d1a609c46d824c83572c5c0be85250356123c92783e283ab04b42128695003a205c064812b024f104434a801d187a0ef2064c4250d2a007440b812d056a109434a801d102e04b469a8425025a2aa42128695003a205c2088c3d0c52049c148812d0d1a10f435386a103aa076c3c396770a4a16dc7d591a72c92134c1b797650f565c0460a84150bc63464b8b80c907da348cb7d85b314363b6c75b839d1e05105625d85b70dbe567c87b8d131a46186c2c18509082910f6093812d084a1a5400e8817082230f431487872cee14942db86770ec615e460a81fb087a34641f6885d1a46217c4c0969511f2070c3ab8d12887b18a449396671a26348c30d8509097a105662b863707b6070a093c4250d2a007440b812d024e0ad60958d3483575ad43cc818f1ee504ae26c8b14824f109434a801d102e04b469a812d084a1a5400e88170822105421e86a70d4204ac554841506420c6c2088695003a30f4314868d024e3eac4f88c150af605dc8d3964909a607ccb8e94b10dea06bc0d582b51a320324baf457b83f61e1c4b98869125650b4a1f4127ad6a1e6475690b7024e) (ReplayFast.packedGroup 6 0x4d7c599402f80be00144fa89f101c206b43498239246e022c0e188a7047a34dc29285b70c4a44a439f9801082e05dc0ef83e50202308c32e81a3005e203cbdf41a38996182c4098576805f001468987a5070e27cc4f7861703fa19a44de8d230d2e3fbc5dd8903120a1e2c3c1871b259622948f08893254e4a741f58215074a068c053802f097d022e07081ad047248dc02f800513ea27c41f486930d2a0e34315936d11e6025c045950f02ee20a46918c57045a16dcb008187077e0442116c05f01c20014292878d27822264ac1857d04ce34dc1168d18871b017c0708239000a27d44f8861703fa1a54414838d0c4a1cfcb4d845304024c0469b438d80be001468980e10a4a4fa47a781851a3202f49e086810af508b631c8c828403611c68941f98e5a18120fac4df15590446010918f00cd042602f8de6811704141164061af96017e0fa808b00be0384b4181f9071a008c4f0823b035a285c32696d910323fec312844b046a080c10086592d061a4c34a845f021200841ee811100c2182c3d087af07620ef4c518d08877b15e4281886c871b08f40e141f983ea038411d81ad0116112c11a9683020a01ec1c6823d0046278439f41f588fa038411d81ad0116112c11a8a170c9a206433480fd0046189422f97652a3233f20ebc8f30e52110c1de8608827f10b46a3408b811611dc070813f03ae023c04281ad07ba08ecc5c805f2d061a4c3349751071a185c34c890523c208f401186252eb207c40bb818724b200846858ceb29861e8ca0e8cf683af038409f83dd047606b40fa8625004607b40bb805f1226070a045c0e12bf607e411d81ad027e0f74c5c808b03ae023c239817703e218940c2802288e7038411d95fb03f206b411a95810cd208448f089050d361374bbe8a09140e04220ebc0e1035a19a40fa81ed0c1a05dcaf6413f88fa04fa0cbc7290c5651c209fc13f08ee022c02f80e12d0608ec0d68669032e38740eb838d80be070a0cbc1f503da448431287291f2a0a140cb41d7a6b20e320cbc76d071a070a09fc05f01c208ec0d686930d2a57ec32c8197027e12040eb43bd807a607a0ebc81f18c2102c61d8acd30d504fe09f8728832f038411d81ad238a5604b41869503ea07b489086250e52064caed8047090213a4c35881f081630ea045c05f01c25a0c04590d2827f4634aec8634811732f402f80e1047606b491b872b01160f74c5c809506ee51fc426835d0abe154402386b3081609d2045c05f01c208ec0d681970116075c09f846d0469075e0708197012e1ca402f8e1d2d06070c1de81d7159a18220cbc473090e11cc1ba80e12d06017c0e18197077911ce070823b00be1cacb4181c3077a11f4221c1ad246e23cc0fa81ed0e5218943b68fa106ba0a121decc6f114e313a1aec007002606920ebc40b1979022e239808a832f038411d81ed15da017c0d681f50c4a23cc39481d70326004c0cb41d7800e065e14282948117022c395823b035a1a4cafd8235272a196408286c30d9a1ed40eb405f81c208ec0d683d9088e48fc1318645046a017c40c845f028d065611d81ad088e08d491f968321a9017e0708695103e051c11d81ad088e08d4b4183d92b02126402f864504c648fc97196d92c1212443f982b081c30d740be8195077a110c34a80e104aa0014ab6853729fa32940cb929a86bb06541ae43bd88861a540708005032a09543348453243a123c0be88550a6e241448391e111f2233493f8cc7285e0ef429244438d2a209c0cac1950c322154483927f2a1a070c0ca866902fa215448291e118950f36876839a8723101c65e4195832a0e4440c81c30b222cfa1e3c5b70b5d065668081948723065420383c707222d0c2c88b04878f065410280e125fa03cc1c88a571686215c48092fb0f0e008c48189050c8218f43e289730b6e226c4a38177165619f4acf92af1646481c5984391a5fe2cfa0cacb0f032a2064aac8b3e862f185c480878130b6241a0cacb0f26062d020a3d6c5004503f60c28669032a4962070c0e10cee0a44334800501fa0f8c0a3817d10aa14dca7e956d11a2241c0cb8ca500d24a6c10284512a5a61cca05871902861db416b8c3e81fb038433b82910d2600140dc84530f6251048c98317040a4bf407e810500f631ec24788551206226c1c897cb043e141c39d8721137a126c691439181c2123c42a8905223a05f49c98524862f038400281470a6e338a0a3c35d01c319dc18b80e1103208fc343868f2535038633b83170896206411f82910d2a1ec4a26939b1992051cb01982b03f21d9407080f310aa24148f08537124633e430d8cf2862f12bc33b8819062e13e41e683c70386626459f4317895e19dc225823f2b022064349831709f20814221929b0bee17f41c88023031e1e64bc481850c6e3dca1c8c67d0e720e44ad244f9895e19dc40c81c3167e530458744af8cee112c40c823f05221a4c334869503721ec4a26939b1992051cb01982b0cb203841e384af09f2163c31184ab274a5f822c7c7650cd245b4305860d0d2e240c44d97de89f32c242c78b28895f008c27c911f21210f1e2f18b2681c360ac03d81b923260f1cb0181010cba19640a3823f2b021a4c58580e122da182c31684af0a9a621c3988fb12bbd1a3e0cb94fc89f319a434a802309f218dc5ec468d8d0220ac2fc92ae8cef))) (q (ReplayFast.packedGroup 6 0x23c4b04279880a0d0c5e6406b890601aa125c4d9157501be0378bc883d718942db833c834f163c602858f0872329a037d7bb20f24bf2035c06b080a01bc02a81a700c22bac26c8c6a834f015403584050aa101ae02a881f00de206c035840500c20faa035c405034e11f450a806f00d62e720d3c055034e01bc202822315d6310c0f58b6c8447018412541a7903e088c03781a7089609e423e806108e65f4213ccbcd069e070c23e8424834f01bc11181a704f201845fc8b01152a329c0fd858f0bc509e6030847d08de137c21788e4834f069c5ce4223903e070c23e84450fba5ddcaf340a1953a03d4602406f80aa01bc23e80a1142a207a050c06f080a0284111806108920072111c449082e09e422b8417089209e414e8b5714ca2f440ff93d101ea25448f282230bbe54d214ec29d0a362d6214ec449053909e65d08b9b25422e7a050c40506c60284030801c814310141b1827900de11f43d88a0300c20a8c7328625004602840bb972b1af502860d881ed1c860284766436386c6207a22bcb5b14d24edc5eb436380de09e423e8a030c420a8cb578fdf08662d62151ca03294e18acb138d3b067909e62028b9d00c2340a037c05508b6101403788c30546018423e8279016b26d44db80b50c4a115c01142a396da092e5b88b5f29822d82037c45b080a11f4230806100de33445fc824b04f3112c00e424b939a273c65380b50c1a189409fc937004501be202846108b611f4237806100de04fc13c824b2b020e5496d427980c2163c24082a2827f29dc125813e80df2a744ef89dd180a02d41b182790c5601bc674446183862f4c23e840508b611842708b59085a09e423b824b2091138623084e10ab6105ca9f857706c609e45b4806f0c4a18ac0118a97176915de2258b588ab710b415144e18f4a15da230ca61131626345a5836304f21a4c0378b930c5602d423b8b6888b7101410c845b00aa034e5ef806101a5116e230847d080a070c40d821908b655247e84461903e101423e869109c2118403083590432186c653858f08ee1f3a230c2190ab62e6c5c48a650b5e11822adca670ab6008c2db86252e7a070c23b86148ab743644818907228623e42ad87a528d25424684455b89c62df2270c691080a156c030847300c2086431c85b70c4a5cf4270858f08de3eea31cc0610f325ebc7e3455b88fa156c7dc461b83f6186a31bc51f1b1918d67ca81ec8c371e9444f461584f210e482445ff9862051c5ad45e38336524c87d821c8b5f03d4357458f885a10cc5fc457d90322f522bdc819003907ae0be81bf09be07ac6bd44df89be34122bbca6914ca5554530455196c22dc4aac8b6c8a072c3c0628c0689f300bc00e44e9aa5229ca270ca9d26b2329a151c28f0545069e5338ad30386069c5ac406b94ce2b4c0358b58834f069ca8244df89b22c32217c42f185d0d3e5648a61173e2df43fa928130110a76535843505390a8e1b18279207e23fc6c78d8b20ae423c1a78f30853b29a49508a6a83ab075414e8e7b05463e3226ec66911a112fe53f8a45018a29b2257ce111b7a170470b449b8d6e0e62239c36315710d461a88f96853f11cc011429d83aa0a7c14e8e8888e711cc22b449997862d644408a6688e7051c5af859116e111865c48ddd16ad115e621823d16d90fae59c8bcd09b235ea192c02f064a186401786690d32241c47c832502fa53f4ab685eb12ee2ff2192c32515c90f26017866913122b8a1dfc695077d042e08589ca877f18942db881f067b06c434887b1191e280a172c40500c108b63948d8d0d6636348db82e481c353748a3857680c303840178c3500c20efc1164061805e038461a8147045a19a403083d9120224148f0925902ee120c971422d9a120386aac80e12ab20ef40a3822d0c4a0cf42db8cf1197a0e340458a9e82af166c261935b02ad0cf61e48d09067a0ef62c881c2867b0ef41e483eb028e19f4224822d07b25fec19e422d83f608b21dec3c907d60ef422b8c511a19115e1e48d0b17160faa1e4c3c907d7051c33e802f07d6302448089d10f0e164497f890515ba25cc5fa846118150f2650e83bc877f24041e48902877b0ef468483bd077e115c54f446182ee0f64224833c88af185cbc9890711f2115cc2881c288af051c31285b70d2a110a1dec147077e189430b866907d64d9cbc983bd120624148a191e128d2115c33e8ac1153211241ec8cbf0679115e30b97931206450ca3481470c4a16dc34a81c308870e3440f43eb805e30d40a383bf0c4a185c1de43bf877e01860fd806104590efe0178c0700c3185c03097931206450ca648b3f20be01821dec461209644421c6c6910362280c3d897a1191d0a9630a82a4845b19e458742159cfa2152050c0130141084634a961e8347229c53840e1805e301a030cf81005f038410886250b6e068c02f81090d2a00bcbe985d90fba081400280610cfe102464186171202241448391e111f2235c0bb85d30f025bb40e185ff2ca5084602f80051a21068e08480e1005e017cbe984c6805f00bc02f845681fb0f1c265935e811719a4765402f83fa017c07081ad0d2619a4002861713e227d40178aa9128e240407e95591a32241448385251a6a1b7c33e91e111f216dc312821102ee49c4acf89e50ba21e0468984972dda601c0e18c5729525edc03484e11a46) (q (ReplayFast.packedGroup 6 0x4be3f18061011e01ac08981c51876035c09783592fa104be03582432f7661ac11687290c6e0b1c0c592790076057483c87ea8227120c089411d8ebe19f44b58385308a56b4c2a95a72b4a1b3c89582070e6e100a089c47d0fc6018422080d70cce01ac10886912f76044c306854f2d9219ec83c8905004e478490487e90c82084c05e84d3159a12040ae411380d6090c3f1806109020136220806b035603847678c910a861cc402640e187f219ec1e540d7825e01ac5bc811300d6023c09781b50fc6018408e83d70422112414898230f621a4434a824f090203842fb86232e46153c029822f01ae06a40768a870b5a2442070c06b0226023c09781b50fc6018408e83d70422112414898230f621a4404580e1042a014c1e7823b845e06a2089c06b011e04bc0da87e300c20844224811d07ae0a44c1187b10d221a541278481022617dc311972300a608bc0d480ed150e16b49b08214835316dc33e92af21bd044e0da8695049e1f8c0d4808b042a19f4089926d29625c74014823b0ee1044e0898fa4842b2fa49868af682271a5438481130e4a52cc28f85d5150e16b47648910823b04bc0478695049e01ac61d8b79036a04741218acd23da188c47485cc823b04bc0358211011e1f8c03081b508fa112414898230d2a093c0358c3b090261aca0c822d0e5249b40bb8901023a24149b58be8836b2744523412f84221ec4224808f0d2a093c3f1806b042a04bc1eb82e5274606d42fb97230a9e5c3415384131aae0e3c1ba41b580d606d420942e5825e0f5c14887b10d2216dc3f182e506c717dc1a7c06b069e104a172c2910fc6082603582e5082504be0358209090e04bc136826f2bba002402186b505de2b42097cb6f025e299a111c67d30a9082622482910d221f8c03582230412188c3948b6f090261aa104c06b0412104a10ac2110f6211240478695049e1f8c0358061042a0f5c1b193a306e217dcb91854f071e5c341538d5706eb25a4ad58fbc86e31a541278061036b01ac1eb84490522608c3d8848101c22a246ab83712dd649b47de40e1a746181c0da89690baa1744a58971d2a965c34326877100125b4c070840286e31ec434885b713823e446ab822f078e3ef21b1c21507ae1f8c030821105221ec4348808f0d2a093c2db82e50bee0d3e2408d57045e3b3c7de853309d90b96348806b035212040d5421588fa0844224806b042a088e121826d04de079c2a74215811e1f8c030821108920a44c1186910d2a093c03582090c1a153cb64867b120a009c90484b0841301ac0d4837d035701ac40384ed19220ffc33e81aa838b01ac0e292ff17e5075e0569422811f18942db87e30d2a110c0eb8625036216dc047821108921ec4148939930461d9424c408f8fc601ac1088413140616dc312965300ca1a440d887b11f22112414898232c4e159c8b6806b03520f641318175011d075e0eb82090906543a104c7e300c211041ec81b103ae1894bd0826302ea01ac2db82110d220a443d8965314065eec0d48f9122d25fdc2b3808f811e08246ab80ba83af1f8c1df405980b20f420e2c1fb1716085457e41a7a8da2f520cac1ad2931043e0d88ef3079501ae205806a81a70f2405ac0c5168101ae226806b00aa35ec0358405021d01ae035805507d61014030834280d70a44348840500aa01ac23e80b5089225c450182633046085c389838d032a189406980df01c6036434185ed10e21c4c035824508fa1dc40d38ff502de5da20d3c7132c4e390c31a40d380d602d42028971042e0e3431282910892608c5018713032a1ec4035824506ea11f40698ff5012a45a43db8e2b0fa1034e38990791c86057205ac06b097209141ba847d016a3fd404a9751038a0c9c06c855f002e0d7205ac46f00d60914148840500aa0dd423e977701a606b48e29581046a041405a40d385225ddc03584b90e52101402a837508fa034c304830f03ae069c5fb41d7880a018417240b580f604040eb82230169071603584b9048a0a441ba847d012a1edc884846f102a58140e2913e867b19f4158426980462f4c482911d04d10c96334923a85cb070c5ce94c117a50b8e1de8bd285b30314192413f827e122455c42a3a4da2eca14ec62522e6570cb7e82b084f3297c0178a9484972b1c0178b0080d7102c035423b8b2612b20d0cbd52a522f3209fc4c51a9a16246ad406b80aa1014035810f1af504ae0a38bd2821f01845e9406b80aa01aa050c17d0cea1e1c30f95b327160ea42f5806904ca4a8c3df406b903e120c13c840500c208ec035847d08921ec48b48291102a1a441b880a103725604a25829d247e4e6c0298235238a0e6c8a5821709be1974567810f0aca15b4308860b04d6183409584ab027d04ae35b872503420b641979445065a1d6a050c0610142137c125867509b24b9c0958ae08143112414887b1102a474c10b967700461894971965302ee46a4bfb8787238e0284794408f8b6e489c31280212ca6023c0c49478847709e4172823b07d5092e1258a50847711bc202827905ca01ac1b8847d054657ec11d81ad0c9a62e411a975108be008c0c2823d2e56329a151c40504f20b9415181c32426340a151cc0517f210b433a8c0505c62fe2134c26915a50a76224847d0372014ca2587b122d20dc411d8a172b02543c8e2865f11420e6c35b86110e4a) (ReplayFast.packedGroup 6 0x76c06b810f88362e7206bc3db16de19fc14e8409243a2de45ac836704ce03fc1c18f82815312942638c150436348a042c3d900bb27c4002899880b301642db862503624e9471c840700b202a43d986bf0362017403583d90a6a0214ba183d105020df2042c53500d65ecc1be405d8b6e18940d8810f00b3016402e80d7070202a202cc05d01ae02a43d986bf01c206c431283d9031a11d4042864900b22e320c6c3d900ba035c05486250f66122c732408588ea52f45c6405d81521ecc35f81b107b60a0402983d100ba11d4a5e92e280bb035c05481b1031a1afc1ed80530f660a041e8805500ba021407086f92e865d9c413418d87b60a0402a8bc9104d01761ed86252f6e5274ba1805d25fa094a095d21d0735035e0d8862501ae0f6c140812b1a95035e33f829d015218942db80d70fe6174c0c3818d08120dea0c6c055036213243d986bf2e860634a06847b0e5238e441387150dde114c0d380ff04023e745ee41a7800a03fc5ac418d8f6632ecb128ecc81af0f64203848308da035a0c4c50f11f904ae3d986bf07a60f441f9974282272f740028b44815318942db81b10f661b0c36086b301c219fc08983d907b60a7405493a50c1613343f985d30562061c94780210a1e1b0c360867f0b6e1fb43fb80af0cc2461405b832f081902a63f9867f02260f6c14e83d901c2174c23d818703be1fdc37e83ab0152373c6e98d871bfa58f43718292824f0c54a7740a98d861b04389828307760edc01080a9024e396c1a941278ca6194419784030819044e3d986c30d8203840d886250cfe16dc08987150e260a0c140870f0d261a4414e8e410fe6174c0c380210fee049c054c0ad01520d5a093c1270256102422c8322825710346b38c3a824f01ac6308c3a82271ecc0d883d30d7e0f441f997432abd043e71c93a481eb5eec41340b98c2e02e2070c1892abd019613187df0fb216dcb58822f0c160f4c10f80650042144c28a90ef099d0186a8c982480bf12a42158462809b0a04b96402988fa0134630806b00be03845a3802916ee013440c8b7b00c224b433180230f464c2c48d8ac501ea06f452e40e180be01ac026881900520634030814701c22fcc640934712022bf448181bd2286138c54740e180c2017c02681470cd201ac40c8029031a228c5f395d3268e240c57997bd037a2a1202fc06b00be2de4087823f01c2111c0dc805f00522e74533806b05ba10d41af82eb0916415a087c0e100be00a403584470b522de47598b9c81c3013402f857c80c3018402f804d10322f54030844700be00a40358b7916de2e7416e835b086a19b425e4061809a2064014806100d611bc6308b7b16ee049c5a340d783624b8c3128187195a0c8a069c39f1f0d01860358147009a19fc29f8483103200a403086691202034c7c3890507466314281406188de120c0a386250c924b8c0c381b100524384087404d8052018410a402988fa00a41c88819009a04aa014c3910f62120c01480d700d6013440c8c9f0fba5eec34884410d2a06f408985f72e46014c6ab823b004e1d7c7ec40d7809a0e4440c80d703d604aa06bc3910902120c035804d1032327cbdd80d7034d034e480890711f2034a014c04d00d61a541c88819193e00a407083d7042612041eb8d01049e1f74bdd806b1032110410481d703522b4437991868427051c011818f0f32135a104c3d70f621a442db8363041103861c88d010d2a00a4127804d1032069c23e806b1032327cbdd837d01af110403580e10426577406b42139d9e0dfcc3541a7834e2dc2014c481005104be7159146805301341c888190f625eec014806b193e084c50183d9036204bc1558bd3028e18942418648805301ac3af80290e621d74378833d0255084e1ec806b10320df4109422d94ba612c52d4215809a2f4a0d3c02f17c6031457740d38c2e5354069410780d6041a026c04d028e01ac5bc81a7009a008c86c87e3028e09a20d3c1a70f6201340118785036211f486c890524121f8c03584130906355c3f241a7809a008c0a391fd034d084ebdd82910f621a440358a030cf606c40358483048e0d3c2768d172d4d069e3c781a683af196c07641a9a7460ffc20083f903525c8c2ea86ff038b4344177411d900e075c76740d7a2ee2b42026c7e300d6013420940a18c3a1dc2026cd0100d602845bc847d0fc60134047c06b0825013606b804d011e1f8c03586950882044c2f885f50bee5c8c10882912f7604743af84831aae3c8a097c4831aae3b3a08ec44100a608ea089c4830239013605083430882035c035804d0c1a153cb64890524120844bdd90790cf6044c1ac848b2fa1044e089806b09063ea476741138e8a12c2026c21109025eec348806b0fc6090c241804c814301ac047812f01ae044c1bb83d70cce240448289071126482447c927f0f0e1f9c32080a115f504be241812e83535c74b86954b2a56100a097c0d702260ddc1eb87e300c2110434a881f0d221ec414897bb025e17dcb9180531aae08bc0d487e300d61d7c0308d971daa0ccc7bb412f8fc6018408980d7011e1a5408ec06b08820f5c131811d06ee207cbdd812f274606ac33e81c50dee1ab20e2cad107f2501c1e582ab02b906d6376914083574e8c747412f903e5eec348806b03561c5c767411388fa120c0358113025e188c39488e91fad))))) (q (q (q (ReplayFast.packedGroup 6 0x51c00e420980d60e14ad641c58cfa56b42eb41318742082208dce9b1d6903be836839f20c103b623e83de816b1204077848300d6006c9d18055031a046c09890d12e660714124834107ba02d401380ed050a026cb324285827e16b484183071e150926077806b031a120c00d8131052e011c20396b3004d071603580ef090606340138131003606fc37f806b038908fe1248fb88263093c0988023023611f424080ef090601ac00d823f00aa0634142834103da026c7fa813f0b5a3f52142c1811b623fdc1424131890204c4077848300d6006c9d1818d1d4a104c0138ff707f211f41428fc9053b0e847ed411b80d6120c00d826d001209bc35a80ef02360632098c01b00d604c4176848300d6063401380ee8263006c035954b00121bdc11f818d080e120423e813115e90a5e7158efb0dfd0a567b890a1074242ea149d07d1e0a0be483140ef890608fc23e8fd881db01ac8d187b6816b006c0358aed01da03bc7fc92790bca06f405a42859d6a0c1c7af4283803a2d5a00dc47d0035099e240848300d63b3c0c6401b8902006c11f806b031a375413384831f0d099e1fc826685030fe42dc427f87463dc210ac06b031a085464242699c06385417d8e0684cf099c4ae8269210e0c2477b4269860638d2133c7071c65098e7028a3f1b35097e1818309212e0e7c83e4247848e0cfc1cf83051de9091e78c83051dfd006e035801b0319090e4f48f27052e3c441cf8ed8847f01ac123875e84370ca47139704841357dc83d41afa06e0c1c76f403b807632c2085c1b107a9040e0d481c280bb0174241848100d60634130825d1d9e1b2435d806b031a31843ae41018812063207bc6b32b71039e007826129f1019e26581032d49004600781af0026004400380671846040408885f3099613348ad864d02ba05947ca83e121d6169c16980e301ed02d612f80b50509005600a807f018e07b2066c3dd012a31dc05ac24500d60f741bb8ff5012a031c05a855f2dee433a063c00f00220d7205ac2d72e660b3a03dc0292d062e740e194c1003e15f45e9401fa3ea252c966843100d606341c3866a803731842094017ad0601ac40c8412801f266c00b800f0cfe006c40c8491003e185c01480b50c4a0ac42e8878102ee031cbc9807b120e616c4ed40c7803e00bc4d540b5803e00bc00d8029001e005c24880c702ee3a943c080b5134247744b640b5816a006c00f80290c2e5a1c062896e816b003c00f802f0036206405a89ae818f003c00d8819018e01ec51e40c7803e00bc00d8029134255b44b6407b8036007c014861700d60634007807b09221f2cb4380bd018e03344ac8ca91391007e007857b0035003e007801b803e27d2007c06b002e01ec248800f0d8e006c35c810b2682039c33e875d19d9042e03580170d8e1ae4085867d0411042e035800f0d8e1ae43b0827500fb120410d401f800a266a00bc055002e20a400f899a802f005c00289f5002e042c00fc1471455005e0858243047e003c00f801b002e267403e8983132e093c5118957131e03fc2cc87650ade0514724410b847e1dbc08582438486093e035824798c20632121c24300aa14aa121c23f001e007c00d8017005e2674b56807c847f266c40c86708477148c6ac421d841a40041d0900a843701ac0c68483100d085623f85b884131d74b6f4201a01a40641d08f4c83af3c841a88fba83ab14348b5854482ff0e1c3c68975075a05fa0d4c61701fb106494f8387116222e4452925d01fa1a620d3c7cd242d06361b58b79005e2fbc5bc8005190600a40e192b116f105d60bb955e82af1994ae940fd8c6618c41f740fba62e4cdc70c40e1a852129a036c06d2c0e16342e44085916222e444d925d2189016602c87b103620214b514059902e0162054cce10866304a02cd22701ae0384002881901fa305469881570eca0f6c2e787b103621894054989f00b2174c4f287910ed203ec6914059920224148f086690c4a19fc02c83db07620a74002817703be076c92c81d501fe338c2048382815300146988c151202241c47c86170bd650b43e087810402174cb7d81db01fe02a20abc1fb0fa61ec440a8417120234fc481890702ee450c47c85d330420872070c0d7000a206402c867f0f621a440d886250b6e019467180fd182a10cc40b8d3101c234fc14e8c8f0b9e0ec40bb8609052a07cc0aa838081fb206401780fc81c3001460a8d3106c234fa06bc0d7031a1a5440c8bad0fa601945ce8157083651045ac81ff2f8e499c4588949098e450c45286310cca0d34b7085e917862e045bc40658f6206c402c80e10d2218940ba844f00c9055e91380590f6206c406b96a301c219fc2db86252ca61a440ab8b5908a6512c5e4861d191e09fc3b8856d127d055e91380590f6206c406b96a310322eb45ce85b70c4a594c33f869103fe204493383d3079e131c647861d2f5a352c3b887812e86055c2b08567081a1fdc15886b70f3a4a3a06bc819031a035c5d6418d903203f640b84a481af206407e80d703b6557a07ec999031a0f6c40c80e10b6e1894b29922701fa114c34a8b9d16b2185c0ff899524ce2e5c33284c72d5e30042f440fd8d2a1f4c5b78b9d0c2e03f45ac81ff132a5f745cb86650f025abc93685e881fb1a5439f84c71cfe5f142f488b901fa49745e185852131063640c87f30ba6) (ReplayFast.packedGroup 6 0xc540c642eb863a0632174c32103190396072818c85570c3c0c642a586160632142c2e90319037606e818c84df0bd4137426d85ea09b211ac32f031908ce17a841283330dcc0c640d981b2063206fc0df031905fe3ac818c824713945e340e381c6063207dc055017f018c1f5801780c635ec3c380171a06129400a8ab900c635ec035818d0aaa2f3200bc4a5179a02d405f8017038611040d883d91512018c6bd95a92cee35c205fc4a5002a2ae4035818d016a2f3405f86910fba035c24084830245035ea118d171c5619f405740bf803a2f3200bcbcd00c602fc617801707d502fe0318d7b094a01ac0c6938d0f4e21a459c91e1002a06dc55c40b98272563a031c4a50af62f32008c485104d003e007801100aa005c6178c150052070c03188190b2230d2031c01100aa005c61b8011001e015400b8c1500d6063400a8a79185e00a40e181470c4a19a40318c350f8e105461080b902ee235c21d85dc817319f4937959f0f020a9460e406380d606340a3867f1202241448391e111f2235c3eb8c4c802f00bc00e802f002e1292008c00f175a2d64b41807b173a2f3440d828517aa007c0e1400f800a0bac5ea8b59001e117404f8005105230f45ce80bf0ac6070a007c005102e2f343e9845d001e035c5e38011098e436448788bb2d960634204800516ea2e72008d44108a606b411c89392b0208d408288530736474c1ed8b1c801f001440b8bcd0c2e06b44cc845d038602e45338239246e5f4c2108b9d02fe0e1c5e380fb0b6e1894119800f16de600440781df00c60aac0088373081902e63d28005179a1f4c348845d022e477c5e38303040a176410f80f30812141c0c68199312a5b2c05c8bb911621e041e3889b24da2f0c9038bb2860700140d48b9c85ef18ac04b933c85df42547b083a320250bae3fe82e588ba168a12fc14b26750476035811d031903be0779002848f097c12341958e7a0082007c00f03290b7600795ca8223003c08842d1801e15ca061c00f01850b1e007858a8557003c1f2429f801e37ca14bc00f1f350a1600788f0848b003c5854081801e0202119c00f0e7d08b600795968447003c9e94211801e16720dec00f09a9069600796aa82bb003c8cc4129801e59e2073c00f0fa903360079394818f003c28240b3801e5342038c00f2585016e007893e8043003c367401b801e008200ac24500360f7404a910906ee26a47fa806b031a093c00a805b0362626c0de8e2b018e02d42098d57088201c40b6816f190e207a038c00f00422c2c79c405b80360ddc066401b80362dbc02d80b300e20f6400d802f0cd2206430b8be1038653b463740b38036016c03883d9077a31b2038c0550459016e12780b300b601c440f40db80ae201a059c05b0492016c00d8b71016608445b640b3801e016c00d8b7316e22614011846f048a01ac0c681292c2e23645b2875f09662d9c5a2843f217d016e05a848100d6104c12296170d22006c035818d088a1f74624805700ba00540d28a03053e003c2db86df0cfa036c8c28c850cc2016c287822302b9016e00780b300b6039a116cc690037120423e801a83d701ac403818c803711bc147806b1892006c304824f00ae0696035841300aa063440f822d00525eec0f581a50cf61e64805422d8fba5dda00dc24f048a0a3c0358c4900360154209881f0e52363431592d70b42025c303840e8447016c969421b8316063c0248c928427115453e8f88841320542ae877c840f303c0028b50839726f469841c59e8615647c3413184a2046e7a18f8707463f6a063c05707d9023e7068e61073e393202bc06b031a1204063805724ca1cdc04783291325023e047806b00ae499439b838522c6275c063846f0902015408d97bb103d046e03589d7031a264cb82800b07320ebc74c81310235069602a97ae80af015c063846f090612040358385016a063402a8745082656b440f8291034a4e8cb8286f30652086c0e2800b0eba1cc439a97bb0732100c32685470af2072cbd783788397008c10990910f0a5e720d2c06b00ae031c24184d3031901e6ac0921d0732259202bc05700f104be788839f1e01015e035873727e60c4c1fc8ed1016a01ac39b875d08de015440f8057293e17d41118e2b0395015e1fc840100aa01ac39b875d0de24fcc4e38313018e11bc2418481070a02d4a03823300ae5c8c47d860905a20694097867d24da0cf462288090a5a57fc0b186ab097e08b20d2c1c5040d015e0d28483138e11bc03583f908021cdc3ae86f10626120405a8223025e081c6d4867b11f6451c957925300ae4bd400485392c965192103c0550c120b441e5829e825f01ac09741a588de01ac1fc8313090201542db8e0111f61824168829e818f0c64aa08483090201ac0d293f3018e3ee4035818d1f0e0bdc70d906c818f01540638291103d031e007806b0826345c0209541016a150c241848100ba0a1406341a580d60e14ad6800f0e6602d42a1848300d60e142409541034a104c02e8285040e010468b80c7abea14cc0639184840f55042a081c50046075429983fb1da1075672293911b85069603584132a8202d42a08483090201ac0c68209050a06942db80011a2e008c17b84ae834b003c39980b50a86150429e806b00ba075405783fb040e0a5c02081a52be90a5eaa08ed0850b01ac6ed818c8493)) (q (ReplayFast.packedGroup 6 0xf967698ebb073e3b0a133c24f02c2099a063d58105ba031a1efc4db1d5e00aca2f43dd8b663e7c1a28ed4845b09b4137800b0935023691b84950459020604680810199039e35a80e680f3114403c40938bfe024a1ecc47d2fa1051e015814685e300549824261826e3b1a0cac261032901fe17882aa80cf01fc03340e1990a08d2006c009001a002c07043d7977e160c5d84121815e0dd208fc1211f7e3c9408f8e8687ab2d34433836e83eb07d45314339867214c21e7c5f529d10ce623e853109060de419c823f847e3f621e5cda51c4a39721e4c5ef0d110e163fd8bb70cfa1e6219cc7fb070a5baa0d7c2fb035e0ce477643c184a62b42102c2050c2506563848194877f0b046eb438d871a0df206bc0d7272d0ef6659802f16fd0eee553802f14c50a4e1ff82928767120451c438d8cfe0e321d8ce63073e383a0aac155029208d21bbc055000a005c5ab8ac323f60dba1b1c1b90ae10d760358410840308041ae8f5d073e3d921aec39d1c1504ae0b4958102560e62126c24d1e823d2219fc06b0c5d03565a2801716c5034e10b808e81233f6c0698fc8806300c4035917d0b82231c42080d5000a0244694431787f605cc1ca42d180aa0b42186d0251ede0e8c85b42e58f620f52168c1db04a1072e0e59033203a0e847a841cb839642a41ce8f78855f427c8128231873e42da117d0c3205a0e7c85341cb873e0e8c7b441bd974e005c5a941b7acc602420cdc055017e5bd468c40f580aa072c00b80bf183a1604612405f9b9a36e41ce8dde80230ba400880f508f2009c056864b00bd052e1a886b5024d03d6008805d05d2184c1078367272e1a040138311015a0ffc1fa83f900be097c07a9093037a049c0fb95851b760f046f040f5855e0ba430983f907ea0ffc056820f272e1a041f1835d061a0f542fe860303ed0046174805502960ddc30980270aae0c341fa86b506a2017c008805501ea0f8a008d48f002103ee00b8bac80bf0ba401381c507f20d8a029d06921720c04786401780a6005c22e83e90822017c07d819b00b210740029235178d017e0028bd500be005a029c053002f015400b819a80cb5bbc1e8405385ca014c07d81b70336117402a88290202016403288b924ba43643454065800a59745b74053833603ec0d881b708ba01541ed82e50d22113cbdd87b100a6474c1178d57071e18bc414810100ca1fe410c845d00aa185c791825300ba109c6a48e55133e0b4447b4203a1b248c4b2e40fb81f6070a0dbc0fb000a2df410181b70336001422e841100b22e642139234840706dc002805f1741066e02a80bf0116109c30c819b2a2506de0028055173503eea8a80fa82c311f402b4145820210a464b410f8da61c1414d871e814333840028b9a813f027c101820e813f0c3c07d97cb013e09ac07180fb005e01ec08b825d0a321f8c340816102fe04040a280cd055608e440687f3036e0284118810f175902860dc869300a60284a25423184ba09ac06681b901020eac14781170d260aa41ea861d0ee21bf4118866f211a41bc198905084632474490887d107e000c73996231dc906de1f883e3215e42b478390650db61cbc001914f0ea10516408807a813f01ec408809f02c205fc34080e301f600bc34991730a9a152432a865d11ee1acc13980470fe63a940db8237028a08c20dbc1ad07ce119a04fc1b701f600bc5d6809f01f600bc30b85c7173a106c58142f5a11a410c1a2905c84071fdc03d881102c2214c34082910d26184c3f78205040643b497e940b073217f44b2829383ee0dca101c33f00f204dc41141b780f61a7c41441618a16165cac3807b0d021f4c346820302c10686645909706023bfa0b1d05305260c0477a40e78d7a143407341618d263dfc12e801b048a012c2a341478dae136c313410982c658c40b0408b891e022c5a0881b028e070c0848b3f0b2202fa0a3c08b168200a440d80be8213022c5a08819091d022e3fe807b81162f542d180fb0052070c0848b5900f62b4c0cf952125fe2e742038bd28213168c07d80290386022c34a81a08117168c07d81090052070c045800f07662b8a045c2f50b4603ec0a38029038601ac0628317076236045a080150c4a2afc0db808b23c2358c482959f2c0e35521d8c0c503f619a403594172406216c59f9815002a2af218bc5a301f600a40e182f52a52168c07d81470052070c0628b41062e174a17ac0fb02ee54442d180fb0052070c0bb956d0212003c57140d785ea035a12fc2f504bd0bc617a82f083570bd4afc418d85ea06aa035c06b03190cb6196818c875f0bd4297438585ea0e121d6c2f5219d0ea617a8efa87230bd4a114297852e06321c6c2f51ff10e0e17a8fb286ff0bd4bfe437d85ea28421bdc2f52e650de617a86f686eb0bd4a7d42ed85ea0bb21b9c2f516490dc617a88a886d7282c0c6436785ea38c21b1c2f52c810d8617a89d486bb0bd4300435b85ea2bb21abc2f523d90d4e17a918286970bd41a542bf85ea0afa1a8c2f529ad0d3e17a954a869b0bd4b82434385ea5d120d2c1a503190d0617a9632867f0bd4a03432f85ea5292195c2f52bb90c9e17a954c86470bd4931432185ea468a18fc2f5237d0c7617a914486370bd48b2431985ea434218ac32b03190c4e18f818c84d709ac0c6427585ea09d2187c31b03190c2e193818c8607) (q (ReplayFast.packedGroup 6 0x41ac83183bf1d46012c1ab822d20ea0eac1db8035207622fc382829b10fa588a025c28f05860aa483a903b09b61c14025871e80bf28e4348820f0c261f6402a80bb0182094c767805f06fe0dd2060c219040a003c06040bb80aa0f0410280bb0183015412a944d07c502ee02a8083078102de05b913c814b01545bf8bab12261d32051c055000a149411e83bc803f007c535409b98aa00145b640998fb2397c72e90290fe61fe485d827f073e42841fc816f07f60bf41a5838d2bb60cf48ca408987ea0fe41494077882e608c53e407584660d72029cfed1d71013e00f8aac807b0f8408583e6805701549cb820f0c26094c1d7967c800f0bf40298af5000e5a843724007800e00f457a82fd0056136c03b80890602127481c88c7054e20e41ad826f1eb21acc8ba8f2d0232013c052817d00e9022677182a704de079c1364077800e00f4015848d0da60bf412c870500a2026413e83ab00ee3bac397834505be3c1c18e80891e0101de003803d00a20a6c26d802b15ea1274463883900ee045c1d9403d95ea0bf404d8301007a419a04dcaf505fa00f47844099910622bc26d810e800f2bd417e906b1e1e096c05396a1007a1b9485884db004a123436b80072176457c193828f054e3dc48268051013221fc06088c102f6127a04cc0510e0a096c13e83ab05c20c6c850808987120e2c4174007807a42c436b878101120d6c137826d1ee20a543598007006a08b445f83ab10fa09f4144904c8113123412d82a7209a1c143c68783093e22fc17086b08097136c48b8919118220dc75780cb0afd007e025801f01120264014805504aa48741b480171496031453140998112007c025809b080e028c04c8a4114aa00bc9018a428133012c044809b0146067c00f8407009653f404c40a380aa297c13c8a71018a292204dc04b013600bc52f809b009600bc531804b013600bc044874b1481026e04d8089009629d4538874b1485026e044804b002e292c6d98a928113012c00f80890136028c05d802f025a101c53d9529153104b602580890136028c05d802f06d254a454940bb805e00a41b48aab2cc62adc480890523c205d426040a3a5fe012a04dc089003e012c53184072d0600a45348a5914be1f1c90f894b24124e74a364089809600140448099a5fe29a2044c04b028a007e04c808900aa1ff4051809b04f2007c0d381f481470264044804b03fe4d9c4c38a5e8137068c52c40998112012c5488a61005e13a2044c08906da022404c805525ba0eea04cc089025a026496e8a7481331f340258017064a298a044c029009701543fe801d14c900fe2db868b007e09c402586f3062609d41f5847f0c5d00fe0448e5d0b6e16f489996a10caa191c2db803122a600fc2a6830f01120f242db803122a60afc72b8da51b22371472c852309b6060458d403f9a2e0bac02185b70062454c04c834f007d0266044805522ee5a8400883c908fe3a42044c089057645da044c2bb00960c3c8af96a106b60d5c044809b013202762dd85bd0bf217ec2fe85ef03225a641f98399076e00046d383451b39026e2db803122a616ec2de8e6702fe364c01f8e6b07320edc26d8e230536316a04cc2bb061e09b400491910d6a0c04339800081130d6c2dd85bd073616c40bf819106020002025c32b062500f63f7830e806300c402585b728ea19542de85fd0c8e01543f7917300d60c2c19f89b90a9613cc0c9803d0552448c12a8de2807b16f42db803100961fbc0c9947506161954323833f0a9613cc4dc806b00aa17f42f7803d03de021e12980838432003a01ec03d00621fbc155800106160cfc32a85b728ea191c4dc806b00aa09541988dd0807b16f42db803100961fbc01e81930b7604041cd830f1b8638f41d087f31c9500f601887ef00d60fb2018c09d029a022401e8031069a0efc1e5403184ba0274044803d0bf217bc16284fb0556020c000833f01460154035803309a2196432b86550b7616f42fd85fd02b2026413986b30136021c00d80bb0062079409e8403073245d4032403180aa0cfc01840838cb219542de8083028202ec00d409b80d60af204cc06b0136026415ec255006102262f785f90a0213f4019814d013a02242688055057a01ac1558001198a056418ac1011051056619f806b0b7616f4208839b0fc605640bf81910e5e181215ec6ed04ea0d5c4bf83cb016a18ba0c8cd951b5a0e846d1417f9b9239b41d08e5282b339a46e383a11ca105362fc85ef029a140415f830e829b0af43a485f90bde0b1427d815900d60e02018cd991bea37b42918030813b17e42f7814d013a14020a6c0890bf217bc16284fb029a4e5c185408984ba16dc2de85f90bde0c542d0859f02fe0d04021954106f206ac1a886ed0a0202243a4809b0036064405680010686008c12a805e868700fc17d81d4868305fc18a859f04ba19542dd85f90c8e17bc2a6834d06860cac01e850112fe02cc3aa8057105100c62db8d991bda37ec6dc80a7006105fe18a859f0caa191c185854d02fe01ac41443158caa17e432385ef0a8a151c27e84fb06820c521f5c04b008636646c28ded1bc60aec15482c31bb237446f78125028d0c46228807a80bf017caa0831080bf373468b8613041e017c6dc83f90746009c6fd87fb1be90c4618880271be90fa6b9684fd0c0e284a097c12f1db1) (ReplayFast.packedGroup 6 0x3dc3fc83c90a4e0a1a09cc133020a001409786eb0dd21bb402a8131005e2c4c19d80791a5104ce082812f000600f437486e70dda1adc02a813f027209440998090827306e427c944b0f6204e209fc10500060154413882900b203e4007410581ba2eb400b812f000600f437586e90dce1bb435b8055104e20a436a87f9020a063c64985f70272512c5ac410585221bac37486e70dda1adc02a8ed102625104229806f0e4603dc09d8565020a15ac1868545027d04ee97e83cc82630154098406f80de06e4a208453073631ec8764139ae86465c6ab80e0825f1c6423e813910ce037409c847d000600f437486ed0d6a1c641f382b710ce015423e86d5104e1e34a02892b1266224c92e812f22aa436409d8baa829b06e4172413b8b7e015486c8377096e06e411483a6827311f4001803d0dd61ba437386ed0d6e1ad402a8827105203c43fc83e7056e04e48aa83b5089e114c07dc25101f504e609185d724be0f3c099d74307f2465c070412f8522015459a97bb304609441da80fb849a3edc37f82f3066d03c602a88271052016409140038dd61ba402a8719000611f41f188290ff20ac4072c12310ce037607d800e80071ba437686b702664334001809b8906024204bc3b11c9d000e01e86ed0dd21adc09990cd13d21bac37386d10d6a015438c8e39104e20a414887e30ff2025c14787230136000c06e8dff20510376309805502be52ac18180ef01ca037428c808f00ba1cbc3a8891f10ee0cd40788f2b025e16ac29d816d05ba22f2097c15f00aa1514812850b10da51dc08bc103017d03c612b813a8007184c14786b7219a045c078813b04ae21e441f88c51bfe04e40778303025e148c0018867094104e66ff89e905b604e4070413ba1660e7c84e413984ae21ec419833513c6147409c813b029904e679b839f1e6503c635b90cd13d21ad409c80ef01c20cd4795813501e104e609c809502b71bfc17941398c520bca089cf950519026e02a8829104e38e43fc8291011e040412180af0ce6375204bc055105200f437686e90d6e04cc86689e90d661ca498f818f1f2a1a2c1458f3d02b6015404b88f304ee026c089966301a904ce37686e91da21adc1cb83f9007a1b9c02a826710523754080407980aa175c752867d016a20a201ec6eb0dd21b9c37686b70d6a01542408079027220a401e817902661c8c0cf92cf1da20e5c08083f91472068e0a782fc833f1fe415880550902209c8668e2b033e06643098673190e2a8402082fc833f38ac02a815f29560e44174415f80aa16b409f82ae829b08c484f4133807a05e4374807909020154414882702721bb435b8729029a4334047815f026605d60e6809082bf12040adc0550106067a099c62b0d6a1acc04b92d702b604cc88c8484829b3b441cb8399020205c475f841e807b1ba403c86eb0902015441487f90562209c1488e3902721b9c37686b30daa06c4c11814d0592488c315803d02be0b94b148c8f2c4e5d5c07b933d0caa056cac3415f8c560b241489823036203dc8f893990202085a01ec0550902209c14898230daa1adc7ca81db2c4e00f4ba18183050204020a6c291304606c41e982b32f2a589c3948f95224504e6240805502ea04e422788268273015403c8175027206c424086d5029a1ba437386ed0c2601d417487f90fda068c71c83b50592488c8aa84712642057c23d815b0286072c2ba819b035f00140d3c01716b1057e04b862b09a201d43f186130dd61ba437386ed03de26b47158ed702be13ac1f28df91bea07e46f6415f82be103c2b4811483471204309805500f205d409c81b10daa053435b81a305960acc0cc83d104a65d0c0f641a383621bac35b87290702025c96b8ebf02b63e54ba18db707d104e6240813882eb01e40ba808307f9067e129809082eb05d40bcc48105920f820bac14d0d6e1bb437481a31c560fd41f980ef00f206fc37586e702ea040404c82fd05fe097c1c88f1b06a6054c79590231d2605e4812417589020fb20a6c07909021bac37480550c4a324c414407989021ba437686b700aa05340c88079033e068c0c781750c26114441341a3944a0e5c768419f80f2053424080550273114c41340798322053424086e90dce1bb435b86b500f2083c30982050fda04e47688403031b1bfc33941398c2601541fc810d05fa04e41b38255243a0e6203cc191029a120437486ed0d6e01541528175031e3b440c6810d020220945f5807883231204a31418d89021ba437686b700aa3b441cb839b0daa5c448d790ec82eb120437586e90dda1adc02a817500ea4c7c75292232e861ca40bdc19904aa02420bac48102b3015418a414d829a015424082510dd21bb435b86b500ba02cc41483e7263e063c08d414d80aa120412886e90dda488c08d809100aa120412886e70dda1adc0b79743232e5a642dc8314828b0bec8034141a45e0fcc3be413d970a3d5a096c67d0319046678883a11e01043e84b8f63074241f2060c339006a03045c282fb1fda0fcc1998f1282170b0c1ab40cb876e0aa411640c1867200d47778c8b1d620e847748af507e6030411683b7035d030615481ae806b0be4183803481770154107825100b2012c07c8bac809701546098b4d2d8a0dba01ad077006a3d6c3f790730dc20d6c83587ef20e60efc0258ea2806b1fbc83986e10742)))) (q (q (ReplayFast.packedGroup 6 0x3deba9872503c21c3c167408d800600f400581050fe61fe43f680c3020201c43fb80f501c200c40478097015e3c6c768805d01ee088c08587250e1e0b3c764813502aa0232085c1050fda002c3f987f900e21fdc07a80e1007a03dc02a882728963b44404818f0006030c080803101a2324c27b855e8063025c76880310216019c07b40f5820a030c080800b0fe61fe401e800301ea025c768805501ee05ec085c7290062034401240f580aa00f400180f52366042a07ac08301e900c6393872901a200c207ac03d020a030c08087f300160ff453e8fca818704143f9800b00e203bc04b808f1da21fb43fc87f7007a017402a86131baa209c4b280f723e228e4165809905fa0bfc0a781531e360df403390252242030c07a4071801604143f98097011e1fb43fc803d00e202243094071807a015441381050fe6002c15289e90202025c0478ed10fda1fe401e800300ba04542fa87b1101e01c43a082850cc205b445e8299025204941b24115a45e06541528097011e3b4440a81152e9209043a0828501a219840b688bd0456089cc5c8298822b48bc04b808f1da20174010870d0e1e04540e782cf0e5218ac0ba9542822b056c7684105807a0fb207bc055020903463158623031d02c60b8802d0ae206c410d409b80aa095408d406780ba3c6c108403b80aa094c6f240318d7e550cba1808e805b3b442b88363036204c2012c1b3035a0a6200dd57f0986166c02e803b0316019c00d400b805a009404d803d311a002c8c68159073500b606880f7102220341488691013609ac16182ad004a0c3c185833f05560b1401e8055105206d43f987f9020200c4058811507a6139c18b925b0a920a1c891802c822b01742fb86070ae205740d884fd2b4e0624a3a40b18006017407b8709004a1a4404d803d00aa20a408087f90c3a00840da80310fe62044406829104d60ab418782c50b2a13c40b8857106c605740d881bb12d2094403c82090cc202c414b836503ad03de1488691013609ac012803d000601540ac8075042e1fe4084912501ee045c2ca84eb0d7e5d0c1cd811502e6600c25a4117878a15c208ac03d013600940ac80750fe63a9407b80550522042489282170d220b0c1568003072e58345e4859509d6550c03c80dd0c5903de01e809b004a056403a80550522042489287f90fe6085c34882c3055a0c3c185833f05560b14001805d022e2f2407b81272e860e6c009801902e6286408a866102ce119428582510166455c097c07901b9049e0128291007a026c0ac810900060b14155830b061e0ab416180750fe601548928117078a2f2410b869104d61afc1c9872509ce049c4b480590325049e02a97b304a201e40b3836524d1045e14881590212085c03a869120aa0e5c2b886bf0e4a139c8918ea5005a028c2334109902a608c75e4025807a0154012882881ef04241298354805b0154093402581360094023988d055a000c4aa8177061e0aac132803d0e3200b44b4816b0202015407b8117000a049c1de802f024a1e940508b13082e16d45f8412784a23ee47d383311f3104960028055077a00bc7a580a0822f040402a8125022e2e72016c09b02020094023988d055a000c4aa8177061e0aac01e8055021600b406e412580aa2eac5c88b7f0c2e1e941c387c12a460e92085c1b101ef1b541e8402d80aa00b40508509070e41ec8308331208d00b630b89b3001d009601e802505860f9c1f081b1005901365d7874d2d5a2eaa016c2c30e5200c41618e39032d0096068804d002e001404d802d00ea1fcc012803d0d0a2d6403a800505561fcc74c944b07e203dc02a904f215e0d248aa90bc81ef01d4a2587f31d32330c0e18055221a0e1c8aa83492145013604d802d00ea1fcc1558e99004a0c3c01e8055009a0344a2583bd070e41ec85283351e663f8c08540d1807a168a053c1fd014e304486c91132695029eb3190ca809b015401e809b005a01d43f98025014e01343d283872ab6477c7e48c110ba60942026c03d175a029c01e809b005a01d43f980250ff207f429b80792bc245cc2928de90ba649bc251804d15fd029e02a803d013600b403a87f3004a1fe45d584bb00f203e4aad91731bd249bc284804d094500b604d803d02b10096187830b067e0aac16280f7052a3a64053872f05ce2224445888d110e453441f8833005a39dc7b98f5f004a04948b880d11eda146429085291edd00b61558e99061603dc053833f052a20ec18580f7005a0cfc14a82ab1d32029c18782c5024e3ab484490b3024a034428c85210a5242da093c30f074241ec84e9173055a042e1988cc2813700f4001810b057e083c1bd827506a20ce43fb800915ea276414a80f7060e293a01ec00300d611f4127848100ea00f404d83f902320d4457a4119849e01d41fc8266813700f4240806b0136458c19c86c50232049c133411980d60ce403e409b807a11f4241806b0006026c1bd8351052a03dc18383d881ef046475a409b88fa026a01ec24f02c1000e37686e70dd200f4001812f01ee01ac127846f00ea099c1fc8ed104865c8c4ae8f1b015a147c3218015031d0416128809081ef04cc082812f0dd61ba4376811b01ee01e60028079027303e402540f7800604e40d886ed025e1ba40998ed1020a1adc02a84f91792114c1489823027641e411288290572) (q (ReplayFast.packedGroup 6 0x9ea022c3fb0c2500f601e804521560e747be404587460e7c7b5403da06a3d4c1d0901e806f614c1588aa08013002412787f70fda1fe43f98ff31bee37d47c783a3073e3d1c7e680370b7202bc0c18035063e184c2e58d40806f093c1fc8612806b060c158919680131fdc00187ef00123fc47f38fd905760b041548fc31d163e7c1af8146805b1bfc1d48e2a801300840d587f7000600241fc822d07e6001c1db83dc8013093c3fb87f306b606ac029826f0d6a09b40048673006a47c40874021849e184a00fc005003e205c031951516b1007e002801f16b654541788bce803f00142118b588037070c20c977080332b2c0178b128027004c0fe82a0802702ac5a64011a02240bc17d90048017007c002804e8007006c008803d000601544138e3910520a443fc802d0202085c0058109224a0ed40b4846b1706045c82a83170d7e1b1400c86610e4a5a7431584e72732145c1b580868017006c01e8055105200b408082170ff2209c1488e390c5e004c008800b00060174384880d22de455430e872505920b34010808d0ee21dd42618235006e198429382090ad6011406f816509261a8a022c21700aa209c02690c901d20ee42e28045046e095403b8079023e170c1b28a6306da07241b4403780061c24392801b007a38e402a88290ff200b4080861d0ee2130c005862f104e0a4410b801122de0b24046877509a20a3c8aa880d002619740b9831704160ee42e2807324ea139cb7d806504aa0cb403b85c301023cec7a380371e8902060c0812280ef015412a82ef1fba0ccc7d6404d80aa0f8c92d85710bce5a72016c03d00aa20a43fc88271c7218bc00d80110016000c30983f907f60fcc016804d00ba5eeca4f81790f561ebcb4b80e1053e0e0a026c01b007a184c1fd8055104e0a4441487f91c72000c00580110c5e00b433083f900be004c02e8709101a45bc43888f70e4a0b241668021098615ac2ae895b0b4a0592016c61307f2017c1f980550bf616ecb0a848522de0b241ed80e11d9e094409b813a8037004401e800300aa00b400d862f104e38e441482910ff20134309805f032a0fd4a4f85fb0111013601e8011003646840268083007a01544148101007a006c02a82530016004c7db804d0e320d9443380f1042501c64038f7b0721013601e8055003609540058013049a00440c88fb707c6000c4138e3910521b5414887f900ca0d9439280050e1202540458c152f7601dc064401b80260044005803d00aa209c71c88290ff2006c1f383e3056e1ec40268065049a0944033c453029901960c780d100ce16dc649816b09cd013602a803d104e000c008801b07c60f9c15b81910026002c39282410e120254bdd80fa803700f402a88291c72209c31780110016000c03281e303a201c4164801b0e4a0904ba987090e1616dc68b84851c5603841fa82f280370044001803d00aa209c71c882900ca01c41ed82b7059207440f181db03be1fe4148801300161c6408a8081009a16dc0c382b124da006c27384f10646066c407880d020201dc117408182ee017404080a30149020691b96d9030e0442038c1db00aa1c648b783e100b22cd40d7804c80cb00f402a88290026174c38c80e480c351cc5bf404d81fe0f5201dc1b703f60182018c055009900b6009803d00aa48bc4134013807a01548d64011806200443bc9162802300f402a882900620044b0a802d0026433492d83f902021afc0b787ed0fee002c01e800300aa209c71c872501a200ec07081831a820e3201dc0d1231a0504159801a802700b400887f70062002c01e8055002604041fc83f31baa209c01d813103464b3ca3f82f680775f4c0ec814f0171004e01680310022002c01e80030c260e541cb80130d7e1c9c392819910dd00b601880112c2a002c01e80030076496c1cb85710d7e1dec392809b005a020201dc03d00161fdc032803080231fdc018800b007a004401d806582020fe451c8dd4807700f4005801100761fe4018805501a6019404c8827005a1b5405893990c1613bc038816f03e6026a038c055073601c43be98b908a6094a04cc0032b7a0262046c0af011900ee349803a8133002c00880312e86046c01e800300aa094c39280958e122cd44134081a24607c4277962d03a501c6033809a805b0344315809a80230044016806480cf034414c40658016034c01e80310006015441387270e5246348b08bc90e1a5d0c2e28130805b00443fb8031001600f408083f923e23752008c7f90fee00c4005803d00aa00b408083f907e60e3c04c8dd505fa0acc0a786d500ca153c00881b1053100b63f687f70062002c01e800300aa184c069806700e204c401680730101023605b823481031a4c01e861303321fb43fc87f70062002c001805d00aa209ca2084530e1218740408725011a02ca039c693104e1b54039944080cf00f430981990016034c3f687f90062000c02a8067104d0236b9a86c5072606942f0823480e306648cb97430dfe5c6411a40678f621a4404a81b1059e1c3c1e1872502125ecc0688871223100c608287ed00161fcc04780970ff201c43fb80f501c202bc4f480c3020203bc768803d0006017402a8827245e00c4046806701ee02ccc5c80e7219209844798151117a1984288810b022b001406e410b83360cd479a40e780ba49b4073816d2bb5) (ReplayFast.packedGroup 6 0x2e58c8ce70a6e2eba004c0070002040412787f3000a0094008801b0016007c01a8ad7198e00245e540358002040400883f7049e0004080863b003d006e0038001004a038c00880050202093c02a81c107ee118c45c925d02ae006a008c02100020c2c12787ed0fe6017400180550022036406f815d006a1ec402e825102a204dc0a48453092608dc02d9853033a0f9c768877d00dd00d6000801101be008400b800506161fcc01a805d023609341da80cd16b100460008021002e0014185824f0fe6000c02a8255006e046c12683e7076e0b4c01c801116b100de02a824f04aa008400b8005008200d6c29944d16b100960028030803f001402a801b97a24b740504007800e00ca004c3f7000a39fc23188b9188249745de960724da2ed2003c009000a093c06e808b0fe61fe43f687f7049e000400482350032006c00b8005003e00945ac8cd700ba1bfc0ae805508a6001a00fccc70d15006e0028001020200dc5ce8001020200d402a801f0036092a00fc01f011500d600b8005006900de0008017000a0404041803582062d2a00cc05500c5001e0038255125d0026004824f00aa00640188063005e185c4d98c148063093c06e4019849e2eb40008101049e015400c80a1160e00bc016c0c517fd00660048055003214dc031400799ae16dc0dc9441000e0a1cc298de8804f02a4c344019849e015400c8adf2a222c4a004c7f7000208d40048027005605f4045402b849e2eb2013c08b02ee093c040802580aa093c41387f30ff2008400b80050fda175c6f4849724da2d645d980bf08a601b400384c68043001400081010116006c5ce401f8c3203f2006c0550e9a337c69484f9014d00261278177001a1fcc2e9852500121d32008c055104e3324033805d02561afc36283b5018e1dc2006c18501b900260008101049e03c40028055170e2f140d48b98800f027cc11807a8003007c0038009049e1fdc3f98613004203846ea8001043a010416881db06c2062c97e846b21d900063f987f90fda1fdc1278007003e000c00480010042375480580e10c2601141f9802d041a0e8c01385d3004a07941d180e100aa00442e0800d04a60dbc0a8801709fe1d346948d0f036e161c03b9030801b07a402a85db047203cc197805f00564e5c005800d09f24abc3a68bc507ae2efc04296ca804f007c00387f700420024070824f1baa184c02a825104aa04dc013402d83b6465a012c26906950086127801f000e00243fb87ed0ff21fcc3f78021008e00dc012802d0062076c57a40318c2625a40b7840301d62bd2016c2d115e9009601083ad0d661fcc3fc87ef049e184c023802d006e0d6c00187f70012001c00f80010fda01541c8831f006a0d840a88149255e1514201803109fe193c168825105ae0ea40ee81c7022500863f780030fe61fe43fb824f0012001c00f80010fda3a94012804306c200c40104033849e168a018c0430c2601743498205015e0c441634021849e0154004802104a100963f7861300fe030457a83f3077e032c17a843d0602416481b905b1eae3a7c291829b00a202041ef40018c2600040128265006600c406080871c8d00c601985bb0bde184c02a81ab00860d8401882fb02fe0fccb0a810d04a6352c128403180860d840d580330b7617bc30980551b86392c1d08e3f1c7a0efc0b49615021a5edc1284025800203848058d17041a0e8c70982fb1c09007e003824f0fee1fcc00f861307f2009468b8033048e098a012c24f0012007c3f687f90fe6019430983f901121a4c1688096803f007c176801f009e099400387f70ff21fcc0128031010e05fa018c7ed0ff200c434880888063007c3f987ef1d4a093c3f687f900621a4c044403180aa00ec0188017097610dcb56836e804b052c00f40218fe6093c097401f800e093c3fb87ed0ff21fcc30983f9040200f41828e091b7e0222003c0210012093c3fb87ed0ff21fcc001801f004a001c10286930c2601540a7939704aa107c06b803f144a28041b882d507924abc067403f807e0482012c24f003e0814349861300421fb43fc87f3004a00fc044402587ea0fe4349808f1da207dc19082370bee009200fc009049e0154129814f0c2600843fb87ed0ff2000c00f85b71c720224003401f8012093c02a8253029e094430980210fee000c413804b003e06c436a8d57000d012e02a804b0176014a010c009049e1fcc02a8021009a0b4412982510ba60f6c413801f0096014e07c874d00c22eaa00fc005002e007c5a4404d8012013411c824f1471013612786130012093c02a82550286009e97e83e280430024127841f02860084013823925fa03b201dc005003a00ec02540278012093c1f0805504a203c441380bb000a005c06a8203097500261278613004e013400487f70ff21fcc0298087007e3732043c6550b6e098c3f7854d00660f2c04e830703aa08ec72240658632019203fc0c10342058c1d0813c80a7014c12787ed0ff238e40444079856a005c5d140778a3a051427a4027849e184c3fc87ed0012013401380771b9a373c04440778012052c01340739f920a747a14065805a19ca029c0270011013e1fc807e809b002417f824f0fee184c027800905fe1fdc76a804d049e184c3f687f90fe609941268d17011237f41cf8de0809f0fe476a404d849e184c004830904ca))) (q (ReplayFast.packedGroup 5 0x4b430680bd00aa002c5e987cb192a2cea005c08b2d8202fa003c6ff067a38aa001c00508fa11bc24180010012001c001800b2b02041c945818b232a063c2fe80490d2601ac05a80570c7e19f404482148017000c0028007001211f424184810002099c007800b00aa01ac02b807107fe10040c780b5078e20241fc805d00fa09140b58991001a022c26c8b58801700140038055090611f4141800f0006099c1fc800100aa00a400680910f024bfc005400f800a00040048177000e003c02a8481090611f414180110b6e0054001826708020fe403580911bca04741c2971d06e5003e0028015000e000c1338401001211f4241848100d6000434880d701b5000e002800908de120c240806b00021fbc19c800f000605bc8d28969067a02d2007d581020e25a2001c001089a003c004800500d60d6c0238481000e05dc23e846f0006015434887dd01ae02d400a818f30a60f1c0968c870bea527c6d482d700d2022c05f84dd16b100360068c30801f003c002806b090211f4004832915ea0c640c6401180aa008c04982490c1e47fc3e38b5c801b2d6c16c8ae480172d741108ae68013001423e800100ae001423e8483090201ac00481190389002619c8073009e3c8a003c00100e900161f680018002093c5d680550012002a000c05500c6001c00083592c7d0006000800705d2093c3fb87f30c2e00141ac84691172497434c869d0cca048c00682a3177100362bc858117860d1c5dc400b8002001c1748359049e1fdc3fc87f300aa002c002801716ae003456186192c7e11a41b788b924ba1a6434e86650af2081c936939f00f216040de400d804a002e015800b00020404127800d0022002c045400d80aa12ec589861f004d002e0008101049e015401588270016028425d955b01f20164284400b849e00ac00081010fe6004c2e981772a220062003c24f00162eb4003800b034d001e019800b0002001c08087ed001a00ac01081b908a65104b0e8553046d0036018800b80aa0024002800705b60004080824f001a00b400e801b003e002a016c24f0002015400382db001a094415581010fee1fb43fc87f30d22004c2db808d005a04c412683e3076a1dd4084402d8002001c15587f90d221fdc3f6824f002616dc0468101117a5ce410f400d8002040412787f300aa003400985d300b205dc00c9511014222742844019800a01546098f8b17fd004e0028138801b00140008101049e1fcc006801d0cd200040808005049e004c79f400d82ee06142e9800c801300bc03140078012001c05e80010202093c0158019005e19a40098e2c803f2c1c9b38ade803713e4008c5370059) (q (ReplayFast.packedGroup 1 0x22c05f8619005226cc171400b80ae07aa003c009000a1204035847d0002015c241823f02ee0014240806b06721fbc00080b50006001c1c88015031e) (ReplayFast.packedGroup 0 0x240bb80050006001c133847d0002120c240806b00aa002c0568391002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37935 : (runProg 6 (evenMask 217) (s37935,get4 s37935 0) p37935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u64 64),Z7412,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),Z4596,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1501 94),Z5260,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2236 107),Z6298,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z173,Z3505,(R Z7644 u28 28),Z173⟩,⟨Z971,(R (R Z4795 u56 56) u120 120),Z971,Z971⟩,⟨(R u128 (R u94 Z1666 94) 128),Z5463,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 Z2363 109),(R Z6767 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨Z1887,Z5741,Z1887,Z1887⟩,⟨(R u49 Z2577 49),(R Z6982 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4120,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5129 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2054,(R (R Z5871 u56 56) u120 120),Z2054,Z2054⟩,⟨Z2946,(R Z7294 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R Z7445 u28 28),(R u65 Z34 65)⟩,⟨(R Z749 u16 16),(R (R Z4680 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1577 23),(R (R Z5288 u56 56) u120 120),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2269 107),Z6372,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z190,Z3578,(R Z7693 u28 28),Z190⟩,⟨Z1005,Z4857,Z1005,Z1005⟩,⟨Z1756,(R (R Z5505 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u128 Z2477 128),(R Z6808 u28 28),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z360,Z3816,Z360,Z360⟩,⟨(R u94 Z1135 94),Z5027,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨Z2664,(R Z7056 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z525 43),Z4208,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1317 26),(R Z5147 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2088,Z6054,Z2088,Z2088⟩,⟨Z2999,(R Z7317 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,Z7507,(R u65 Z66 65)⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨Z1599,Z5354,Z1599,Z1599⟩,⟨(R u45 Z2311 45),(R Z6456 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z251,Z3633,Z7805,Z251⟩,⟨Z1029,Z4903,Z1029,Z1029⟩,⟨Z1807,Z5682,Z1807,Z1807⟩,⟨(R u113 Z2513 113),(R Z6920 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R u23 Z1157 23),(R (R Z5053 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1988,Z5795,Z1988,Z1988⟩,⟨(R u113 Z2726 113),(R Z7177 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4476,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1395,(R Z5173 u78 78),Z1395,Z1395⟩,⟨Z2175,Z6182,Z2175,Z2175⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7338 u16 16),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R Z7578 u28 28),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5393 u56 56) u120 120),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R Z6562 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z286,Z3688,Z286,Z286⟩,⟨(R u23 Z1046 23),Z4932,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6947,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,⟨(R u23 Z1206 23),(R Z5077 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2028,(R (R Z5833 u56 56) u120 120),Z2028,Z2028⟩,⟨Z2785,Z7232,Z2785,Z2785⟩⟩,⟨⟨Z606,(R (R Z4538 u56 56) u120 120),Z606,Z606⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5204 u56 56) u120 120),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2217 43),(R Z6252 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3151 109),(R Z7373 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3238 128),Z7419,(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R (R Z4608 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1554 94),Z5266,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2240 107),Z6306,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z177,Z3521,(R Z7650 u28 28),Z177⟩,⟨(R Z985 u87 87),Z4805,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u128 Z1670 128),Z5476,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z344,Z3761,Z344,Z344⟩,⟨Z1114,Z5004,Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R (R Z5748 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6994 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,(R Z4144 u78 78),Z500,Z500⟩,⟨(R u26 Z1257 26),(R Z5133 u78 78),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2062,Z5972,Z2062,Z2062⟩,⟨(R u60 Z2960 60),(R Z7299 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z7449 u28 28),(R u1 Z38 1)⟩,⟨Z758,(R (R Z4695 u56 56) u120 120),Z758,Z758⟩,⟨(R u23 Z1581 23),Z5298,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u107 Z2275 107),Z6406,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z7721,(R u65 Z221 65)⟩,⟨Z1017,(R (R Z4864 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1771,(R (R Z5659 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2483,(R Z6843 u28 28),Z2483,Z2483⟩⟩,⟨⟨Z369,Z3858,Z369,Z369⟩,⟨(R u94 Z1139 94),Z5034,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7066 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z532 43),Z4236,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5151 u78 78),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R Z2099 u120 120),Z6072,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7324 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7523 u28 28),(R u65 Z70 65)⟩,⟨Z822,Z4739,Z822,Z822⟩,⟨Z1605,Z5362,Z1605,Z1605⟩,⟨(R u109 Z2315 109),Z6484,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,⟨Z1033,(R Z4910 u78 78),Z1033,Z1033⟩,⟨(R u107 Z1827 107),(R (R Z5694 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z6925 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨(R u23 Z1161 23),(R Z5061 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1992,Z5805,Z1992,Z1992⟩,⟨(R Z2755 u56 56),(R Z7186 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4484,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1404,(R Z5181 u78 78),Z1404,Z1404⟩,⟨Z2179,Z6218,Z2179,Z2179⟩,⟨(R u45 Z3115 45),(R (R Z7343 u16 16) u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z141,Z3462,(R Z7592 u28 28),Z141⟩,⟨Z906,(R Z4766 u78 78),Z906,Z906⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5408 u56 56) u120 120),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),Z6646,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3708,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1078,Z4946,Z1078,Z1078⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6960,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z4048,Z429,Z429⟩,⟨Z1213,(R Z5081 u78 78),Z1213,Z1213⟩,⟨Z2035,Z5842,Z2035,Z2035⟩,⟨Z2827,Z7242,Z2827,Z2827⟩⟩,⟨⟨Z610,Z4568,Z610,Z610⟩,⟨Z1466,Z5214,Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R Z6264 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7383 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3246 128),Z7427,(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4628,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5271,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6322,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z182,Z3563,Z7665,Z182⟩,⟨Z990,Z4838,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5487,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6781,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3765,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1127,Z5011,Z1127,Z1127⟩,⟨(R u109 Z1930 109),Z5756,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z6999 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4156 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1293,(R Z5138 u78 78),Z1293,Z1293⟩,⟨(R Z2075 u56 56),(R Z5990 u28 28),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2978,(R Z7304 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z7475,(R u1 Z42 1)⟩,⟨Z773,Z4707,Z773,Z773⟩,⟨Z1585,Z5305,Z1585,Z1585⟩,⟨(R u45 Z2300 45),Z6426,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3614,(R Z7750 u28 28),(R u65 Z231 65)⟩,⟨Z1021,(R (R Z4872 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1778,Z5666,Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3862,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1149 23),Z5041,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1976,(R (R Z5779 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z7110,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4277,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1383 u28 28),(R Z5159 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6120,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3044 107),(R Z7328 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,Z7542,(R u1 Z91 1)⟩,⟨(R Z826 u78 78),Z4746,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1614,Z5371,Z1614,Z1614⟩,⟨(R u109 Z2320 109),Z6506,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z270,Z3660,Z270,Z270⟩,⟨Z1037,(R Z4916 u78 78),Z1037,Z1037⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨Z2522,(R Z6929 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z394,Z3885,Z394,Z394⟩,⟨(R u23 Z1165 23),(R Z5065 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1996,Z5810,Z1996,Z1996⟩,⟨Z2759,Z7196,Z2759,Z2759⟩⟩,⟨⟨Z594,(R (R Z4497 u56 56) u120 120),Z594,Z594⟩,⟨Z1410,(R Z5186 u78 78),Z1410,Z1410⟩,⟨Z2203,(R Z6238 u16 16),Z2203,Z2203⟩,⟨(R u45 Z3125 45),(R (R Z7354 u16 16) u28 28),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z161,Z3467,Z7610,Z161⟩,⟨Z932,Z4772,Z932,Z932⟩,⟨Z1656,Z5443,Z1656,Z1656⟩,⟨(R u45 Z2337 45),(R Z6721 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1093,Z4954,Z1093,Z1093⟩,⟨Z1875,(R (R Z5728 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6968,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1238,(R Z5086 u78 78),Z1238,Z1238⟩,⟨Z2044,(R (R Z5853 u56 56) u120 120),Z2044,Z2044⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7253 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z614,(R (R Z4574 u56 56) u120 120),Z614,Z614⟩,⟨(R Z1490 u30 30),Z5220,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2227 107),(R Z6276 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z3195 128),(R Z7388 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3294 128),Z7432,(R u65 Z28 65)⟩,⟨Z724,Z4648,Z724,Z724⟩,⟨Z1573,Z5276,Z1573,Z1573⟩,⟨(R u43 Z2249 43),Z6344,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z186,Z3570,Z7685,Z186⟩,⟨Z996,Z4847,Z996,Z996⟩,⟨Z1742,Z5498,Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6796 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1131,Z5020,Z1131,Z1131⟩,⟨Z1943,(R (R Z5764 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2628,Z7032,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1304 u90 90),(R Z5142 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2080,(R Z6038 u16 16),Z2080,Z2080⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R Z7310 u16 16) u28 28),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨Z808,(R (R Z4716 u56 56) u120 120),Z808,Z808⟩,⟨(R u23 Z1589 23),Z5312,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2307 45),Z6440,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R Z7759 u28 28),(R u65 Z239 65)⟩,⟨Z1025,(R (R Z4894 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1782,Z5672,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6913,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨(R u23 Z1153 23),(R (R Z5047 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1983,Z5788,Z1983,Z1983⟩,⟨(R u113 Z2718 113),Z7160,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4297 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1389,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7333 u16 16) u28 28),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,Z7571,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1622 u87 87),Z5382,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2324 109),(R Z6550 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z276,Z3680,Z276,Z276⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨Z1850,Z5707,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z6936 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z398,Z4004,Z398,Z398⟩,⟨Z1201,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1201,Z1201⟩,⟨Z2021,(R (R Z5824 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2780,(R Z7217 u28 28),Z2780,Z2780⟩⟩,⟨⟨Z602,Z4508,Z602,Z602⟩,⟨Z1445,Z5196,Z1445,Z1445⟩,⟨(R u43 Z2210 43),(R Z6246 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3141 109),(R (R Z7358 u16 16) u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z165,Z3495,Z7630,Z165⟩,⟨(R u23 Z941 23),(R (R Z4780 u56 56) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u94 Z1662 94),Z5453,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2357 109),Z6762,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3722,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1098,Z4961,Z1098,Z1098⟩,⟨Z1880,Z5736,Z1880,Z1880⟩,⟨(R u113 Z2558 113),Z6974,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z463,Z4104,Z463,Z463⟩,⟨(R Z1248 u87 87),(R (R (R Z5098 u56 56) u78 78) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2049,Z5862,Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7281,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u94 Z1497 94),Z5253,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2232 107),(R Z6282 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7401 u28 28),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R Z7413 u28 28),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z4600,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,Z5261,Z1518,Z1518⟩,⟨(R u107 Z2237 107),Z6300,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z174,Z3506,(R Z7646 u28 28),Z174⟩,⟨Z982,Z4801,Z982,Z982⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R Z5469 u56 56) u120 120),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R Z2381 u78 78),(R (R Z6769 u16 16) u28 28),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1107,(R (R Z4998 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1888,(R (R Z5743 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u49 Z2578 49),Z6986,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4124 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1253 u120 120),(R Z5130 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2056,Z5903,Z2056,Z2056⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7295 u16 16),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R Z3313 u124 124) 128),(R Z7446 u28 28),Z35⟩,⟨Z750,Z4688,Z750,Z750⟩,⟨Z1578,Z5290,Z1578,Z1578⟩,⟨(R u107 Z2270 107),Z6386,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z191,Z3579,(R Z7694 u28 28),Z191⟩,⟨Z1008,Z4858,Z1008,Z1008⟩,⟨Z1768,Z5508,Z1768,Z1768⟩,⟨(R u128 Z2478 128),Z6814,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z363,Z3817,Z363,Z363⟩,⟨(R u94 Z1136 94),Z5028,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1962,(R (R Z5770 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2670,(R (R Z7058 u16 16) u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z528 43),Z4214,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u26 Z1327 26),(R Z5148 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2090,Z6058,Z2090,Z2090⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7320 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3392,Z7508,(R u65 Z67 65)⟩,⟨Z813,Z4734,Z813,Z813⟩,⟨Z1601,Z5358,Z1601,Z1601⟩,⟨(R u45 Z2312 45),Z6464,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z256,Z3635,Z7806,Z256⟩,⟨Z1030,(R Z4904 u78 78),Z1030,Z1030⟩,⟨(R u107 Z1815 107),(R (R Z5683 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z6921 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u23 Z1158 23),Z5056,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1989,Z5797,Z1989,Z1989⟩,⟨Z2731,(R (R Z7178 u16 16) u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),Z4477,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1397,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1397,Z1397⟩,⟨Z2176,Z6186,Z2176,Z2176⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7339 u16 16),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z7584,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5398,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6564 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z289,Z3690,Z289,Z289⟩,⟨(R u23 Z1056 23),(R (R Z4933 u56 56) u120 120),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1861,(R (R Z5713 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2531 49),(R Z6949 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z403,(R (R Z4034 u56 56) u120 120),Z403,Z403⟩,⟨(R u23 Z1207 23),(R Z5078 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2029,(R (R Z5834 u56 56) u120 120),Z2029,Z2029⟩,⟨(R Z2786 u120 120),Z7234,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z607,(R (R Z4540 u56 56) u120 120),Z607,Z607⟩,⟨(R (R Z1462 u90 90) u124 124),Z5206,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2218 43),(R (R Z6254 u16 16) u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3158,(R Z7374 u16 16),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3241 128),Z7421,(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z4616,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1560 94),Z5267,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2241 107),Z6308,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z178,Z3524,Z7661,Z178⟩,⟨Z986,Z4808,Z986,Z986⟩,⟨(R u128 Z1671 128),(R (R Z5477 u56 56) u120 120),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z347 u87 87),Z3762,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 Z1123 94),Z5006,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u109 Z1918 109),(R (R Z5749 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z6995 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4146 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1258 26),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2064,Z5976,Z2064,Z2064⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7300 u16 16),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R Z7451 u28 28),(R u1 Z39 1)⟩,⟨Z762,(R (R Z4696 u56 56) u120 120),Z762,Z762⟩,⟨Z1582,(R (R Z5299 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u107 Z2277 107),(R Z6410 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7728,(R u65 Z225 65)⟩,⟨Z1018,Z4866,Z1018,Z1018⟩,⟨Z1772,Z5661,Z1772,Z1772⟩,⟨(R u49 Z2490 49),(R Z6844 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z372,Z3859,Z372,Z372⟩,⟨Z1140,Z5035,Z1140,Z1140⟩,⟨Z1970,(R (R Z5775 u56 56) u120 120),Z1970,Z1970⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7072 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4240 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,(R Z5152 u78 78),Z1360,Z1360⟩,⟨(R Z2100 u120 120),Z6086,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7325 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R Z7526 u28 28),(R u65 Z71 65)⟩,⟨Z823,Z4741,Z823,Z823⟩,⟨Z1608,Z5363,Z1608,Z1608⟩,⟨(R u109 Z2316 109),Z6486,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z263,Z3653,Z263,Z263⟩,⟨Z1034,(R Z4911 u78 78),Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5696,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z6926 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3882,Z391,Z391⟩,⟨(R u23 Z1162 23),(R Z5062 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1993,Z5806,Z1993,Z1993⟩,⟨(R Z2756 u56 56),Z7189,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4492,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1407,(R Z5182 u78 78),Z1407,Z1407⟩,⟨Z2196,Z6226,Z2196,Z2196⟩,⟨(R u45 Z3119 45),(R Z7345 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z158,Z3463,(R Z7593 u28 28),Z158⟩,⟨Z921,(R Z4767 u78 78),Z921,Z921⟩,⟨(R u94 Z1652 94),Z5410,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z296,Z3710,Z296,Z296⟩,⟨(R Z1089 u87 87),Z4947,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1869,(R (R Z5721 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z6961 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,(R Z5082 u78 78),Z1215,Z1215⟩,⟨Z2038,(R (R Z5843 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2830,Z7244,Z2830,Z2830⟩⟩,⟨⟨Z611,Z4570,Z611,Z611⟩,⟨(R Z1487 u30 30),Z5216,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2224 43),(R Z6265 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7384 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,Z7428,(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4632,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5272,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u43 Z2246 43),Z6334,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z183,Z3564,Z7669,Z183⟩,⟨Z992,Z4839,Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5490 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6783 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3773,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R (R Z5757 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z7012,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4166 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1296,(R Z5139 u78 78),Z1296,Z1296⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z2989,(R Z7305 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,Z7477,(R u1 Z43 1)⟩,⟨Z774,Z4708,Z774,Z774⟩,⟨(R u23 Z1586 23),Z5306,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7752 u28 28),(R u65 Z232 65)⟩,⟨Z1022,(R (R Z4879 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3863,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1150 23),Z5042,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1979,Z5782,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z7118 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4279,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u28 28),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6124,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7329 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7567,(R u1 Z104 1)⟩,⟨(R Z827 u78 78),(R (R Z4747 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1617,Z5372,Z1617,Z1617⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z271,Z3672,Z271,Z271⟩,⟨Z1038,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1038,Z1038⟩,⟨Z1841,Z5701,Z1841,Z1841⟩,⟨(R u49 Z2523 49),(R Z6930 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z395,Z3886,Z395,Z395⟩,⟨(R u23 Z1166 23),(R Z5066 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2017,(R (R Z5812 u56 56) u120 120),Z2017,Z2017⟩,⟨(R Z2760 u56 56),Z7198,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z596,(R (R Z4498 u56 56) u120 120),Z596,Z596⟩,⟨Z1411,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1411,Z1411⟩,⟨Z2204,(R Z6240 u16 16),Z2204,Z2204⟩,⟨(R u109 Z3134 109),(R (R Z7355 u16 16) u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z162,Z3488,Z7614,Z162⟩,⟨(R Z933 u90 90),Z4773,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u128 Z1658 128),Z5446,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 Z2338 45),Z6723,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨(R Z1094 u87 87),Z4955,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,Z5730,Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z6969,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1239,(R Z5087 u78 78),Z1239,Z1239⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7255 u28 28),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z615,(R (R Z4575 u56 56) u120 120),Z615,Z615⟩,⟨(R u94 Z1493 94),Z5221,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2228 107),(R Z6277 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7393 u16 16),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3300 128),(R Z7434 u28 28),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R (R Z4660 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1574 23),Z5280,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6350,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z187,Z3572,(R Z7689 u28 28),Z187⟩,⟨Z999,Z4849,Z999,Z999⟩,⟨Z1745,(R (R Z5499 u56 56) u120 120),Z1745,Z1745⟩,⟨(R (R Z2459 u16 16) u64 64),Z6801,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z356,Z3800,Z356,Z356⟩,⟨(R u94 Z1132 94),Z5021,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1949,Z5766,Z1949,Z1949⟩,⟨(R u60 Z2636 60),(R Z7053 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),(R Z5143 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2082,Z6042,Z2082,Z2082⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7312 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7497,(R u65 Z63 65)⟩,⟨Z809,(R (R Z4718 u56 56) u120 120),Z809,Z809⟩,⟨(R u23 Z1590 23),(R (R Z5323 u56 56) u120 120),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2308 45),Z6442,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z244,Z3619,(R Z7764 u28 28),Z244⟩,⟨Z1026,Z4896,Z1026,Z1026⟩,⟨Z1784,Z5674,Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z6917 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z383,Z3873,Z383,Z383⟩,⟨(R u23 Z1154 23),Z5049,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1984,Z5790,Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z7173 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4298 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1391,(R Z5170 u78 78),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7335 u16 16),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z7573,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1624 u87 87),Z5384,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2325 109),(R Z6552 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z277,Z3682,Z277,Z277⟩,⟨Z1042,Z4925,Z1042,Z1042⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z399,Z4012,Z399,Z399⟩,⟨(R u23 Z1202 23),(R Z5071 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2022,(R (R Z5828 u56 56) u120 120),Z2022,Z2022⟩,⟨(R Z2781 u120 120),Z7223,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z603,Z4512,Z603,Z603⟩,⟨Z1447,Z5197,Z1447,Z1447⟩,⟨(R u43 Z2212 43),(R Z6248 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),(R (R Z7360 u16 16) u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z166,Z3496,(R Z7633 u28 28),Z166⟩,⟨(R u23 Z954 23),Z4782,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u94 Z1663 94),Z5456,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2358 109),(R Z6764 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3733,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1099,(R (R Z4962 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1884,Z5737,Z1884,Z1884⟩,⟨Z2574,Z6978,Z2574,Z2574⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4108 u56 56) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5101 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2050,(R (R Z5864 u56 56) u120 120),Z2050,Z2050⟩,⟨(R u113 Z2934 113),Z7285,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4586,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1498 94),(R (R Z5254 u56 56) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2233 107),(R Z6286 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u94 Z3202 94),Z7406,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3236 u64 64),Z7416,(R u1 Z18 1)⟩,⟨(R u109 Z660 109),Z4604,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1547 94),Z5263,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2238 107),Z6302,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z175,Z3512,(R Z7647 u28 28),Z175⟩,⟨(R Z983 u87 87),Z4802,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1668,Z5473,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨Z1108,Z5001,Z1108,Z1108⟩,⟨Z1889,Z5745,Z1889,Z1889⟩,⟨(R u49 Z2579 49),Z6988,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4126 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1254,(R Z5131 u78 78),Z1254,Z1254⟩,⟨Z2058,(R Z5966 u16 16),Z2058,Z2058⟩,⟨(R u60 Z2958 60),(R Z7296 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R Z3314 u120 120) 128),(R Z7447 u28 28),(R u1 Z36 1)⟩,⟨Z752,Z4692,Z752,Z752⟩,⟨Z1579,(R (R Z5294 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u107 Z2272 107),Z6402,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R Z7695 u28 28),(R u1 Z195 1)⟩,⟨(R Z1014 u28 28),Z4860,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1769,Z5653,Z1769,Z1769⟩,⟨(R u128 Z2480 128),(R Z6819 u28 28),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1137,Z5030,Z1137,Z1137⟩,⟨Z1964,Z5772,Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7062 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4216,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R Z5149 u78 78),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨Z2093,(R Z6062 u28 28),Z2093,Z2093⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7321 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,Z7510,(R u65 Z68 65)⟩,⟨Z820,Z4735,Z820,Z820⟩,⟨Z1602,(R (R Z5359 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2313 109),Z6466,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z258,Z3639,Z7815,Z258⟩,⟨Z1031,(R Z4906 u78 78),Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R (R Z5689 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R (R Z6922 u16 16) u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z388,Z3879,Z388,Z388⟩,⟨(R u23 Z1159 23),(R Z5057 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1990,(R (R Z5798 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2734,(R Z7181 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4479,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1398,(R Z5178 u78 78),Z1398,Z1398⟩,⟨Z2177,(R Z6194 u28 28),Z2177,Z2177⟩,⟨Z3105,(R Z7340 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R Z7589 u28 28),(R u65 Z130 65)⟩,⟨Z883,(R Z4763 u78 78),Z883,Z883⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5403,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),Z6620,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3694,Z292,Z292⟩,⟨(R u23 Z1057 23),Z4935,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1862,Z5715,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6951,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z404,(R (R Z4036 u56 56) u120 120),Z404,Z404⟩,⟨(R u23 Z1209 23),(R Z5079 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2032,Z5837,Z2032,Z2032⟩,⟨Z2787,Z7236,Z2787,Z2787⟩⟩,⟨⟨Z608,Z4556,Z608,Z608⟩,⟨(R Z1464 u124 124),Z5207,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2221 43),(R (R Z6256 u16 16) u28 28),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7375 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3242 128),Z7423,(R u65 Z22 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4620,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5268,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨Z2242,(R Z6310 u28 28),Z2242,Z2242⟩⟩,⟨⟨Z179,Z3525,Z7663,Z179⟩,⟨(R Z988 u87 87),(R (R Z4809 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5483,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z348,Z3763,Z348,Z348⟩,⟨Z1124,Z5007,Z1124,Z1124⟩,⟨(R u109 Z1924 109),Z5752,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R Z6996 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4148 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1270,(R Z5136 u78 78),Z1270,Z1270⟩,⟨Z2067,Z5978,Z2067,Z2067⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7302 u16 16),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7462,(R u1 Z40 1)⟩,⟨Z764,Z4704,Z764,Z764⟩,⟨(R u23 Z1583 23),Z5301,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2294 u124 124),Z6418,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R Z7744 u28 28),(R u65 Z226 65)⟩,⟨Z1019,Z4867,Z1019,Z1019⟩,⟨Z1774,Z5663,Z1774,Z1774⟩,⟨(R u49 Z2491 49),(R Z6846 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3860,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u94 Z1141 94),(R (R Z5038 u56 56) u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z7097 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4248,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1381 u28 28),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2101 u120 120),Z6094,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3041 107),(R Z7326 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z87,Z3401,(R Z7527 u28 28),Z87⟩,⟨(R Z824 u78 78),Z4743,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1610,Z5368,Z1610,Z1610⟩,⟨(R u109 Z2317 109),(R Z6494 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z267,Z3654,Z267,Z267⟩,⟨Z1035,(R Z4913 u78 78),Z1035,Z1035⟩,⟨(R u107 Z1830 107),Z5697,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),(R Z6927 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z392,Z3883,Z392,Z392⟩,⟨(R u23 Z1163 23),(R Z5063 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1994,(R (R Z5807 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2757 u56 56),Z7190,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z592,Z4494,Z592,Z592⟩,⟨Z1408,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1408,Z1408⟩,⟨Z2201,(R Z6234 u16 16),Z2201,Z2201⟩,⟨(R u45 Z3121 45),(R Z7349 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z159,Z3464,(R Z7595 u28 28),Z159⟩,⟨(R Z930 u90 90),Z4768,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u94 Z1653 94),(R (R Z5413 u56 56) u120 120),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2335 45),Z6694,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3713,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1090 u87 87),(R (R Z4948 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1870,Z5723,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6963,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1218,(R Z5083 u78 78),Z1218,Z1218⟩,⟨Z2041,(R (R Z5848 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2834 u120 120),(R Z7250 u28 28),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z612,Z4572,Z612,Z612⟩,⟨(R Z1488 u30 30),Z5217,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2225 43),(R Z6266 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z7385 u16 16),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,Z7429,(R u65 Z26 65)⟩,⟨(R Z696 u30 30),(R (R Z4636 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z5273 u56 56) u120 120),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u43 Z2247 43),Z6336,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z184,Z3566,Z7676,Z184⟩,⟨Z993,Z4844,Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5493,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6788,Z2435,Z2435⟩⟩,⟨⟨(R Z352 u87 87),Z3793,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 Z1129 94),(R (R Z5017 u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u109 Z1936 109),Z5760,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2616 113),Z7024,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4168 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1301 u90 90),(R Z5140 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2077,Z6034,Z2077,Z2077⟩,⟨(R Z2993 u124 124),(R Z7307 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7484,(R u1 Z44 1)⟩,⟨Z775,(R (R Z4713 u56 56) u120 120),Z775,Z775⟩,⟨(R u23 Z1587 23),(R (R Z5308 u56 56) u120 120),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2305 45),Z6434,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7755 u28 28),(R u65 Z233 65)⟩,⟨Z1023,(R (R Z4885 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1780,(R (R Z5668 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6907 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R u23 Z1151 23),(R (R Z5043 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1981,(R (R Z5784 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R Z7131 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4294,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1387,(R Z5164 u78 78),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6140,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3047 u124 124),(R Z7330 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R Z7568 u28 28),(R u65 Z115 65)⟩,⟨(R Z829 u78 78),Z4749,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1619 u87 87),Z5377,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2322 109),(R Z6538 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z272,Z3675,Z272,Z272⟩,⟨Z1039,(R Z4919 u78 78),Z1039,Z1039⟩,⟨Z1847,(R (R Z5703 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6933,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z396,Z3976,Z396,Z396⟩,⟨(R u23 Z1167 23),(R Z5067 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2018,(R (R Z5813 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2768,(R Z7205 u28 28),Z2768,Z2768⟩⟩,⟨⟨Z597,(R (R Z4499 u56 56) u120 120),Z597,Z597⟩,⟨Z1412,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1412,Z1412⟩,⟨Z2205,(R Z6242 u16 16),Z2205,Z2205⟩,⟨(R u109 Z3137 109),(R (R Z7356 u16 16) u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z163,Z3489,Z7623,Z163⟩,⟨(R Z934 u90 90),Z4774,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u45 Z2339 45),(R Z6732 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3719,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨Z1877,Z5733,Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6971,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,⟨Z1241,(R Z5090 u78 78),Z1241,Z1241⟩,⟨Z2047,(R (R Z5858 u56 56) u120 120),Z2047,Z2047⟩,⟨(R (R Z2838 u87 87) u120 120),Z7276,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z616,(R (R Z4576 u56 56) u120 120),Z616,Z616⟩,⟨(R u94 Z1494 94),Z5247,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2229 107),(R Z6278 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3198 128),(R Z7395 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3306 128),Z7438,(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R (R Z5281 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u43 Z2251 43),Z6352,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z188,Z3574,(R Z7690 u28 28),Z188⟩,⟨Z1001,Z4854,Z1001,Z1001⟩,⟨Z1754,Z5502,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z6804,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z357,Z3810,Z357,Z357⟩,⟨Z1133,Z5023,Z1133,Z1133⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨(R u60 Z2648 60),(R Z7054 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4188 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1315 26),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,Z6046,Z2084,Z2084⟩,⟨(R Z2997 u90 90),(R Z7315 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R Z7502 u28 28),(R u65 Z64 65)⟩,⟨Z810,(R (R Z4720 u56 56) u120 120),Z810,Z810⟩,⟨Z1591,Z5352,Z1591,Z1591⟩,⟨(R u45 Z2309 45),Z6450,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z247,Z3620,(R Z7766 u28 28),Z247⟩,⟨Z1027,(R (R Z4899 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R (R Z5676 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z6918 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z384,Z3874,Z384,Z384⟩,⟨(R u23 Z1155 23),Z5050,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1985,Z5791,Z1985,Z1985⟩,⟨(R u113 Z2720 113),(R Z7175 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,(R (R Z4299 u56 56) u120 120),Z559,Z559⟩,⟨Z1393,(R Z5171 u78 78),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6174,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7336 u16 16),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,Z7574,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5388,Z1625,Z1625⟩,⟨(R u109 Z2326 109),(R Z6554 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z283,Z3683,Z283,Z283⟩,⟨(R u23 Z1044 23),Z4926,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1856,Z5709,Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,⟨(R u23 Z1203 23),(R Z5072 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2025,Z5830,Z2025,Z2025⟩,⟨(R Z2782 u120 120),Z7227,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z604,Z4534,Z604,Z604⟩,⟨Z1456,Z5198,Z1456,Z1456⟩,⟨(R u43 Z2213 43),(R Z6249 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3147 109),(R Z7371 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z167,Z3498,Z7639,Z167⟩,⟨Z960,Z4793,Z960,Z960⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5459,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 Z2360 109),(R Z6765 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1101,Z4965,Z1101,Z1101⟩,⟨Z1885,Z5738,Z1885,Z1885⟩,⟨Z2575,Z6979,Z2575,Z2575⟩⟩,⟨⟨(R u26 Z471 26),Z4114,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5127 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2051,(R (R Z5865 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z7288,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4588,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1499 94),Z5256,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2234 107),(R Z6288 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,Z7409,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z7417,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R (R Z4606 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1549 94),(R (R Z5264 u56 56) u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2239 107),Z6304,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z176,Z3517,(R Z7648 u28 28),Z176⟩,⟨(R Z984 u87 87),Z4804,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u128 Z1669 128),Z5475,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z341,Z3760,Z341,Z341⟩,⟨Z1111,Z5002,Z1111,Z1111⟩,⟨Z1890,Z5746,Z1890,Z1890⟩,⟨(R u49 Z2587 49),(R Z6993 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,(R Z4142 u78 78),Z489,Z489⟩,⟨(R u26 Z1255 26),(R Z5132 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,(R Z5968 u16 16),Z2060,Z2060⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7297 u16 16) u28 28),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z7448 u28 28),(R u1 Z37 1)⟩,⟨Z753,(R (R Z4693 u56 56) u120 120),Z753,Z753⟩,⟨(R u23 Z1580 23),Z5296,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u107 Z2273 107),Z6404,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,Z7706,(R u1 Z200 1)⟩,⟨Z1016,Z4863,Z1016,Z1016⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R u128 Z2481 128),Z6824,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨(R u94 Z1138 94),(R (R Z5032 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1965,Z5773,Z1965,Z1965⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7065 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4233,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z5150 u78 78),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R Z2096 u120 120),Z6070,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3015 43),(R (R Z7322 u16 16) u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,(R Z7512 u28 28),(R u65 Z69 65)⟩,⟨Z821,Z4736,Z821,Z821⟩,⟨Z1604,Z5361,Z1604,Z1604⟩,⟨(R u109 Z2314 109),Z6478,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z261,Z3641,Z7821,Z261⟩,⟨Z1032,(R Z4909 u78 78),Z1032,Z1032⟩,⟨(R u107 Z1819 107),Z5693,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6924 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z389,Z3880,Z389,Z389⟩,⟨(R u23 Z1160 23),(R Z5058 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1991,(R (R Z5803 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2754,(R Z7184 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z589 u28 28),Z4480,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1403,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1403,Z1403⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨(R u45 Z3108 45),(R Z7341 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z139,Z3460,(R Z7590 u28 28),Z139⟩,⟨(R u26 Z894 26),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5404 u56 56) u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2332 45),Z6638,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3707,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1067,Z4936,Z1067,Z1067⟩,⟨Z1866,Z5716,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,⟨Z1212,(R Z5080 u78 78),Z1212,Z1212⟩,⟨Z2034,(R (R Z5839 u56 56) u120 120),Z2034,Z2034⟩,⟨(R u23 Z2807 23),(R Z7238 u28 28),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨(R (R Z1465 u90 90) u124 124),Z5211,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z6262 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7379 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3244 128),(R Z7424 u28 28),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z4624,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R Z1567 u90 90) 94),Z5269,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u43 Z2243 43),(R Z6312 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z181,Z3546,Z7664,Z181⟩,⟨Z989,Z4812,Z989,Z989⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5484 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3764,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 Z1126 94),(R (R Z5008 u56 56) u120 120),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u109 Z1925 109),Z5755,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6997 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4152 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1292,(R Z5137 u78 78),Z1292,Z1292⟩,⟨(R Z2074 u56 56),Z5984,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u26 Z2965 26),(R Z7303 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z7470,(R u1 Z41 1)⟩,⟨Z772,Z4705,Z772,Z772⟩,⟨Z1584,(R (R Z5303 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2299 45),Z6422,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7746 u28 28),(R u65 Z227 65)⟩,⟨Z1020,Z4870,Z1020,Z1020⟩,⟨Z1775,Z5665,Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z6885 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3861,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1144,Z5040,Z1144,Z1144⟩,⟨Z1973,Z5778,Z1973,Z1973⟩,⟨(R u49 Z2688 49),(R Z7108 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4252,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1382 u28 28),(R Z5156 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2102,Z6118,Z2102,Z2102⟩,⟨(R u107 Z3042 107),(R Z7327 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7529 u28 28),(R u1 Z89 1)⟩,⟨(R Z825 u78 78),Z4745,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1611,(R (R Z5369 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u109 Z2319 109),(R Z6496 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z269,Z3656,Z269,Z269⟩,⟨Z1036,(R Z4915 u78 78),Z1036,Z1036⟩,⟨Z1833,(R (R Z5698 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2521 113),(R Z6928 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z393,Z3884,Z393,Z393⟩,⟨(R u23 Z1164 23),(R Z5064 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,⟨(R Z2758 u56 56),(R Z7192 u28 28),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨Z1409,(R Z5185 u78 78),Z1409,Z1409⟩,⟨Z2202,(R Z6236 u16 16),Z2202,Z2202⟩,⟨(R u45 Z3124 45),(R Z7351 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z160,Z3465,Z7608,Z160⟩,⟨(R Z931 u90 90),Z4769,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5414 u56 56) u120 120),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 Z2336 45),(R Z6715 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1091 u87 87),Z4950,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,Z5727,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z6967,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1227 u56 56),(R (R (R Z5084 u56 56) u78 78) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2043,(R (R Z5849 u56 56) u120 120),Z2043,Z2043⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7251 u28 28),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z613,(R (R Z4573 u56 56) u120 120),Z613,Z613⟩,⟨(R Z1489 u30 30),(R (R Z5218 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2226 107),(R Z6274 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u94 Z3191 94),(R Z7386 u16 16),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3293 128),Z7430,(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4644,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6342,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z185,Z3569,Z7683,Z185⟩,⟨Z995,(R (R Z4845 u56 56) u120 120),Z995,Z995⟩,⟨Z1731,(R (R Z5495 u56 56) u120 120),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6794,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨(R u94 Z1130 94),Z5019,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1939,Z5762,Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z7031,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,(R Z4172 u78 78),Z512,Z512⟩,⟨(R Z1302 u90 90),(R Z5141 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2079,(R Z6037 u16 16),Z2079,Z2079⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7308 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z7489,(R u1 Z45 1)⟩,⟨Z776,(R (R Z4715 u56 56) u120 120),Z776,Z776⟩,⟨Z1588,(R (R Z5309 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,(R Z7757 u28 28),(R u65 Z237 65)⟩,⟨Z1024,(R (R Z4890 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1781,Z5671,Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z6911,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z381,Z3866,Z381,Z381⟩,⟨(R u23 Z1152 23),Z5045,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1982,(R (R Z5785 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2714 113),(R Z7135 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4296,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,(R Z5166 u78 78),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6160,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z3066 60),(R Z7332 u16 16),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,Z7570,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4750,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1620 u87 87),(R (R Z5378 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2323 109),(R Z6542 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z273,Z3677,Z273,Z273⟩,⟨Z1040,(R Z4920 u78 78),Z1040,Z1040⟩,⟨Z1849,(R (R Z5704 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6934,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z397,(R Z3980 u78 78),Z397,Z397⟩,⟨(R u23 Z1168 23),(R Z5068 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2020,(R (R Z5819 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2777,Z7215,Z2777,Z2777⟩⟩,⟨⟨Z599,(R (R Z4500 u56 56) u120 120),Z599,Z599⟩,⟨Z1444,(R Z5192 u78 78),Z1444,Z1444⟩,⟨Z2206,(R Z6244 u16 16),Z2206,Z2206⟩,⟨(R u109 Z3139 109),(R (R Z7357 u16 16) u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z164,Z3491,Z7628,Z164⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨(R u128 Z1660 128),(R (R Z5450 u56 56) u120 120),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),(R Z6754 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z309,Z3721,Z309,Z309⟩,⟨Z1096,Z4958,Z1096,Z1096⟩,⟨Z1879,(R (R Z5734 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R Z6972 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1244,(R Z5091 u78 78),Z1244,Z1244⟩,⟨Z2048,(R (R Z5859 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z617,Z4582,Z617,Z617⟩,⟨(R u94 Z1495 94),Z5248,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2230 107),(R Z6280 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u94 Z3199 94) 128),Z7399,(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7440,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),(R (R Z4678 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,Z5287,Z1576,Z1576⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6356,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z189,Z3575,(R Z7691 u28 28),Z189⟩,⟨Z1002,(R (R Z4855 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1755,(R (R Z5504 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u128 Z2475 128),Z6806,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨Z1134,(R (R Z5025 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨(R Z2651 u56 56),(R Z7055 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4190,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1316 26),(R Z5146 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,Z6050,Z2086,Z2086⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7316 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z7504,(R u65 Z65 65)⟩,⟨Z811,Z4732,Z811,Z811⟩,⟨(R u23 Z1592 23),Z5353,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2310 45),(R Z6454 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z249,Z3632,Z7799,Z249⟩,⟨Z1028,(R (R Z4900 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u43 Z1802 43),Z5679,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),(R Z6919 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨(R u23 Z1156 23),(R (R Z5052 u56 56) u120 120),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1987,(R (R Z5792 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R Z7176 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z565,(R (R Z4356 u56 56) u120 120),Z565,Z565⟩,⟨Z1394,(R Z5172 u78 78),Z1394,Z1394⟩,⟨Z2155,Z6176,Z2155,Z2155⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7337 u16 16),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z7576,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5391,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u109 Z2327 109),(R Z6556 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z285,Z3684,Z285,Z285⟩,⟨(R u23 Z1045 23),Z4927,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1858,Z5711,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6946,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,⟨(R u23 Z1204 23),(R Z5076 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2026,Z5831,Z2026,Z2026⟩,⟨(R Z2784 u120 120),(R Z7228 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R Z1460 u90 90),Z5203,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2214 43),(R Z6250 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3150 109),(R Z7372 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z172,Z3500,Z7641,Z172⟩,⟨Z970,Z4794,Z970,Z970⟩,⟨(R u94 Z1665 94),(R (R Z5460 u56 56) u120 120),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2361 109),(R Z6766 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z330,Z3739,Z330,Z330⟩,⟨Z1102,Z4992,Z1102,Z1102⟩,⟨Z1886,(R (R Z5739 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6980,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5128 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2053,Z5868,Z2053,Z2053⟩,⟨Z2942,(R Z7293 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),Z4592,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1500 94),Z5258,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2235 107),Z6296,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3232 u64 64),Z7411,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37935 ok37935)
