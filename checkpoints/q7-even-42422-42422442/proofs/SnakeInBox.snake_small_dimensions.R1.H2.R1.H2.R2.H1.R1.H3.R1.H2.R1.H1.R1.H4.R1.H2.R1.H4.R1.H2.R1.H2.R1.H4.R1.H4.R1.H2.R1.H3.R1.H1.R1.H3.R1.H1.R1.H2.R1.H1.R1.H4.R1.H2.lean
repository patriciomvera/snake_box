import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 9371756720948718764056) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 9372026952319524274228) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 104463000387596) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 3277173) (lf 92919001325703) (lf 92919001325703)) (node (lf 15771984011) (lf 954862082686615580) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 7600959383852160712768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 1062950677867495480) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14027071629) (lf 11274838056) (lf 14027071629) (lf 14027071629)) (node (lf 134702591025301) (lf 7084360459103108497438) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 950340894631034892) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 127554758180906) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560971784) (lf 918839888039215168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 7379562412976084877352) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 14966833214) (lf 1843421) (lf 1843421)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 1324080283297005574) (lf 8855274908481676066840) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13758980235) (lf 131954281152576) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 900822184887795740) (lf 16040583339) (lf 16040583339)) (node (lf 114912858317001) (lf 9371873836529263165504) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452495) (lf 6789149506826970382372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 139648580960286) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 1004392886789505044) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164280) (lf 16375513136) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 927853686511222860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 8855355982071061905448) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1099008065611399276) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 918817894920978456) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 123159127523406) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 97866467393556) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5167620109) (lf 1144003925751349272) (lf 5167620109) (lf 5167620109)) (node (lf 11289668610479358230546) (lf 1008916274136809500) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906966728) (lf 8265096218100487585864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 8707691955289546227748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 900806794946347038) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 134154579869812) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 129754720993336) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 10200776728) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 123157382692916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 1080950779503951900) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 7600923351756606799930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1044925284241702948) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171591) (lf 131954482479132) (lf 1171591) (lf 1171591)) (node (lf 29140480991253) (lf 1144030862041055260) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 1008922872817385556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 8707691956389057855526) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256524826167014998022) (lf 15033983072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126004372998013082) (lf 102265856147496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728715) (lf 14161362986) (lf 1728715) (lf 1728715)) (node (lf 17114718399) (lf 130855843250256) (lf 17114718399) (lf 17114718399))) (node (node (lf 8191210140627843104918) (lf 7600770210677578252312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 864790092555223092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 738678309214519308) (lf 7047258181) (lf 7047258181)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 112162668904506) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3424633) (lf 11342520453) (lf 11342520453)) (node (lf 7315267627) (lf 1144013269854748700) (lf 7315267627) (lf 7315267627)) (node (lf 62127843434573) (lf 900825486644019264) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324303) (lf 15570567272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114358739894408) (lf 900827139132686376) (lf 114358739894408) (lf 114358739894408)) (node (lf 1098979476296319124) (lf 8855247890182446678046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728663) (lf 116007872364556) (lf 1728663) (lf 1728663)) (node (lf 1103514964915290292) (lf 11945787440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88520954929289) (lf 1008913531800387648) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 8265006128515753967656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 14966980688) (lf 794719) (lf 794719)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 7600923333064909127704) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 1044923084413141012) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 104465014505614) (lf 1080966172666970140) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178595529) (lf 8855446067257749012544) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 93469494558756) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 918841538447507508) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308769138242388008) (lf 837756400163045406) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120901705) (lf 1062965520469164052) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 1062957271447273520) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1008922871206674499) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8855364989270316662824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 738678308946083848) (lf 15101272273) (lf 15101272273)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 8265096191712208519192) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 123159530176596) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 7674674278363839266836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112159649513604) (lf 107214463729692) (lf 112159649513604) (lf 112159649513604)) (node (lf 133603213615283) (lf 927853678659469340) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 1008916275747618888) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 114360215797796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 8855446048566051340318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 1004403882979688484) (lf 1007691) (lf 1007691)) (node (lf 2007277) (lf 8707800052675719594040) (lf 2007277) (lf 2007277))) (node (node (lf 1279072873654468620) (lf 918817891967795224) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 93467615510536) (lf 1892547) (lf 1892547)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 900812289282998300) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 864793391090106426) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 93469226172458) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695887) (lf 810737553727979550) (lf 1695887) (lf 1695887)) (node (lf 64325255864357) (lf 131949449314332) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 1144037459111116896) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 16107724912) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 113260972589096) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 679984) (lf 1663131) (lf 1663131)) (node (lf 2089153) (lf 134156257230956) (lf 2089153) (lf 2089153))) (node (node (lf 10805829785) (lf 6641584554839210524696) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 936836692819181580) (lf 7315693605) (lf 7315693605)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 131951596797976) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262138234951729288) (lf 131953878499386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342651529) (lf 3539321) (lf 11342651529) (lf 11342651529)) (node (lf 3288637453) (lf 13690830876) (lf 3288637453) (lf 3288637453)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 936856485370658884) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1543675923) (lf 954855490918711336) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 14966423564) (lf 2023623) (lf 2023623)) (node (lf 8523800679) (lf 1044936275599491120) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307817394325) (lf 918844288233209928) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926222979120) (lf 7527172394363048755240) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 15839518828) (lf 1843423) (lf 1843423)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 864774699392434200) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 139651399532616) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487591464) (lf 90169885884436) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 837753098071392280) (lf 11476885643) (lf 11476885643)) (node (lf 130854635749518) (lf 954868679756480540) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085556937) (lf 9372026958916594040896) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1062939679261065252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 1080971125033140276) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 7600923336363444011038) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564368585) (lf 14966587440) (lf 14564368585) (lf 14564368585)) (node (lf 8255332411) (lf 7674674294856513683506) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 1080987068958376032) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 1080956277599633448) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1044923083607834632) (lf 843877) (lf 843877)) (lf 3375385))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 1080947481506611224) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 131956428636256) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255299691) (lf 129752305074196) (lf 8255299691) (lf 8255299691))) (node (node (lf 1215988393071165446) (lf 107215269134364) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1089973376486105250) (lf 954876376337989660) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 64327135043605) (lf 8855365009061525962828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 134151425392676) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087049461892) (lf 13826023502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610995) (lf 98967321215016) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827037) (lf 1004417077119418404) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 129755123646526) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 1080947480969052184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 8855274923874838855732) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044928033423917192) (lf 92367030124572) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100948774286038799349235726) (lf 7600977394952135344186) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144652) (lf 114359947362352) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722761) (lf 900827138461597726) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740197) (lf 7379454321087469649950) (lf 101716973740197) (lf 101716973740197)) (node (lf 778263) (lf 122604673695752) (lf 778263) (lf 778263)) (node (lf 66528306045013) (lf 11408900138) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13745439023113) (lf 1597560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432213954964701214) (lf 11275272232) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6510321749) (lf 127558314950704) (lf 6510321749) (lf 6510321749)) (node (lf 1974465) (lf 8560226106682844512324) (lf 1974465) (lf 1974465))) (node (node (lf 15100813471) (lf 8855193843688383250456) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 8855355988668131672116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3195187)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 7379535382582227583000) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 112163071557696) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1044913185855242254) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819194023) (lf 16107044892) (lf 12819194023) (lf 12819194023)) (node (lf 12396644407632502292552) (lf 7822347334334842257472) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16175194319) (lf 1071984265401319528) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 107213658980392) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 116558836432926) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 122605076348942) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 13959299120) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119309428072601) (lf 1080973874818842696) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115624272032) (lf 8855337967672552390696) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843297) (lf 16376389748) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 93468420816916) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1946263563) (lf 1008913529116033048) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446953) (lf 1144019866924613660) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948557) (lf 8855355999663247949896) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 9002812838871671652388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83417800140907063963435012) (lf 12483584058) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532881048) (lf 864777997927317534) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564270233) (lf 1826976) (lf 14564270233) (lf 14564270233)) (node (lf 2056379) (lf 104465953177656) (lf 2056379) (lf 2056379))) (node (node (lf 12550660251) (lf 1144046257687216240) (lf 12550660251) (lf 12550660251)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 918821190502694940) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 139654083887216) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 765702107344224292) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 116561319460892) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 1144027563506122780) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 8855392031758801862734) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145169) (lf 828753594659766310) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 8264952085320225423400) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1004403883113906214) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 129755526299716) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521357615247) (lf 86871619387416) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 7600923348458071916596) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245))) (node (node (node (lf 9740205152083657170948) (lf 3457393) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1400875) (lf 864790088797028380) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1008908579166224442) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 134151156957232) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026924169) (lf 86869471944734) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573477) (lf 756691606870229022) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 1004410478170505224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724904574675183108148) (lf 8707691958588081111082) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 7527109343968265453608) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820701) (lf 14966784056) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 303139) (lf 7379508360984463310872) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 9371900851529957670964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 828739301008605196) (lf 16443613413) (lf 16443613413)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 102264782405656) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 1144013269855305780) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 107761535320076) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 1008905279020367900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 12751994942) (lf 1957999) (lf 1957999))) (node (node (lf 14027071625) (lf 13087604776) (lf 14027071625) (lf 14027071625)) (node (lf 134702322458773) (lf 7379508364282998194206) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 122606285062156) (lf 1777815) (lf 1777815)) (node (lf 16443547829) (lf 129753781469226) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929301) (lf 927847087293972544) (lf 88520954929301) (lf 88520954929301)) (node (lf 1144019871287689374) (lf 7527136365566029725736) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 14161576004) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324114368224616482) (lf 9371783742546483036184) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893197963) (lf 12885884992) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 134149948997646) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 918836583665713180) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 8265096213702441074752) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 91270471270436) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 7379535385880762466334) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 116008409235476) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 1044939574134423600) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822186296669536392) (lf 1080976073842098252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1099008066416705644) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 9371864807339775852568) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 131955220676686) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 7674647256766074994708) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797112474035109892) (lf 1143997876692082712) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920815357093109794) (lf 1080973869248479260) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 696403) (lf 8855392028460266979400) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 9002839860469435924516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (node (lf 67623924949035) (lf 9371846796239801221150) (lf 67623924949035) (lf 67623924949035)) (node (lf 680011) (lf 1004393987374891044) (lf 680011) (lf 680011)) (node (lf 16846250171) (lf 134152767569976) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279038238836817932) (lf 837753097467166744) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 131953475846196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 6789149491433807593480) (lf 1876131) (lf 1876131)) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 810740295393411100) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 7822284280641524072506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1098968479770247204) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 10939727900) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 1080987063388209180) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 9372026969911710318676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 16107044899) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 105564391079976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 14966669354) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104910) (lf 8855148807692109463576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453641) (lf 9371810779537410097204) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 765699906978791436) (lf 7047258149) (lf 7047258149)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 3557105701) (lf 113259898847256) (lf 3557105701) (lf 3557105701)) (node (lf 8560262142083443769540) (lf 113262180548666) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 130851279847436) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 3449251) (lf 13490004101) (lf 13490004101)) (node (lf 2885984269) (lf 12482723868) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412361) (lf 9371846814931498893376) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 15839002732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114359947870348) (lf 918841537642201128) (lf 114359947870348) (lf 114359947870348)) (node (lf 9002839869819446395028) (lf 810734802398773278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827015) (lf 122604942131212) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 1044932977064558640) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 1080969474624847936) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 8855301938875533361192) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 15570985064) (lf 778319) (lf 778319)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 7822284261949826400280) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162629) (lf 123158724870216) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 1062937482922655764) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (node (lf 130854635782310) (lf 1144016568389681180) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027448521) (lf 1008911877701107776) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 828752495148138532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944596496389) (lf 1008905279020367907) (lf 15944596496389) (lf 15944596496389)) (node (lf 11511308765289616048152) (lf 9371783745845017919518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5973286937) (lf 122606553661476) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 1044949469739221040) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080612379) (lf 1008922877850550356) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 9371900844932887904296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 87970057420808) (lf 15101272225) (lf 15101272225)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 8855392002071987912728) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 131955623329876) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110232232) (lf 9002839851673342902292) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 1008918473160097820) (lf 133602810945683) (lf 133602810945683)) (node (lf 1990867) (lf 9371954905720602493000) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 127554355527716) (lf 16175194349) (lf 16175194349))) (node (node (lf 810731505810817156) (lf 13690830883) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 1008893186003435550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 14161313828) (lf 614427) (lf 614427)) (node (lf 2007261) (lf 8707908139066776682552) (lf 2007261) (lf 2007261))) (node (node (lf 10478164980977407000588) (lf 927825091356753944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 7379535397975390371892) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 828737101985349640) (lf 1892515) (lf 1892515)) (lf 3440927))) (node (node (node (lf 40133852209159) (lf 3342697) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160329) (lf 927833887449874460) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 7527172404258653405242) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 11409817642) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 10940039198) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 139646433427484) (lf 64325255864341) (lf 64325255864341)) (node (lf 974937) (lf 122606285029384) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 8560226090190170095654) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 983075) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 116559507521576) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 1728560) (lf 2056347) (lf 2056347)) (node (lf 17114734817) (lf 8707908142365311565886) (lf 17114734817) (lf 17114734817))) (node (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1062937482385784844) (lf 7852564549) (lf 7852564549)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 10201530392) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 12483231802) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 8707601871202370748430) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 7315267621) (lf 13825064988) (lf 7315267621) (lf 7315267621)) (node (lf 62127843418185) (lf 8855355995265201438784) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1062957274937262148) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 954870334661230632) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 109961766567966) (lf 35737953542185) (lf 35737953542185)) (node (lf 1630359) (lf 1098994316951322636) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 1062950674377408560) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094446217) (lf 927851487487967304) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575609) (lf 7600959370658021179432) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 15973638254) (lf 1827023) (lf 1827023)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 9371810764144247308312) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 113263388508236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 7674584206371291693076) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 1008911876090232860) (lf 4362477609) (lf 4362477609)) (node (lf 132505178579145) (lf 1144019866925072448) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 6789203550022498926628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465157) (lf 107214464286772) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 7822284265248361283614) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 97867272970290) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 9002839868166017318962) (lf 2089211) (lf 2089211))) (node (node (lf 3959676955) (lf 123158389522528) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 1062937482117349384) (lf 876645) (lf 876645)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 9372026936926361485336) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 15033368672) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 130851816718356) (lf 7449960491) (lf 7449960491))) (node (node (lf 1216014781350232070) (lf 109964249595932) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1089970077883973778) (lf 1008919572671741980) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 8707745998485074772004) (lf 16175177961) (lf 16175177961))) (node (node (lf 954862087250813060) (lf 14227767331) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 7084360464600666636328) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 1044957720103157796) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 130854635290686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399830) (lf 83570937004056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 837768494790950964) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3342703) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8560118005452542083208) (lf 1144006672784883740) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 8265060181606887161914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 127554087092272) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805698701) (lf 927831144039825438) (lf 10805698701) (lf 10805698701)) (node (lf 101716973740181) (lf 7822176178857304195102) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 1004403881100640264) (lf 974919) (lf 974919)) (node (lf 66528306044981) (lf 1044928579018031146) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 31337759301641) (lf 17046683683) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575611) (lf 139649252048936) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 134154579509296) (lf 6510321741) (lf 6510321741)) (node (lf 1843393) (lf 8781695128555888640080) (lf 1843393) (lf 1843393))) (node (node (lf 12953329817) (lf 756688308335345688) (lf 12953329817) (lf 12953329817)) (node (lf 99135164195684672269221896) (lf 918833288083767348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 747674507178983436) (lf 16443580645) (lf 16443580645)) (lf 3309875)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 7527109335172172431384) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 113262583201856) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 101164599672846) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 11476983951) (lf 983068) (lf 11476983951) (lf 11476983951)) (node (lf 12396716465226540220488) (lf 8265069192104676802624) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773485263) (lf 1071986464424575084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 12080021539) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 123155906297886) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288981) (lf 14161133582) (lf 6510288981) (lf 6510288981)) (node (lf 66528440393785) (lf 15570108464) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119309428007049) (lf 109964249989192) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1062965523287736382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 8265042148516679974936) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114897932) (lf 13691191372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 9932505108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143932939) (lf 1080971123154092056) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369155863667154984) (lf 918844280247222300) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101206729) (lf 7822347338732888768584) (lf 15101206729) (lf 15101206729)) (node (lf 62129722499121) (lf 101166076067876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840614172431630340) (lf 12482797626) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 7527172388865490616350) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627771322520) (lf 122608298491966) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114816755) (lf 107764488110136) (lf 17114816755) (lf 17114816755))) (node (node (lf 12550627475) (lf 1144046259834699888) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 112162266251316) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 927828389891653660) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 17046683768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 90170691289124) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171595) (lf 123156241842204) (lf 1171595) (lf 1171595)) (node (lf 31339638579237) (lf 1008922871206674460) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 8855446074954330406990) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 11140464678) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910023) (lf 15033172003) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 8855247895680004816936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827019) (lf 14161330214) (lf 1827019) (lf 1827019)) (node (lf 17114816759) (lf 130855037943876) (lf 17114816759) (lf 17114816759))) (node (node (lf 105014166282395) (lf 7084261376612771282968) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 7822284277342989189172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 10268778631) (lf 3482023) (lf 10268778631) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 900818886352863260) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 9371954898024021098554) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 11946688562) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14027071631) (lf 86869472206878) (lf 14027071631) (lf 14027071631)) (node (lf 134702322573461) (lf 9371702681051725103134) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 1044957718224109576) (lf 1777875) (lf 1777875)) (node (lf 13724918087123332661300) (lf 104465013653546) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10330573028832560988180) (lf 900822190994817082) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819325087) (lf 8264979106917989695528) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1044957721445335096) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 319523) (lf 7527082313574408159256) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 1008905280631341108) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 9395634188) (lf 15906676933) (lf 15906676933)) (lf 3277113))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 105565599039546) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3375481) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288686629) (lf 1080962874132037660) (lf 3288686629) (lf 3288686629)) (node (lf 44535523156041) (lf 8265042170506912530496) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 13154648132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87970460827784) (lf 837761900606865448) (lf 87970460827784) (lf 87970460827784)) (node (lf 828761849185206420) (lf 7527082316872943042590) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (node (lf 16443416757) (lf 130853293113386) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 7600923341861002149928) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 14966882372) (lf 1810645) (lf 1810645)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 7379562404179991855128) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 139650862661696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 10738630676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 16040583335) (lf 954865381221548060) (lf 16040583335) (lf 16040583335)) (node (lf 14027448525) (lf 8855392024062220468288) (lf 14027448525) (lf 14027448525)) (node (lf 17114718415) (lf 8560036937906308562980) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 7527109338470707314718) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 14161182740) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 1062953972912341040) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576584) (lf 1008919579315667022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 7822347321140702724136) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 76974940848136) (lf 15101305041) (lf 15101305041)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 927825094175735832) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 13825409102) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461608) (lf 9002812830075578630164) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 1144021517937393688) (lf 13758472331) (lf 13758472331)) (node (lf 11289920812058490978322) (lf 109959216431132) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 679955) (lf 9371900862525073948744) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 104464611000356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834533905444192282) (lf 918821193455861790) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007699) (lf 1004396186398179364) (lf 1007699) (lf 1007699)) (node (lf 2056437) (lf 7674728341350577111096) (lf 2056437) (lf 2056437))) (node (node (lf 10478164980977407000588) (lf 864774695634042904) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 12080578612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 11274616860) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898083468) (lf 8265006138411358617658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 11141382182) (lf 16846250155) (lf 16846250155))) (node (node (lf 1302671) (lf 13087211548) (lf 1302671) (lf 1302671)) (node (lf 64324987412501) (lf 123153356161052) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 1080987063925211232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 114360350015526) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 16107462768) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 109962437656616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 116010825220144) (lf 1728667) (lf 1728667)) (node (lf 2089201) (lf 130857453863016) (lf 2089201) (lf 2089201))) (node (node (lf 8191210140627843072142) (lf 711652312061558808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 87970325856268) (lf 7852630117) (lf 7852630117)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 116558433779736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315218469) (lf 12885426204) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434569) (lf 7600977398250670227520) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 15973220462) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114359947870344) (lf 927833893154439208) (lf 114359947870344) (lf 114359947870344)) (node (lf 1098977826827436180) (lf 9371756724247253647390) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023647) (lf 950360685840629772) (lf 2023647) (lf 2023647)) (node (lf 8121147507) (lf 12348489776) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520954912905) (lf 1080971125838446656) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 864783495485456424) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 15571083368) (lf 1040479) (lf 1040479)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 8265006119719660945432) (lf 15503515783) (lf 15503515783)) (node (lf 44535388872717) (lf 131954818023496) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 6567779561946705330196) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 130853293572238) (lf 918839882200645660) (lf 130853293572238) (lf 130853293572238)) (node (lf 15101206735) (lf 9371954901322555981888) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946257) (lf 11006246948) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 1008905279020490804) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703145) (lf 7379562407478526738462) (lf 106115288703145) (lf 106115288703145)) (node (lf 8120901657) (lf 122606687879206) (lf 8120901657) (lf 8120901657)) (node (lf 8523833451) (lf 1099008059235991600) (lf 8523833451) (lf 8523833451))) (node (node (lf 1946378259) (lf 1080980471888609364) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115943859833552900) (lf 1008898683561574440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101206689) (lf 828750301493657608) (lf 15101206689) (lf 15101206689)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 954846691940007960) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960662733) (lf 14228062292) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992018976014504) (lf 114359142055956) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43432789794827) (lf 1597468) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213598867) (lf 1080976068271767580) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 9372026963314640552008) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 129753378816036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954846693886673028) (lf 13690830915) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 9371954882630858309662) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 14966620196) (lf 1007643) (lf 1007643)) (node (lf 1941725) (lf 107764890763326) (lf 1941725) (lf 1941725))) (node (node (lf 1279072873654419468) (lf 954846689523630104) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912860231) (lf 7527109350565335220276) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 9127198728) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 1008898681950502940) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556239) (lf 7600959380553625829434) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584194661) (lf 1310768) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706439) (lf 13087522846) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 92369580261406) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 1004392885984198664) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 8707908129171172032550) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 711652314142883974) (lf 1335416) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956063) (lf 123156577386536) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1826864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114734785) (lf 8781695118660283990078) (lf 17114734785) (lf 17114734785))) (node (node (lf 123705863954585) (lf 7379454317788934766616) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 900818889574252596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 738667307924226060) (lf 7852564517) (lf 7852564517)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 139648178307096) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560262142083443753096) (lf 139650460008506) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 93468018163726) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3219847) (lf 13490266249) (lf 13490266249)) (node (lf 7315267597) (lf 14227767324) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192781) (lf 918839885153534016) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1044949473497514064) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 1008913530189774888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 112160789856286) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023575) (lf 122606285078542) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 12751192112) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349897) (lf 954873085252239432) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575585) (lf 7822320299542938452008) (lf 12953575585) (lf 12953575585)) (node (lf 2089183) (lf 15973736558) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 7527172385566955733016) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 116561923440716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 8707601874500905631764) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 1080969471201902620) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 7600977402648716738632) (lf 14027432137) (lf 14027432137)) (node (lf 62129856716849) (lf 97867541135396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509573) (lf 1144021519816441908) (lf 46731190509573) (lf 46731190509573)) (node (lf 864792845361676440) (lf 8265006123018195828766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101272265) (lf 122607895838776) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 129754318340146) (lf 2056435) (lf 2056435))) (node (node (lf 10671579283) (lf 1144037463741677664) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 102266661453876) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 10603446300) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793800333) (lf 139653010145376) (lf 121509793800333) (lf 121509793800333)) (node (lf 7181262891) (lf 134150351650836) (lf 7181262891) (lf 7181262891))) (node (node (lf 1216014782356905994) (lf 113260637044764) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 8929061900174174208146) (lf 1080977167783411740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 1008918474770874444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 8707800041680603316260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 7379508369780556333096) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1099000915631702052) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 114362363281476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399822) (lf 1143997876691763224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 7379562419573154644020) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 3260709))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 12080021532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 8265069188806141919290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 129753110380592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026924173) (lf 954870333990141982) (lf 14026924173) (lf 14026924173)) (node (lf 134702591025331) (lf 8264898036627138740254) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 14161084424) (lf 581655) (lf 581655)) (node (lf 66528305913909) (lf 97867943788586) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759285257) (lf 17046986878) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691405471) (lf 7084387486198430908456) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321693) (lf 14161428530) (lf 6510321693) (lf 6510321693)) (lf 139654084690112)) (node (node (lf 15100813465) (lf 98966247473176) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527523827993837576) (lf 8265069185507607035956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477)) (lf 3522869)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 7600896311467144855576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 116561118134336) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 107761669537806) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 16040419495) (lf 17046683676) (lf 16040419495) (lf 16040419495)) (node (lf 12396716473473078771788) (lf 8855365002464456196160) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 17114718443) (lf 1099008062188847212) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403111059) (lf 12080930868) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 131951999451166) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973385289) (lf 14966439950) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 15838576688) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 1144024267454660680) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 7600977385056530694184) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1099000917779185732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 900803496411463704) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 139651667968076) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388457) (lf 1062930883168043028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167489035) (lf 107212585238552) (lf 5167489035) (lf 5167489035)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8265069196502723313736) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 7674674287159932289060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 13087752250) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532782744) (lf 7600959365160463040542) (lf 105565532782744) (lf 105565532782744)) (node (lf 761931) (lf 116011631378500) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 114361557975096) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550627467) (lf 756688302966538264) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 113261777895476) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 954849988058529820) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 7379562422871689527354) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 828752502127525924) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 123158389325852) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 1080980466318344220) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 9371954909019137376334) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255348851) (lf 1044926379994775590) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080563219) (lf 15033720928) (lf 2080563219) (lf 2080563219)) (node (lf 1126004372998078634) (lf 810740299956912168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 1044957720237375526) (lf 2056415) (lf 2056415)) (node (lf 17114816751) (lf 127557308317776) (lf 17114816751) (lf 17114816751))) (node (node (lf 105014166282383) (lf 7379409281792660979736) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 130851011411976) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 11342520455) (lf 3506545) (lf 11342520455) (lf 11342520455)) (node (lf 12550758539) (lf 918833285130780700) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 1144016568390189114) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 12349341752) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805682313) (lf 1144021518340046878) (lf 10805682313) (lf 10805682313)) (node (lf 101716973625493) (lf 98966650126366) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 1062965519663857672) (lf 1827033) (lf 1827033)) (node (lf 16443662549) (lf 107763548586026) (lf 16443662549) (lf 16443662549))) (node (node (lf 84628054252196339615170568) (lf 927843788759089210) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114325179) (lf 8855274917277769089064) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 1062965522885083192) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 9371954894725486215220) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 97865930522636) (lf 15906676901) (lf 15906676901)) (lf 3359035))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 109963645616186) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (node (lf 3288686605) (lf 98964099989532) (lf 3288686605) (lf 3288686605)) (node (lf 53331750412365) (lf 8855337980866691924032) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 13959954512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836692953890952) (lf 900812295390167080) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1098979476296319140) (lf 7600869293167915466782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023635) (lf 1004396184787566604) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 134151828045866) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356228145) (lf 7822284270745919422504) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 14161674320) (lf 1810637) (lf 1810637)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 7527136356769936703512) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 936836693356052500) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 107212584484888) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 1008908577555300380) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 9371900858127027437632) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 6789167521225479897124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15944596496403) (lf 900827139937992756) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511056563710483300376) (lf 7600896314765679738910) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510288921) (lf 14966489108) (lf 6510288921) (lf 6510288921)) (node (lf 13872496542763149099064) (lf 1071961172301299760) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 1008922871206674467) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734143692805) (lf 8265069178910537269288) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101304993) (lf 78074452492296) (lf 15101304993) (lf 15101304993)) (lf 3391763))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 9371873814539030609944) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 139651802185806) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855486620552901755048) (lf 101165002326036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758472325) (lf 107212987154460) (lf 13758472325) (lf 13758472325)) (node (lf 102816485367955) (lf 1144024264971190300) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 8855446071655795523656) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 107763145932836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957909034) (lf 927828392710619166) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 679963) (lf 122606552743972) (lf 679963) (lf 679963)) (node (lf 2056429) (lf 8560226100085774745656) (lf 2056429) (lf 2056429))) (node (node (lf 1279072873654468628) (lf 900803493189877784) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 139650057355316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 864783491727163420) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1071947981517602854) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 139651063988252) (lf 13892837519) (lf 13892837519)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 9372026976508780085344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 127554489745446) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 16107044931) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 112161460944936) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 122607894986800) (lf 2056395) (lf 2056395)) (node (lf 2089185) (lf 130857722298476) (lf 2089185) (lf 2089185))) (node (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 7600959377255090946100) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 10738565132) (lf 7315693637) (lf 7315693637)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 123155503644696) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560226109437932765320) (lf 123157785346106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 10738581518) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315218445) (lf 13422362652) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192783) (lf 7822338327135587500096) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573198) (lf 16375873652) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 114359947853960) (lf 927848736896958504) (lf 114359947853960) (lf 114359947853960)) (node (lf 1098979476296204436) (lf 102265185058846) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826967) (lf 14161117196) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 936849882931986480) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349909) (lf 105564055994432) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669808) (lf 9371810772940340330536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 15839420524) (lf 778271) (lf 778271)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 1035920284480454790) (lf 8855301930079440338968) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162573) (lf 13422755912) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 6789140490831622602772) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 837753097467224088) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782286) (lf 927847081589604380) (lf 130854635782286) (lf 130854635782286)) (node (lf 16174948559) (lf 1080969471739166784) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 1008913530995081268) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 7527136360068471586846) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272277) (lf 122606956314666) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 101167015591986) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378251) (lf 1144030866671910996) (lf 1946378251) (lf 1946378251)) (node (lf 117111747322053) (lf 9371954888128416448552) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 10738532360) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211543))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 1008889887468552216) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301325) (lf 139652204838996) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 105564055535644) (lf 43432789794823) (lf 43432789794823)) (node (lf 837768498751226002) (lf 1144026463994478620) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 8265069198701746569292) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 130852890460196) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087250813074) (lf 13691805772) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 1080950780041494558) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 1004410480049553444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 137455329968348) (lf 114361960628286) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302559) (lf 1008889885857382424) (lf 1302559) (lf 1302559)) (node (lf 5302181895) (lf 7600896326860307644468) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 1044909887320358920) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468516) (lf 1080956277062172700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465414) (lf 8265042167208377647162) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 104464342564912) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892837519) (lf 900809546275553310) (lf 13892837519) (lf 13892837519)) (node (lf 11363716797751741415444) (lf 6862945487022662680606) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 680007) (lf 1004393985495842824) (lf 680007) (lf 680007)) (node (lf 66528306159669) (lf 828755793683021866) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1253401) (lf 983107) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 131952670539816) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 122608700391472) (lf 1810525) (lf 1810525)) (node (lf 1974497) (lf 8781713133058793504830) (lf 1974497) (lf 1974497))) (node (node (lf 12953329823) (lf 8264898033328603856920) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 9371846808334429126708) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613922) (lf 7084387477402337886232) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 9529851918) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315169293) (lf 15033171996) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192777) (lf 9371864829330008408128) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1062977066146562152) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 1080971124227833896) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 113260301500446) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002143725928598) (lf 1004392886386851854) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139654554599654) (lf 13153894448) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 119307817394313) (lf 1008916280780783688) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526433) (lf 8265042157312772997160) (lf 12953526433) (lf 12953526433)) (node (lf 1826975) (lf 16376291444) (lf 1826975) (lf 1826975)) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7600959361861928157208) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 9002749779680795328532) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 918817891968114712) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 105561169854492) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 8265060189303468556360) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 7674647265562168016932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 12482723875) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881064) (lf 8855301933377975222302) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101272217) (lf 1728672) (lf 15101272217) (lf 15101272217)) (node (lf 2056427) (lf 134152364916786) (lf 2056427) (lf 2056427))) (node (node (lf 10671579275) (lf 131954482544752) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 105565196386356) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 738665108900970504) (lf 942183) (lf 942183)) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 16107110512) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 8560226080294565445652) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014782356905990) (lf 116559171977244) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1089973376418857106) (lf 113257751363612) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 9371954907919625748556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177937) (lf 93469628776486) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910035) (lf 14227767363) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 7527082322370501181480) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 122606686961702) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 127556503011396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777367054) (lf 6641539518842936737816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 7527136372163099492404) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 114358336749576) (lf 1597603) (lf 1597603)) (lf 3309861))) (node (node (node (lf 9740205152083657170950) (lf 3408241) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1044936279962452104) (lf 837768490630152220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 113813078204559) (lf 8855446063959214129210) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726093) (lf 130852622024752) (lf 15906726093) (lf 15906726093))) (node (node (lf 10805698697) (lf 1080971123556745246) (lf 10805698697) (lf 10805698697)) (node (lf 99517816152213) (lf 8855193846986918133790) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 14966390792) (lf 974871) (lf 974871)) (node (lf 13724918087124272316468) (lf 101166478721066) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10330428896601853558792) (lf 17046683715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 7379535391378320605224) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 14161477688) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 1008911880453079192) (lf 7084360455804573614104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 927840487338524724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 93467883945996) (lf 15638241445) (lf 15638241445)) (lf 3178809)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8264979098121896673304) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 123158187999296) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 127552879132686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (node (lf 12819193999) (lf 864793387331960860) (lf 12819193999) (lf 12819193999)) (node (lf 12396716473473078771784) (lf 927847084408291392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040943823) (lf 747687701318516772) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 10604183582) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 116009215361044) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 15972810800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969714099905612644488) (lf 1144024269602144328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 8265060171711282511912) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1071984262045827155) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 9371846792941266337816) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 116562057658446) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108474212521) (lf 6789203541226405904404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946263557) (lf 1143997876691820568) (lf 1946263557) (lf 1946263557)) (node (lf 32439150206995) (lf 954873077803057180) (lf 32439150206995) (lf 32439150206995)) (node (lf 16175079633) (lf 8855365006862502707272) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 8560118002699601379364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235091) (lf 12886237248) (lf 117108257235091) (lf 117108257235091)) (node (lf 864792845361676440) (lf 8855337962174994251806) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007709) (lf 127558315409512) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 127555697705016) (lf 17114816699) (lf 17114816699))) (node (node (lf 837756402512576650) (lf 810731499300290584) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172896167502018) (lf 116560312827956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 8707601867903835865096) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 1008893184392282140) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 7527136375461634375738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 11007164452) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 131952334995484) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 116556286296092) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 9372026966613175435342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563207) (lf 15033172035) (lf 2080563207) (lf 2080563207)) (node (lf 1126004372998078618) (lf 9371756729744811786280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826971) (lf 122606955397162) (lf 1826971) (lf 1826971)) (node (lf 17114783983) (lf 129756331606096) (lf 17114783983) (lf 17114783983))) (node (node (lf 8191075032088930599054) (lf 7526983234382605828120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 8855301945472603127860) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 13490004103) (lf 3178869) (lf 13490004103) (lf 13490004103)) (node (lf 15772115115) (lf 927840484519739420) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 7527172407557188288576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 1044936279357980728) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026907785) (lf 11274616867) (lf 14026907785) (lf 14026907785)) (node (lf 134702591025317) (lf 6862999530218191224862) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 1004380791624548364) (lf 1777863) (lf 1777863)) (node (lf 16443662517) (lf 114360618450986) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573028832560988168) (lf 900825489529700416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551866527) (lf 9371783751342576058408) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 14161526846) (lf 15101305037) (lf 15101305037)) (lf 3260675)) (node (node (lf 417827) (lf 8855247886883911794712) (lf 417827) (lf 417827)) (node (lf 128107132035271) (lf 1080962874669400116) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 101164465455116) (lf 16443547845) (lf 16443547845)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p36052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a32862d0c50e3d0d761ae81d2a207192c74451018aae15641af50ff8c461b1287ec0e1021943ee387836b20b543e60e99039071d43de81b838ca1eb214c44b87bf0aea43ce09281c6a1e3032c84a50ef8b12410c86a50ed912e1efc0e350eb81263e9a874c633110d439e043807b0045439637a87228fff225c3ff50e3a0c22212423c89b108e13e2870c7130e2a1762271c53309c5437e3118e7e901f204440750dd914220d643d8834a1b719f425c8460a1b304bc0bd50d7865e067286ac5250aea167a869c6870d7d3e162cb837f1f0943460a384e2a19f14a4866c6230e49166e29184970b35432e30a8646a1933de401150c7895e11fa862c4f307ed430e09681c6a18317dc10b5031a062226285ec597217942fe0da8022a17b0dd47c250bb81d23e5a85cc57520b941de402880d1136216c3e3885920ee074a80ec4c7203942de82e815910ba074c3e7c8110f9d42d673e8e8f05d2397a859c57f096e16ba858c5750a4e41740bd90af90aa42b644587b4a097226c82550ab900a203444d885b0f8e21640e985410b3d40ee81d81d2a06f40dc44c50718b2e0dec7c2502f86f640ba39ed0710f8d1cee39e873b0bb142a6020814b214f006406450a589961cec37450a38b2a1cfc1bf8762a143039c23d509f898e160c271509d898e138a84dc3af09bd4266252841d08b9425e0e49095816e0412849c4c709bd424642d8858a11f195c3649022a11b046c167508b8362071a844c1c7210f41043d950858356056481a81d2a1073e3c0bd508182b2415a83fc3d50a2d41f63e3889b20f720141c650038c1e17c480150798d061b1283bc4ed0b3d41d634e86a30bb141ce097904989864122837c58d20dd41c644d8850a0971634825506f8b3e214444d904b8f8e2264825506d836e03640ef504f8a42130c827506b9efa41a61c5906790b2216c406506582ce008a831c85120c3226c44c505f84fe176282ec5270b3d416e3aa889911364166402838aa0af163c1b481b303a520fe4298f7c904320fc44b88209083222c42050558af2414e261851b09ae41467d28f7ca09f135c0bd904d907e225c3d9504b83a613dc3aa504989ae411e420888b208b1f040e347cd90b61f32821cf9d038d410644b87bea07f1c8c81ec85910b6223a81dc38b20731f1c81bc89b100940d60e390338f8e40c644d87bca05f05947c24fcd8b223f32816c583075e1382815c3230a5a05fa814c0730fb71f6c449878a8c3b187430d8516a003080c30e9000a04f010406447b9911e216c3dc50258be61912811c5f10d01407e102901ea043197480fc0a70505402e058856c8dcb081c372900b045d3f5e103811b05f63f5a80ec57d09c50eb61cd84310759406e2b68f79088a032240dc84f103540660649017888e11642b6501587a6104a809c11b202301040a5500f87aa008a806c39b09a20eaa805c01505ad40261b48afc9eeb081c7ba50078a62145a802c5f10c89400e3648646a003019411748679106219a7ffc1bd0376008a3cbc8950f2d1dde3bb8006844707ec30682229ffb06ec1af47798ef2001a7f3cfe705750f1e1ce8457078d3fee1cd85eb09a20eb23f7c53109c5114e22984430ad91eee44987ee8f131e243dd4ff98ace11827fbc39d078d3fd603285169fe7183c32346f987360eb437c8ff19032220643888809fdf080402182149fa308047e84fcf84023f3a7f6c8930fb53fae100804b0c06086a3efc60f0c891df63be87de9fd3196432d856c9fcf1f6c44987e89fcb08043718601043a00341694fe382260b027f0c39d0096180c1e14fdf8ec21dd27eec39d0096180c1e247ad83f6088a3c1c13b0f061eb27edc65d0d011fc63ee8465912a1fc222fc4650aaa117a7ecc53908251e663cc88179106205a7ebc6e305a93f56100804b0c0608623e9c8830fa53f4e33380b305053f4630086e305aa003410e4fcf859e0b4400685bf04393f362be852f0b5d3f2e44d87c69f93183c7c54fc78c1e190a7e2c5f50c853f0e37182f90e113f06190832313d53efe1928a04882b014c20a4fbd84ea09b42fb86429f7702cc2b64fb989fa13ec05580af0ad93ec63878725071e22244458808967f3ec45788b410c4a2cfa7dbc88d104b21ec4124fb58b2214d425d85ae9f672c0c585862316113ec67d88af90c462bda7d8c6270c522d3a326c6d90c9719342dd864a9f2b08fc1198dbc880b164c7ca43fd880a0ff428b4f4b9f621af435d8f4a9f633c4435b8f129f5f197c3534fad8e861d042ec4fab9f1a079c330c1b7004510563048224881f105427f840e8cbf198432f856c9f5314e40d14fa78a7206927d2c8530c67225c41f46318c6616c43184fa3836e02d27d0c57909aa07147cfc84111161f027cec7bf112e214a7cdc419086920de211848084e7080410182728f0f1e1c41b4f998662051c0d144f189ee13c43aa4f978b260f4420e84a108f53e561e8847e9f271ce43a74f919b82372c1218dce9f1f1f1c44d87b086bb1d543e6885b1145069e0d88348833b069c281819c86b70d742b5835a9f1b05a40da81e69f1717cc3214f89862e0e2a7c3c6770cfe17627c2c1b903c13e0e1cd8497092a0ea27c0c6b10d5a3d8a7bfc19f0342024419b4f7d8b12146c2b8859e9ef7284c611831517893de605280a90ad93dde2e885bd008e08727bac11b05a5) (ReplayFast.packedGroup 6 0x145a7cac04709c9226e219846f105320bc41448978a6641b21dac4c70769225618a9160912715e4824488b8b1242c2444c5892155220e2c7908490f715e483948738b1241da37cc5eb0df121c62cb8faa90df130c7d0486d8a724682435c1b322d121862b8905290bf164c863484f8b1243521d6c5e7075921361908fbe902308f47ca475783fe3f8a20ac2450829168e2998f9883ab163c0ea422183f60882162c5890b450b0e0ff82c4858307fc161427b83fe0b020fec1fd04f50ea61cd83a887570e6c1d544718b1611c226bc4c309ad134e26184d28b4316242d047558b1a1d520e8c58f03a1075e2c781d68ea716343ab44758b1a1d4a239c58b08e911be2c5846e841b162c23941f983f208323fac8110fe91dee441877a8f1f220c3c74779912a1de240ac89510291ea644a87a88fa322543e8484b912a21b2416c87b105913e644584f89057222c4444785912e1e1208ac8970229200e44b882a8a9f226c2a747fd91361ff220dc8030835212640188729077200c4354827900620ea40ec80310391e8e42787a28f27213c3c9480190e220023fdc8710ff51eae43887aa8b73224c2dc477791261dda3d7c89310dd1e6e449879a8b73217c2dc47a790c216e22a7c84b0a9d1e16426854e89f3212427c441b904e106a0b0c7af02c104563d38114800f1e14003477f8efe001a3bdc77b000d46d6387911b8e5e06cc88d51b38c1208960fd82248b3716242cd41d38b1e074a8d8c5270b3b16242ce517d80320b5284dc5310b06426a3acc58d0eb144b62c2912ca1671644859508d8a7245f2372c2072119186e30d86e49ff700d47fd4fc38c023f0a7e8c2f91fa13f9617c8fe4906f164c41b421d8402087210dc20104350efe1ce83be878b0e741e246e989961ba2091c4cd0245085e10082168433080410c421584020852117c203045d16be2c885ae89cf131c27344e1898e1382272c4c709c910961d0842487830e741e043c3873a0f0a23dc59308f50f6e1cf83da85070814141447d8b2611f223cc59308f111fe2c9847e8903164c24047638b2a1d8a16ac20705a90b5e10382d685a7081c16942cf840e0b3a168c20705a107962cb81e483bf165c0ef41e18b2e07820f1c59703c5216e29a885aa14b1c4c8525021840a40827e9c2051fa53e362cb8f8ca35f058c0cf41e78b2e079a8d6c3d10956104a8d5c74908bd46a625a840ca34f171c322512d898e1c04896518185d60bb475d506d8342069409f90e6a0bb165c836485b8b2215fc25885ae90b306ac0e3482190420fc23dac58920ba216442a885b1116223c3da9180a173162485c40d981b2037c01151818a5a0c94036862923014696207840d0be6184c32251a382ca3e122cfc5890b3d468625e8093033e467e2898412a33b14b4192806d0c52466e0bf91998f721c928cbc58f02b2074a8cac579025e422a8c9c48b22ad464624b86c4a1830804860518f86d240ec27687c6a31b40dc1c4518b8c521c928c4c7370e6a17628c3c5590ad61d3a411c88b10451356261812f21163e7c26a5185a15e05da8bfc67922fd1f1642e908b10221f128c1c579025e05dc843908aa303456c0bf517f8ce617628bec16503d2024c0cf517b81ca043287dc58d0e5e43ea8bcc725110a226644d858d11321d528bbd03d0e4945d62ba872f03620dbc837d06f22e713b4275835ca2e307a40b2859701ca04340ef807b010e06d4330516f83d205942cb80e7095e077c2b4869908f945b60b285970ab203940ef516b8202116a8b4c5250e5e0dbc83750a18b2e0f4425590a0a1a314cc8685167818e008a8b2c4c309a9458e0b281e909bf165c1b380e503c90ed626f909b076a1a028b0c12d22bf44d41c8515d825a15e437a904ea1f3163c87c47c78b1e0e3c40288091136222c3e3888903a6456e27b8724a2b34104403515787960fda8aac1f51f69454e1008306a2a30e941f8514f808e05328a1c137038d448e18391430611412609b9048a2170db438783210b1e0564296912322151e06003884f0f0145362ba81ab216f163c85b50d18e0a43428a5c15902f5443e34e86a3221d138e263858509c545261b6838aa28f12f408651458986049426b47bf90a6225c3df81c8a287011c10c5141866e067289fc5390126043c08680a301920114020840d227b144c0cf513b87ee44be41287b6a2572224445912a911b1c94343912f111920be44d882e8303183c3534177830213b40bb502f8b2207b481751398a9a14fc0e3513785ca071a89ac17b215a2022899c4c30a3e04dc37a857909ad426e263909aa05b131c81650678b1243548338f88a2630ec422f512f8d8a21e643d8878a25b0ed426f512b90120e423f7c4c70b0a1c143f75129824a06a40e350d98a424362868c4c70b0a4342893c1650b2e07a40ef81a5034203648934f919dba09647c85127827a439a892c85910b620341c851239136201444287b1071e1c9412b817ea243161c3a7511f825e071a81dc58f2075447626390d0a0730da40ac838b2072415a88dc36f06bb16341ae51098a5a442288cd0e90e45416e2c6905aa22f05240a08022a22b188c1fb50c38362430a889c5850e9d444620e856ca21f1c0437e85d8a07f14947be86f5207d44360a18022a2171f1c44c81d30a9a1d52884c17b0f721c8a883c1370af21bd482451058d0e)) (q (ReplayFast.packedGroup 6 0x221c4228789243529361998a4d13814c662e68708a5d3025497453178a920d2a98ace7b1c4a0b8472f5313949a2a52980ca4d15354bae0da816903c147762b891dca5bb21542cf52c7897a043a8e3c1b5238d476e5268773152d29369638a4d23b61dcc199832d0622283c62492dd02b204b498052c7a58e15d41998773149a10242cf88530c6644cc50652c7a3b60c440ac92b6949b476c1998311149a4b1c509815911154b1e3b98c52a3b74b1c19991db149a1dcc18892eb16964b0444552eba5d6476c1998a4d03de3892963d1db0666284a8edd2eb072e476c3b4831106661dcc50684090dea04dc96353118c5a01cc434c79310d14c3e25e91eea61b06d42b652cf88320832963ca0f258e4b3a985c6eb2211484e28f9212a6131ce41af53078d0e1d62982c1bb05a54c0e0ac8afca60315e48274a4d949a2b7c09889d2949b04b409b8a4ca3b704b471251d582d647527f1c49308320f2c7f151c1892610648e091daa5ff03940f152fd82b2295297dc70f15394be61bb92f781ca079297ac4bb012a14d420952f39802188c5f752f18356465a977c82b0e49446688c84d2a5db173434052eb86660cb40a752e98c8212f420752e3a5c64bac9748ef0a5d70a141488df6a5d30a2c6fd52e39d5a4b8c75452e7850a0a4c78152e5851a3c72971c2871bdd4b8602392df8c02087296ecc490dea2f02204c5250811420e0ac9083232d4b6e0248ff6949314fc2cf44098a3e14b452443ff88120ffc28b52d98c26184428b52d78d4e0ab296ac57109ad3386526852719c14b4e4018438908715dc21c884309ad4afe95f8e8ea5674acc2ce52d18bfa0872967c57124594b361d29164a5971c3c62752c98e4640f42ce52c78e1e2852962c70f18a94b0e296882b215a1c9427b817aa583056458f52bf9cf60b8c72f52bd87a212a420952bb8aea4ae6292927090b315d442c52a18aea4a8442752b7825a222a95ac1b103914ace44c88509f4b3e9489952b1a08220fa0a9c5870cfa116a0a7c153001a053a957c12f11154ab62bc92a11ef94aae25c8108a553153c3de46858a3a476a214c12d063a222a003c3a9103a001a20dc39b20c215e426181b10e5e07142a784750066027421486870d0a106a953c0ef0901410e097857920854a967ce90b8a54704bc2bc90b92543214c8208858a087410c85c503f863a40fa94fc2c90bb14a7637187088947128c23e529b874215b294cc5710b394a5e28a81e6a52b17ec208506f83660dbc397906ea52717f4948c04304394a3e3878722a51b18e431f85d8a517089c13652898cae1762943c6a505614a1639f835ea5070c943128726a503198c2ec527f8a9610e2913c27f06c11a860d992268d371a8434d85d8a4fb17ec1e1527b8c4614a4387858d08320f2c343846f106620d493188a10a8a11d293cc1ab03a50f6e1ed8516905320a421c5277a1d21c7a907c833113e483a931c82b104613e439283f702aa0c44931527589f2227a939c85924e33e742cf526f911e49b6848859ea4d719f433c83c2a4d320ac39152678e7e1d8a932c5110825498e03481a4a4c30f4423c525f8102059c0cf525d8a9210e292dc5010a2a067a92cc56908c117fe2ff83c4a4af0f2c86352558ae2146c24883a523ad494e0718022a3bb477426b5251878a17ec230524f81b2079a926c69910bd492e1138066a49302440ce524789fe144c0d1441b8836001a922c6031fed490e28a81a4a48305940d2523f866e069291ec487218d48ee14e827d04da083c0115239881a0e8c8b252378cae1a0291ac3a30dd6424a919d041038948c61b381d2a45f20d44508758a45b446426b522b8e1e48a63418474a44f0dbc8cb5225808a0f0a86ec46f21ba11d2911c82307e5480629586eb09ce0e8c1fc920107e548862b38462a43f02dc23152178e1e485a83fc0150295017e02f907ea43b46242b651458dd6451290dc31d02f6486627b8722a42f1a1c23a5215883e1762909d1330dea4462908cf87083e116a907c46f241b152423a520b8a9a1d52904c27d06c1481e3878474a40b06e40f352038032052a900c4f50e3a05fa8ffc4d10e3d47f639791fb8e1e1d528fcc3d108f547de210845ca3eb0f2c23851f3807e0f028f8c41f0ad947be04a8641021e0434207804523db028c06451eb81d211f28d5d09b075e46aa8f4c0e90219479e0ac81ab03a1479634c847ca3c73e9426951e18aea167c0d588511f9607428efd0630b3d477631988530b3d476e1d291650866210e4168842a3b315c437a91c8a3af4594319887d90a61672410c577074a20848b2478788de1afc3c3887ca22b0f2c88a51d582d2008a8e9c4f907c245928e8c70509cd473e2ff83c2a39b107423c51cb819607428e4c59d1f4a135a8e3c169024544ee89d817ea38b139c7f0830e8f4f1e043d351c38bea0f0a8e0c6ab08dd46fe856882b0a5a456c86c51bd81ee022443851bb814e03228dcc62307f1435641590d522c20e8c37584e6a36f198c14151a18096180c10e5169a07a0b128b0c6230e4d4356411882b0c460fc42798724a18f106423750b18aea46c2855c82f08dd4216849909d02920f0a83bc049078541ce20e847aa0db026c3bb87f6a0a710fc2b650498a96071a7f1c68708dd3efe2fa83be9f5708441078ff69f4342bc85c4f99807600fc270405d80ba) (q (ReplayFast.packedGroup 6 0x9346784ced84a6091c6764cf39ace35241248cf2a81b15742ad86930cd1502e0c781f6a8131b3c9f2422d8b9208b40114d719a8e33c41288d70a80f1854117540596660e9459653eba7d616542cb8b11962235666128d5786de30126a1cd431ace351c11a8d569a8750146a182471ab1501611d82331a91500e30a940180b608ba8cdc15923354ffe12b8ceca7fb0bc41af4cef99de355c67882371a8d33be6778233047a33b2677ccef0492350a9fdc6db0206068a6aed3fb27fa350c1258d5ca7fb08fc1198d52a7f7351c6b882391aad4fe6027806ea7ef154427e82f705f242729fac29b01ee09b29f9c26f0d920ac26bccd791ad94fc62c8859727df0cc40fb53eb8b2e4fac9f6c36d06d62c3a9f5c5950b2e30541b48b20a7d315c483753cf80a64f3a9f3c05304494f962ca85910ee94f8e3548774a7c33fb43d64d79870e35e29efc6b30c0e18b29eec1f71a714f6e02a93cea7b3015411053d78b26165c58b85930b2a0dbc62353d58b26302a9e9c36d16fd4f467f682208d93183c2c985950cae1b2435353cf8c1a08928d9c05523654f360d5857503894f2e0d181f6a533146c94c4b8597122e142438b82a7931e3c3f553c7844a18b49e1c83b0fc935ee9e18d7b1ace092c6a453c585ce3b429e1d3c31ae2093c6a353c3848e09546a953c1849609446e5479980660ea43cc80c2a77f0194030847aa77b3f841e1803f04ed4eee2018fe0a77301cc97fc81d0f2939261bb8e48863304b418c888a9e6314dc0fa90b29d7b0f2c24584709d6f123c1064e4983de4bfa721c1f3073138ce37182d299a338cc7248ebd05c23cc265fccbf1972122c6684e339c66390c1738eb69c670b6c16e8e32996b125465a4cb78912123465b4cb5891e125c65a4cbf890e124465f53b78772116a90ec58724394ed620385f5007e0f129d9c523091616729d8c1190156008a9d7c52305894eb62998087028a067a9d5c57520d2167a9d4c523092e4aca7a4cdfb1d5a0a5c78e4f0f9e923c3c35c8f46a74f19742fe86809d3718943118b969cef3a6c73b86b91d314e9602180c8a747238431188d2a7430c6c18e89eaa1c71c3c87153618a4a4d84162539f90f2215a9b0d36110ad4e762c285871fed4e6e07982a8a733161c064539787ba190a9cac5110a023cce208810308153706561862514d121f6248887c96b729bc3118a6896ab2d6c3118b549b6b3704125823f04ae36d26e0cf3304a208e46e04f339e6636da9c9c60105fe1c229c8cf011d960a1478d538f9d96381c1488f1aa71b00ec04c538b861e046c16b5389801600640a65387801200540a65385847208fc75653838d9240129c0c01d002203224cbc9b30c46265a9bfc1bf0ad94df678a8ec505263d429bdc03d26f317f410c49a5934a4de44cc849513214de624b8491134526964d88997091a26928e4c51b23914dde5e28b510c4a2f0a9bac601042d0bbe37a82eea6e73b2470282911e310cee20d833aa6e341040e147f58362224a177d133026e21143fa82eea2ef02040114f33848a3a7a75cc5250c4a3ace8bb859e9c8b4a948614e3f80320542716ce3f1c8a3ae41758e2c9c8b0ba41738e449c7f3ccc71f82ed1d654dbe2fe8216a6db01040a8536b8af6073606081ca8387070c2a081cca6d3102c135840ca05b0ccc196902d13e94d9e0248022a6cb14942cf53638ae616721bcc37926614d7e375909aa6bb080c1008270a6ab011c27353038c424c7297cc04700961382816d303205a106c1968921123a2bf41bc92f8a6071dcc9aa8527205a106c1968311178a2bf453a8bc721721c3c42a882b0e461bac992850302aa222c0928585213945a61d792e8a05b1dcc9aa935d065a0c449af902d177245a4866502d865a073c19989f526061dcc9aa935d08360c448169363177540b6298902d024a222c53a53638a62073c98185250ae6167c42a882b215a05ec0928585213a1bac39191698e1e1da45e350cd8a4a125c8b490cca6c321e436152d3a5a6214a9afc32d0ee22f0a9aec32d178905ee296817aa6b715242375359914220d47f153578a5e15f49a8d09326a242729aac32d17814d4e84e909302364d46024814aa69f155c2ac8360a5f307bc97c534d897a1904209534b8452187a9a4c4bd1fc1438e39190e308e94be697c9330a68f1ccc2b653459f1a4d140f388710ad20f5c23d53458a2605ac23d93438846008a9a0c47f08fa144c2b481e6a67f14c4816533d8cb6109299dc6210e494cbe2e28642a5f30ddc07292f903c64cbc28185592673010402284e0a66f01f40708104a6634bac99853358be209c2999c22705514cc606c8661a5d607940f1816b0cc14cbe97592f901ca05ac0f18105036e0224011532d81b60384011532b811201f40115329a34209c2993c5270b3d293604a810c88372934199832d083627d2992c1ef25f121f61d285711f36200c43e53238e5e4aca990c56708b5106e3b98a4d065a106c5e0531f8372078a98ec5030a26104298dc4b5081d106e526832d178a0cb45268bbf0a4e1624526832d062215c448d8a75025e4c4c57e8769178e1c3c95790b902aa055c0ad885110a641043199165072e1dc485e8bc308362ed2989c159255d038e1eb80e308f54c06396868908e9476e2478a92949b4c048ed83330ee610249898a4d0dea15c409884d70c66) (ReplayFast.packedGroup 6 0x29c68a82630ce61054675839927ea4fcc14e8227204215742af835f05920b1c32e820512162e72131c415284634546768ceb0ce60e64053826305b233bc6838b6f0fae1d2468247d79a8e3454a1185930b22109c22884571b1235bc2f7803703f21f5c40d8f83075212345d34d078ee21052682d027061d33be3b88d1519da1974a1185930b2a2dbc6778d950d921a9c6c685bb0d7a1a042288d8899df508c5b786b502023622676cd6d1a6a358a675c373204119ce20a83971a71098e20a82631a8633ac677426384c6105467683970ce533ce179835e8ce734ac3398d3084c710541318ceb872e33ca485c55f0aba00e407882af014e008c14182c706bd098e1318d7a8a1b17cc32444158a1a508c6b684151a7203f49ff44158bb61434a11841516c50f1e02285fb078d105620a890a973b09dc1368615044e176401185f300820c3a20ac5db1a0a342c6838ceb040e0b1c20a89410045105620a80910bb610540628d050a1e13f40d28101173a362220ac5910829342e2c8850f0b2e13f4020808903464f72683cd050a1a33e603e928a99d734142868ceb19f20a6413680fd1a7134169f88d38973b164c2c88c1b183e121c60c450d8b22165c5ce8d3927de1432681c6950d261762286cb9d1a721434a1293ca8a1b0bdc2868cea99ff11247f0450d8a1a242e2ca859712151436181940f05ee15742af835f283a143418186e9173a084410085db0a1616542c8865d053225042ec861f0c6e1dd267cc55f0aba3412675c55f0aba16542cb836312170e0c4854b9d89fa3f542a88b9d05fa138417f85db183a2ea66938d9909a236125ceccff0432011c01e93cb1a71242617b835e8bb734e42ed8d071b2a33ac48485930a16164427e80fd020203cc6c48d1d08d2340c5d38cf90826103468586d308ae2ea424a8b9c9a17242467580fd0202142c27e85db1b1203cc68e8d071b2a11a46818cf90826245468a4cf98b2616445d38b9319f212447ea8b9d08ae3452681cced122a340a67cc5930ab616442a88ba71726124424b8cf9173a2ea422d86d31b19341e2ed8d791a0e0e14a0e8d0b1a2e503a675c5db1af224241c280fd020236246758d9528120a9413a4cfb840e08141b14ceb8bb635e41c28d3b19d60a64a12827499d733ec34184831a761b6c68389090abe15741b18207059233ac00e80a3055a08a48bf4ceb9a0e15742af8363058e081c2ed89091a4203f4079827719d63462690c0f30b26348269dccfb1a0e24242c9855f0aba1544369863d0c6e1d3c37f8d3b06c6503410385d901e6348269dc5db0aba154467d86d30e9e1bfc31b863d1af2341c2c9820504fe0a7c2ec8d219a3a11a44a84cfb870a4f922edc5910bb60e1419884158b2e4f720fdc1fb082933ae285850f24951f662af850f058e048a339c24919d5176e3398d210bb6341c1c287d905ea0cf467d819519e733cc6984cfb99f618542ae855119e21d3a67dccfb1ae11f662af855d0fb13486683855f0aba0bc43ecc35f05320d8a2edc67312120e1416c850b0b2a16442a884fd0eea34ec3548009004a4ce401c80450082345436987490dae104c11786051a42176c0fc87d9107636246c6862d19f30fbc1f38cf89a4335546a98d211a9e354426883e7172919ce6838909070a142c28685950b2234ec0078011008601043ba8d150ce61b2c36987490cf2187c94f830c9a770e142ca85910eea34ec6b68d15121219f46a682852376358a69dc2f105fa0bfc69d4d07870a16542cb83831a0d34ee2ae85510e9e0c3433c82189a6b0a146a64d2f801e032268cc0430045345e17c8d159b2235b41498d4c9a1716542c886cb0ee9340e6bd8043043233fe2fe8601281d17a602193788bb7176c2f785ed0bd236746d18045078d24562fb890f80860862484c9091a3a340c48a8909070a35e42af855d121e03dc67f93ca9a0724544848d151a0634d46988387050e34ec14f8d2e99ff0bdc67f4915922a508a683c3851215245648a83850abe15741788d0586be242a48ac9091a3a245417883850abe157467fc5950b2e0e0c48cc29f06c52456484890f921e245468b8d47050e0a7c6a2491585220a2c68c829f1abd243e67f8d0b1a0a0a1414f8d0692134fec69c8385019624242af855d0b2a16442cb855103ee06543ba890b06be0bd43a786d70211242e9f58d809213164c2af855d0a1616542c8850f0b2e15440fb81950662063c86883830eea042436c86d7097212f43a782ff05ea1c0c0918363077e081414c827d009a019c6ae80231212246448789151226242ca0d887ca84f06cc8cb54258b22165ca0c487d8a5221f2a10c5f728414fee69c8d7901960e149fd94230bfa16442cb9425007a506410c54258b2a164408486d70ee94f2e2c8850f0b2e13f49e554239a2235341488d6ca7f734441c2941b27ca4fec36c85f702125086134941ea7f74f942ca85910a1e165c27e940f05f20c0c1c181f7283a4feaa0fc03d0431500e36d826384c6500aa0ec55d0abe0a841b1541b9a9a0a5c6c84d799af23602a0cc09103ed505e3d4878ca82b01cca09c7930fad50462e28680a81f15742a8874ea7ff35341248cf699f74ffc67d82491aa54ffe12593fe9acf18546784d49855218643534d2d8c3208ba679c2311a5608cc1258d2d280634fa678c6d3200933b66798ced1a8e)))) (q (q (ReplayFast.packedGroup 6 0x510aa62c7010cf21d3aa61c4ab08094f469e8878aa98346d465654bf812a104aa5ed4bd18ca0db463d54bd86d20dbc65654bb864640e2a5ccebb1e5e0b8472354b78c3209d2a5ac61d045d50d62e485d30e2e50d296bc20325ad52ce2e185cb0c8552c62e085c90c8552be96c86429aa3016c6a854ad8b86172c32254ab8b86172c10182010c8609ba916c51f24594b1e04992c6a95341843ac44038806100413b924580964912a53c3c1077e3f8401f85f504ed5296387872f06de45e2a51c5bd0b8a1912a50c0470435527e33786c6a93b1c8c4428fcb20c2482c8cb549b841e0c3aa4cc4ab23d1525e04a8274a92b011c968538ba7160c1aa49c11b05a917462e185d10d0152463258e7ea39f14bc80e91cf068d4bb62df92eca9171974141443b84ee4a34a454437886e14f421d548f981e0dbc62a548d8e0a4712a45c27704da18547c55489941a0c945b554878d5218945aa51c38802470aa42c11b06bd520e20d8398a90317f410d50c58a52188c24990c4a8ff1c3c0ac919c9d0305648844db39b663a02715c70f16e536ce71581751b6551f627e856ca8f717e42fd84e69983147c2948cc0a8f301a40865477890e4d8a929c0dd24a551d6300821aa8e70f5c240544d8e1e51328f5c4af0d3247aaa38c70f233951be05682b0a7df14942b986f523c512a625493eea8db0dbc8fe546b865a0e62a34c4871939519e3878c58a8cb25944b48022a8c70f4421151e389220e948f1859c8cbf15b432f94629f77165439f8fbb06c1518e3528424a38b427429891c4a63316f498c546184020c12a2fc74f076b14c41da545d8e06516e108830ea8b315cc99354578c021d3aa2aca11063a2f0aa29c36f264550b603e942ca8a33e640cf544f862e0c8c4fc544d82b2446aa25c62324c54fb61b48c149e974fb47a58b2a9f630db444c84ed1f61463e0d9918ea89341d43b1505986da4164a22cfcb20c25112a23c36d2076153482d487790ea21dc83088030eaa497629f925ca0b30c8c82c48998e1e0db41c790f9100a153444c544586da510e8fd854d232d510673685ad1e3150fe2d68f5e9f1f0da40ac94271f1e40aaa1ecfcb20c207542a691faa87714b41918724a33714b48cd54398e1e309296bc5cb040a174496b5437850616f410e5435873e132428b54338cde1b0a6e0c5c30b96190c9ae4b5b9b8218a45ad54318b2a131c2c287331ef146be299813f235d3eae7d58276a85f40142f89410a85b0384113810d00ce0f5c260542b84ce10040265429858e5072a12c5010a2a3dfaa0ec1630245506e0b38066a81f0384a06c3d524955026369929304ed4ffe25791e8a27b3c5c79084d11c75439627f913c9af70f540334d45812635ec6a24f4b86d23d2a855c413081a17d47fb48d98a72067c0d08097066d235e28f90e4911b130c2bb878489d3235c46c802280f32334465802280ef1a1c03b86c509d242ac43a40778e1e2232000c077000201e2390c72109d61c9a981c3a326054fee1989248a7eb0c3c18286e305ad23ae47588ed00454fce0b38083033d44662948577074a1bd488c531f86f64c7a9f8c0e923f312ac8fc53ef8d3210129f5c70f0e5e1a1c86e53dd856e0e229ebc535094e16ba9eac36b153911fe07486a508fd4f2e84e83470dd60e8c3938fb707e1293625e8a4ca78b12b42d784ff0a0611ec2b481dea78315dc96653a58c4a188c4f64f4b86d62c82787cf4b1e1d4a0e2969282a3b314948ec48218a3a20828b0c52322c108b6101822ca7074f5c9ea4cbf996a32fa65bc48f196d4d0e2f987dea5cb093c9e051c98ae24722970c2eb2789338614292e4898b10246704115898a0452969c60f27054ab605393a4875b00cc1d651d78a3615c48eb4f4782ca3d1a1a3c52f068d4a7e18192e0a25b14c489651c18e5e0dac8fd50b78592429281fc1372559401e83e81d49f3b11fc23e83d726853e0e2cd849710ae21e43634f4783d642f2795c4c7200d11be24583cb08dd3c4e28985030c821b44209489b8832226a77cc1b90b2e1ce42c3856c9dd706e40ef4e3783d205940d2905d21cd36d620c8ebc9b47043c0828d9d81d213026aac39d073e17242e085311aa936667a08f6905d23b326bdc5c90b82192468286449af302443234d718a5e15f48494d6f87420e7c25680e908f5357e1ce839f0b92170429a84bb1aab102c20680950c89354e25a8d169aa33d1c795823b1dd5353e7168e4b05b638da6a6c0cb00d204126a3c8bd0c4622d24cbc9971361341625e8d16902336d468288111d4a09246e34d45873a0e7c29c84109a874c747d34d3b86de34d63aa8d2b89ee074a693c4b902a534861a9856c9a3b0a3477c82931ddd0a36142828d1e25268639c856c932726842438491132526864d0848b1321054e1ce83a102a534662b9848708324b4c94c4d17873a0e7c685c0930a721032683c39d0742161c33e84629a0b36d46e78eaf046e3b72677c5710f7e4a625d3d0b11f3a430a5cec2931e19242e191817a90f71c3c81f442381ba108c23d481b879615ec29583a5025e4594410883d105e47021a3c57d09c10d161a3854d06891f5e290887a8e7b168439e81d48ce714fc2a690b68abb0f1422d42639a2a1d24131839d00223454a118ced204215742af841519d60d7c16386730aa213f418790931c860532131cced2846) (ReplayFast.packedGroup 6 0x200c8568879229605fc09280690fde513c9578433152212d415b949923b639c2219c15906464abc2b884c30a4a42b40bf806906fa1ce42c784950a4a19bc15b93610d8e1a0c31087630a02144438591ad082213e454983a308d610caa27c159152a48d60d585752a4d2b3691a9459109e3df4566944f15b948d6292832302b22154856914b024a1fbc54c92af189529de1919039246a0c8c0ac8a77256e2a2a53bca772a0a453291ac323207248d4a2c884f1efa2a8c552944f8e0a426a91ac3230a4a2154856914b024a1fbc191815915164abc60651138e0a444a550c0cb212d28ee2c2948c947330ac5038a39289e05645508a8e947328e4acb8a0702b20c8c51d92af151d28ee51d832302b22a3c0d5884f229a222c428885506ce04947e590ad03a205fc06580690eea30a439c87050b0a139c7c9909d0bf614043b192350892115c0835235873a42dca7383c294770c8c81c8c06947328e491a8a3b15820c8c0ac90d90f625114ac95235940e3df442a90ad02b20c8c33990d92b1d28e651c8c2b151e513c503815915434adc5dc4a39947228ec0ac83230eca48d46654a399542565451c4aa1ab2e5644acc8aa1180e54fc191959aab33161438286d71f255646acb9591109e214442a8fcb215a56641918a06ab3745d43b28a3eab3306ac503947982b251e2550caa10646271aacbc5250a5a28eaacac6730eca3312ac9c76519952a864e39039154156464e386732b1f1d94563524d81d24932ac6c0b7258d562e0349589824a0672ac3c7f7064d56161888724a9ef208c41585290e421c7c18884f329ed560e9d68022ab03038c7ff557f90a655f68208858aaf7036c086557980c208baabbd1af004555d62fd85f9212544be092885882fb05f48979156a08b46fc82251d3a886465c3d8883d0f96474c0bc557380820532a96c57b03561ec43d98fcb20820744a9681c4a10f421c8a55571a67e0c0484d5073894a41ca88ac10b020a120c25284b500d2306c88a8c16aadf05649578c1c990728949898c82aadb188c3148b8aaad7289c3da8b82aad32dd43da8a16aacf0c6c5b64cbb9976125c2458cd89977330c2478cbaaacb0244087552586365492ab1d32d020955861dd845caabf12d41d7845caabb02240824fab812a19047d592e8aab71244219555982b2317c8da8c96910f124c44355578c4214e425a8412aaab0c845325553871a45640e455518af643caaa7c02b03f154aea9581c8aa9b43dc8e0554b949247eaa14c1bb2851552606d8104a4a3494422e5547811a050c0ce5545a2b25452aa1c4b71f9921fe2dc887eaa2b15eca8a47318e620b0aaa0c0c5020d54fe1b493aaaa7b12e422f54e5a9ca0e2a3c1c82b0dd648623abc75702261e0aa9dc0c1141151e60e8817f019651e2383c70707730ee42735539824a4b0a3c1c7830fe55276191806d0c525272a9bc0cb021954d615b86c4aa670adc1c85531876e3e6499c92f9009941f683e81d2aa5f0724a96c0cb2a5702dc0855257890a495aa94d07524cd539e00790748ce714941b6870f02b25114339885129ce0d72a93c1c921e20742a92c6290e414c6e1d780932635548e24686c4aa4314142b64cb9875e14c4807807f08192e86a908cb90c522e82a90c6250c462e42a8fc1252541547625d8fccaa3714dc2d75223a4462152a8cc5d90cea19a620f827f0cd1539e2a0859ea5931494964512b862e539c15c912aa43313b490c54e5a9ca40eaa8bc32322954bbe27b92eeaa2b03040e453cb8a5215f429787272795539640484ed29c94f2e9e587c121e5536e0d5852f062e3e2481d8807101213dc820882b0e46536c0e354f58c4614a4415872709e6433a379c0bb09da48d2377c125033d04ce15c8390817715ec0d583170e1e0db4a7a92351f12416c37786f302ba057c402880710121cb4830904110561d640e381c90e4a181c09980bb0f4d544e28f86f50356224aa88c317177d543e18b832313e954361b4838aaa170da47c45509866e43aaa73c31b29cd541e1908b6aaa0b0da45da407788320ae403b55038572189403b55018a3e15dc269523b8e7e0df4933923b06c153fe3b28c50a9fb3eec2b654fb89ea074aa7cc32116d949a61889268a31f0ae43128321231d0efe2fd83bea9ef0fd4034819ca31b0acc8c65037a06e4f72a7ac36d0e1e511c1c584ed24d22022a79c7030dfe1762a78c5290aee0e94269871d07e153be18b81b306d253bc276903aa9df0da40d983171f1240eca728808a94b1c3c0d9836f0e5e52948fd889d113e1ffc415871f05be0d22a76c31721f550ce15b9432a9d71884375871ea9c7538c51554e98e1e470488d889f09da49a2a73c6250e413eee39f8fbb06c210963338424a9cb20ac90c54e3874a1e1280ec52f2039129e29a83d1094e1032807c39f201d53861f284f8a59b0c745db48878aee188c96688210c6613cc44390cea46b1c3ca2347978f2e1e32393c82b10461c9c91a83f0a9bf188c363549d8e4e1ee48154fbf864614b4387836d29393a4634c86da8f0b3a447df8e9489df13bc3c254dd895a038aa6dc1250dd64072a6cc6410db5535e2568fcca9ab32743118c8097932f248da8be2a9a717c432154d186da3152a67c1fb00a640a2a66c369181d4a0e3759282a9971c0c37f9074a9931c0484e54c787b2187aa21cfcb20c2)) (q (ReplayFast.packedGroup 6 0x425a23fca97030f25141db818708fe213c42888531f9641043ba9549835614e40499147258e032c05b81d1279a0554377447f88fe512454e92951f1229d2a24c36d15394a56292944888ff434494a831121d62a7454a815506da3df44288fcb20c211fa94ac0930a72434494a9527866243ac289934d0ee94a5654e8a9514ca1c3c1b685711efa3ae44288a99287a032c8a34187876e251494a8186a6bf0cc473e5295909e214c82088511f9615d4a8f81ab0a72024c92dc19f02aa549a0c3c3b708d62514aa4935f0126061c188955521d6232c46695470a2a059c0b18fff2475061e73e876501260cc46a2837d030e050c92d92670d061a945328a99152a2a4c15c86251efa123cacb41878662165429c873906fa552c09e818705e60c041af910106b615940de8f93040a09fc80785170e2a43848029294aa970df429c942927e6232c03c8fff241155261db90d126bf4d7c18b8a74aa53008ca74d4312a914d7e4a283b70eca4d7aa6dc539028a54c29afc5250126526454c8a93091e0b1491cd59f10b925164a28c2a96cb43cc84e4945876e4d7c0488945151e30c45b2836d064248e2a24c805101a509683090912a954d7e1db8945151e213c4288c3106da50f4065884f10a6410491c8311033a049484ad095279948e6834884e928b0edc4a29239151e2ee4a898c28a4731d9491c93fb0c9630b45b28625057239ca4a2c9452473049491c4945876e4344299858508d64274a1284e10dfa1c041ce8a8f1772251483383672a5148e69508a8ea12f059ca075035820a043c065848308e111ae1db94db08d6303c0d98093152e425c188959d21d606748688155024a312482b85792069425e1b481b30a7240ec1c58155100e20240cf90411056049484592190af215ec3758c49213630da540cf890e1e416c53bc807208244e2235c3b729b6024c292846b14ee2a04a9f83112b124a82540c093247215c42b98a9521a2425c18b8a80a47341bc54e4a81950253bc87d86eb15c2426c5674a8195122a0453e935f29d129de545884f0126214460a836d287a032c8a3877488d70edc0498a7703660da491c909729de542c83386eb0dea21cc54a857308d5425e29290970aea29d284bc3690366167c42888531f9641040ea8a750196425a91cc52521a248e418890eb02aa415c7e58851109e3df454a5239aa7e0da40d98a950ae2565253bc733076e14e453b82d9151624e449e90672a264a841b38c0d024a44b42c2909d284a1bf4a244a77876e149429c8093176a434453b8c09096a56944298633181a15c4ad0831121d606742898125247156964278f7d1549568e0d585752b295686545884f0eca2174608959f901e54ca53bc3b7176a14e40498a77024a4a845454a778a4a15cc2cf88511f961ccc9fd925b033e1d940aa8a7703a606ac5454a778a4a15cc2cf885710f20d9c3b18c1116c21a0c24a8a76ab3b0c5c5e053ed86da4fb2ac9c2b90c4a3ec2a6dd59329b6566e18b8bb8ab2f4e7c3625593ab260edaacac8730715564ea6d959327f6049454792a11855564e1908b64a9b730ac2928c072a7e2a3a5fec53f29b50ede5fe83b70b0256467da8a0697fb0c8c0ac83b70b023ed45fe8a8f289f06ac81d53618e0a40725fec5811f6a0db43b38c3097f31bac80e4a398c821dd21dbc3b7141e2fe41db8a390a5a0c8c9b0905902b22ff4573812d0356452c3d887b31f9641040e881c70386032c2bd80b719ae12d40855361876e2fe42968159178253fc54b9235856e22525fcc3b7141e28e41db81590a5a0c8c5fc94d118aa2a5ca2281ab0f62420c86c81250fde31226aac23d279d2fe61db8e6d0eca0adc62848d5867a39f21dbcd5517f20edc51c88d52b1e27d483389c091ab0df43b2873911aa2174407936124692356292884f1efa167c16289cd0ae623526aacbf9076e355451c51db9f9650f40ea81ab13a935566aa885d101e2144a2787752b22539c50a91db1f8156461c5958f86da2852a27c37d289e543674194e7870e39b2a27cd5510ba203c91ac7652a6628425fcc3b714722fe4501923526c30c5c4fa52358a4a54fc4e051dba87a032c5264bf99aaa214c82088511f962fe450181b306d207540658fc11382025484bc575212d3556292884f1efa167c4e685730e0a426c4e44bf990ba203ca868a0294ef189415c86c488ff47ec2a681d288670f4423f43b7947229dc2198d550ce60edc4278a9c876f1494191867302b22154856914b076e476c95b92af17f1476e544813115c10ede29283230eea2154856914b024a161429884e1076e4cfc0ac817f00d212f408691ed021d355629287650e720df48ed9459109e3df41628a9511ab120c6aa8a99091e23543b18a91152614448e648d5a25a1a9434e86a3159223542ec86fd2135476e191852502b2214442988551f964104856817f00d248d4292832310aa20ac856914b024a46b454a813114e946b61be8739225a1614298909d09c21bac37e839d0e461c2c3b19075159b081c102835a886728e453b84330eea14941918673159a46b425e8e70a35b213c7be8ae09ce31494191867310a221547e590ad28f206ac54e4acd82b21c143f7909b024a452c44590ad159e2154a2c4433886651644278f7d152a1c14235d09b152110ce1918765159a14940ac885110a6215442b8fcb2082) (q (ReplayFast.packedGroup 6 0x42b43b28a1102b20c8c957914b2056074495b8c4b024a01a40658bc30b0a1c143a784e728f20414a3d804508920f0a0c3c07715aa061c37c8a99071e29bc2c08f310a6e16bc24184ad153a2a4493d8a9294df1be454b4727812246bc29985850ece368c99c954b02ce50b237cc18715aa0edc03b85990e4e0c5c5378775155214a484b885d101e1be44df4727830e2b5403b852916be2a6431190cd092e425c279885510561c9c8b086f515292d7e0c383b700ee14a453790cd212e13dc38788511f96415c54e8a8b15534d7c53a47278a521614299872694df2b5454c4187a1be270403b8187153a0d760ac85290b1e1c3c1b6944506ba22143d885470a9a3e3c39249c3a58620224dfc2b707190f661ec8066830f2b5403b8187137e270c3b38a971532125c9d790cd0c46215c43c870b06fa499c341953493a3125c2948aa8937f0c5c19189be938714a453789d1138626fc3118b5e94df40e45378767154d29be2948a6f13a2270c3118c2694df14a40ac8a6f0c46433424b84f3275e214442a8fcb1056208c961905722c20fc409284d1154a2aa62c290d494df40e4554418795aa01dc86f8187071f1d9c54b4187a1da270416c852902b2061c444838f056e2a620c3c52906ce2a6431190cd092e1c2c27993af24ce215434186a51056208c9618a9322c20fc453784d1030d43b637c8a8b138214a4a138fcb10a20b1424b8a98a12f125c16247b98f72433a56ad097062e29d43b78a97076e425c8768ad521a201dc1889249024a2a5492a886115221bac4a2c587128943b656a90d10eca1dbc54e8a95152e4fa454550df8646270284bc76f152e1d94a248a8115393ec64429425111d2b563b780770a52163c3b28ad515ce53444e792c502b251141ae88850f62151c2a6943b1f1f40ac8fd83e524e92b563b28a9d0ce62702379c8490fc90ede03b83dd0de60edc3258ad516dd39fe1b493d296fb2df48ba8bb29ce31a0c6d6c62323210ede1db876f0de62db21dbcdad03561bcc1db80770aea213c428885310aa3f2c8208633104639fc18b876516e62d441b6943d21a2074c065950709ea39747388b669cff36b4427885d101e1bcc3b2914916e539c625c952a9cbb1244a784b5f83660da45af4c27892e06cc1b48c27275d36b63798a6494df0f2c9d78851105e48f2379c6f300ee18a41ee864b056639ca379c0770a5218a453781ab06421bcc5504c2790a221547e5882b22b6074a379c76f00ee14a43148a6f03561bcc19094d10aea213c613885110a621547e5904110561c9427b952f03a1309e2418a6f03560c8403b86290a5215d4427885110a621547e590411056208c39284f709e61c360e8870d07ed2a86550838a94df01dc53786f3064218a454e8fb105722a62537c0770de61dbca248a97064218a42948a6f15392e4e936880c96bf3e24550d03b25de2022537c70f13e21c9429f926e93e31c3c8bc46f986d22a2a1dbc07707ba0edc3b7864b0df22a844f893a51f820cf473f46f980ee0f741db876f0c961be45508a6f03560d745d98ad58c463a22537caa106460edc3b786f900ee29cc3879445110a433c5374aa180ee0f741db876f08fd0ede55089eb1542283c19080770c522a841db81ab0df214a4427885110aa3f2c415872509ee563c0e94aa18df21dd403b83b703560d7437c8aa115aa2eba1aec32302b214a42c7870f288a0db41ae88850f62465c2a28725205653843e54ad580ee1be41db8aa1064605640d5852900da05fc3d88fcb29a2074a550c323207205642ba884f0ce64abc95b87b517562d7c5bf8947ab3239c21dbc6f90eea0edc4a389c095034a541c549478df201dc4a38a6d0ce629ca4a3d10b00da3e3c5558ae70a520564036817f215a2154a4e86eb22161ed4a2c856f159e251633e8f928df33f043b280770de61be2386c06915411be61ee864b067a437c5b746f380ee0f743b2847f8c9618a4744446b9f0e1d3a1dbc321064626f20c3c529030e4ebc42a882b10461c94279870d07e20fdc01686f8830f125c2458ad480ef0edc0c385811e621d9c7da846b00ee30c4acd8c27128e250c3798bb880ef0edc0c385370ece16047da8077012211ac0d5833127f60694092815518621c3c1b681d306ba1f2429f90ec88d7061c2c08fb5151d01de0c38581076e14dc2d784ad09063ed43b787671e6201dc0d5847f06423cc43b3876f0b023ed429b85af090612b403b81ab08fe16047da876f0ece11aa23fcb9b17262e445cc870f06da1a1c3ac88a1114620d43e694fb218d11ae6189593185901de5638a6915862d6c55d8abd064201da0c3c3b708d625140c39097150236b423f958912ba024c2c291af29b639743ba550d80464b1e06d8f79020943e6049864126ba397629c8093149a4b1c9a680a3201d36b654085390126549a540d50d152e56240d5809322820494ace912d0b0a536c10d94d1066e2a048758dad1cba055412490f895032d645408baeaa53008c7ff8f790ada02bc083550da85235144ae8775227f024c25e9147021e036c0709167227d50a609e9428a12f061c1db894508d611fcaaa935f212e56244b0895d2a514d7e1be950d26bd55560c39554ab133124a898bc0aaab1d945b68c51057239b2aa5c585098e165439c8fff004615b4a1880af020954a60498585235e536ca9450978126) (ReplayFast.packedGroup 6 0x42e442a882310a641040d58b830e0a15d42c2852d024a05d427383a303921d940608c930c46125c1fc4b83a17221540ac888b024a27443b28c20830f01b43778077030e0c6660f81590dde06ac03b90b910a2214c7e5904103a2032c60b8095063242520c3c077030e307a5bacbdd063a04b48a58b538af606ac3d887b31f9641040e890f10389061e0c38077182e2d4c966815921722154415852d111604948d64b53a172214c82080ba830f01dc0c38c1f076f42e4429904110b20c660978c1c830f01dc60f8077170642e44299041182e2edc05dc575035643cc3f7406d82b21bbc03b806d030e0f741db857b16ea1dd435483190f6a02ec6134319971251c465640bb8f6a1bbc85c8855215a21447e5852d02b206ac03b80bb17164adc18c8b5296eb05645ba8b81a98231925bad5690f6a45d45c7418780da4f8c03b86ef0a5a061c5ba8ca9171232446428ca3097a0c940978bfc96eb14b43778077170202ec0d58159217221447e581d10196215485692af02fe32940349146830f01dc377806d030e14b405d8b751952324464284bd17fa049409687ef17b92ff60ac952d22952dd685c8855215a20ac4288fcb0b0a14b40ac81ab00ee4adc445812516ea14c43f7909d17c62f26375928e96eb2f546438319ab3251e20c3c52d02b2061c5c189ff17920c64092812f0fde288218cc1590356222ca5e908280db056437781ab00ee0c645ba806d0aea2ff43da956b184f2e1c097925480db188c296806c97fb161429690b9092e311c42a90d50622523413d4b758eca309a18cc6ef035601dc18c8bfd02b206ac60f90b910aa20ac623842916e9311e87a90b880db2e24648919d064a01b424984f32275309e65485750f6a1d945c54bfd97fa2e246488ca30c4a0c942bd812f20892ff605d956e9703320c1928b80970714b40ac831d025a4adc8a58c9118ca1ecc2bd904121852dd660b85310b0a1fbc84e928316a50c660ac86ef00ee0c643b28b8b1952329419292ae8633056437780770eca2e2c6548c87064a222c18c81250fde2f7a5afc587096a025484d83af0dfa103c31c9211251929de2498fe30d0e10641e5883321ba151427c4a4ba13a139c2988fe0948732c48da8c669443329c8da8c6293ff322c8da8c5c928f125c24a8c7e9187122c64e4273a96609ca393c5fb1fed1c3660b915118391bbe03b8a8c876f325c63f8b8328fe289a1c7c2b5293d0d763758e8084f70c741928b52830f05641928b8f236a2dd205dc84d16c501de03b80bb0c460d7413d818703560edc294838f0dde160479885370b5e120c256870d06da2a8418b8bbb24f62ef2386c1ab178e30f462383172a2615ec1e593cb189d0e3e0c380770176188c354835d076e09ec04881ab0a520f742ca87330ece0e3c3868aa112c22574ac494cd098e161429991af258e1c9c4578125028a552c99b80e1016e04340e1848329ea1f02457c53324be13841dd802281770d7413d8187076e01dc29488af0dde3cc43b78c3918b22f0c4b1896701751bbe04881ab071e230c81d838b02aa13dc4069091109e562462a85330dde22fa461c1ab06da53445e38575109e4a84a89885110a604946278fcb208214cc92d48bfa0b629dc1c548b7823622c60238150915f0edc0c3827b06ba1d9c1c7809100ee14a41ee876518a237045e189692a7e4a84a898c11024a312c2c28533235e1c9ca74925f09c20eeca32438f86220c5c924951f17810d7603b838f0c460d741db827b0d524fec09e83312a8e176c04883dd29561dd42c08537034a14240b388af0e723a24a58950c915f073c9f68383056e39ba1c7c35d00ee061c1db827b01224fec09290d1035614a41c78f310ede30e4625857b208e4f021c7d2a1035614a4a688c5518a231242bc81c70f7a1f04a1e884101964f0408684b9186d0d761ae827b0ece061c1db93fb024a43440d592a1189215e40e39041100e1d9c9af94cd137d0d7613d8767076e4fec0928187254253fa13dc27b06ba2b54191876f14210d7613d838f030e06ac03b8529115e0d743118aa086bb22bc3b7852911620d744ff8a532a261c3c82d8bfd14950d760d5852906ba420c0968c00916322bc3b78a11035614a41ae9083024a04bc9b08ce2915f1dbc56a836d18b109ee1c793e311620c8c0c3838f142a0db437c8077115e3a0c4278853208245d42ba81ab1cda072413d8287069a39aa458c38f030e01dc45888b72b46283a45bd14d06ba3152458c36d27da534450a8c59109e056495792b7189e251c5e3427b830e06ac42788511f96074c0ae815f09ea0c8c1c791db0196215441188530c6641042ba831700ee4a840e4952b1cf600bc04d848303fe09ec3ab87750fe653c425c88b70f0122be45781ab109e21447e581d302ba057c27a832323b6032c42a882310a618cc8208575062e45d484588bf1186294c0e4952b005e026c25c877f16be290a457c323109e21448ed8a21064622c445781ab109e21447e581d302ba057c27a80cb10aa208c4298633208215d418b92a1039254ac017809b09721dfc50d8b5f8f56397409d438f871e2b5615b8e6c9553534c7c58a6f8b0e3e4a386c623035614a42ba884f092e4334428885310aa13dc2798fcb2082208c386438f8ece0e3ca7f46f98646283a1c7c733030e06ac03b852907ba213c42888551f96))))) (q (q (q (ReplayFast.packedGroup 6 0x9ee03b8c1907f209ec3ba4a438b0a290a13dc06d0b0a536c04991af21f201b468284bd0b0a536c04991af098e14e403b8337034a143c2898167082618d413d88250e7224fca94427b80da341425e858529b644b404991af098e14e403b8ab914f2233c13d91892a522a7a13dc70f0ae61494a29827b2949290e897909c93ff01dc60f806d00ee27fc0498c1693ff01dc4ff8c18944315d493949ff8a4a0fe403b85730eca28845218c1713fe167c429904114ee04949e680b7021e120c5ba4a778ae6149453b859e93ff0fe403b8ab5092a2d4c09289ff15612dd65db91d918392d4e2928573092a167453bc06d00ee492446c831114ed235e46b8ab094ef215441588530c662edc60e86f52a024c0c3904a4380ee28842b98525182e290c09286ef0356167c42888531f9620bc82093cd016e043c08284ab0196074427a8c1b083240d2521c06d0b0a14cc2b985250e6601dc924909d06221bac54681ab0b3e214442a8fcb105e20ac3db8722944301b41fc8337033a04942b9852500ee49cc54649ffa3b229e23c2c49528d10fe603b83f9183d1c36280924287f31bbc2ba87850a52167c42a882310560f7403690d100ee307460c9255074a124409293fb16c618a41fc870d00d213ccac2819c90df1344714478580ee307c3778785030e21bc3ba492586220cc475c8b6290df01b42ba85250b3e214c82088511f965522412cc2522ea30123c2c7850ddd206e7ff920900451e163b280770f0a307a3dcc163027a067a3c2c06d00ee14942ba859f10a64104610878500ee30645b184950a4a167c42b8879071f18941c747b78e1613dc27981d318320d9c3b186830d4a48f460d4785a25e4fea13dc621090e4af455740bb8e4a1c7c17581c680db02ec13d806d096e3f343b385871f6a1dbc377852d02b206ac03b8c170f0a1ce460e8579025e50e48ce8b631842188c3db8f930dd649dc1ae47b7927e250485984fb0b2214b40ac87b900d201f404481791ffe1ec43db90171f9620948e591148f7342cc27d84b70b22043408780e1018e3ffc80b478580ee1bbc13d806d0b0e3ed43b384b71f9a305c0ac81ab144215e40978c251aae1e1213dc07704f6307a3c2c70f098614b40ac858f23a509ee13d878500da161c377807713fe1ee4375881a8f7342e442986330aea14b460e835d825e135a13dc7850dde14b40ac806d035601dc437827b06ba2f74656831d025a1c3c8a587b90f621ecc6548fcb208212e40e880cb021602dc0e1435d82b210a45db427b82b209ec6428bdd195a426c18e812d0e1e0d7213dc42917aa248c492933f16be049413d888a90df1e140ac806d00ee21bc5c089ff8f0a1bbc03b8d59229921be382858710373e4c33e87748633056418c4787825e21623c2c077183e01dc03686ef0a5a05640d585752172214442988551f96410441181d10eca032c0e48c21016e445218cc31d22b905f6007801f029501b603b806d0b021dbc7da817d144e28bc51284930c461d9c5198319145212b47e694e28633188c249841907961a1c337878682fb01dc60c80770dde01b43b785811f6a1d9c0be8c170a5a05642c78c210926188c18c870f14ee306c2568785074a307218cc493194e0e9440d8785095a32820e6c52d064a18948cc90d882fb1bbc036876702b216047da876f00ee14bc0e6817d192e324c38791b518be1ee418c8bd68f7314b418e812d0f72452a0bec1cd00da14bc3b385811f6a27fc0be83198e0a35c47c985fb210905f603b876f02b214b47e684ad0dde16047da817d17b25354650831d025a1c3c8a5886f233505f62c780770ede05642968fcd0a5e1bbc2c0857b09060f2c521862302fa0c645f1417d8a5a05640be4a438a5a05640d5858f19622f7c387831d025a452c88487b10f661bac423904126a644dc69949ff9f9a12b43b3852d02b21dbc03b858f148627fca1c8a77184927fe65091b518c105f618e812d229605f4437c06916a50c663878a76839b01b42c08fb5030f01dc60b40bb80ee2812036c077140a1bbc03b806d030e02ec0e68c1f0a5a1bbc03b90b910a618cc60e812f278230620e6c6ef00da061c05d8077063102ee2968159035601dc05d83dd10de3244656857b236a31944ff8bdd063a04b48a587b3208207324ffc7390b0a05643828f930eea531436b89ff00d2022493584e7024a54b40bc49ffa10a04340878fb9244a03240a484e690df056403b8429176e06ac0ac90b910a23f2c0e880cb0b0a131c382886f0e0a06ac0ac90b910a23f2c0e880cb10aa42b44118853208202ec1ee858500ee556442c84911716049427383a31fc22dd44ff8069011248049358e791cc60a4c74e4b75996245d463349ff892242e442988030aea01dc082810d016e12bc7cd8c0522ea328205dc52d02b201dc05d8c91195a32148da809518ca2dd42c287051f261dd436b91ee8177056403b8429176e06ac0ac90b910a23f2c0e880cb0b0a131c38280bb10df1ce47c98775082a1b5c086810b01120ede7bc80c88177056485c8853208201dc05d89fe830f14b40ac86ef035601dc0c38b83076e3244651812f074a4f04437883d108a02dc7e5878903a235340bc43b780ee0eda5c7c077183d2e0e03b8b83183d2e2e24890ad104620ac2c2812513a205d490090c49707056485c8853208210a403b8859176e) (ReplayFast.packedGroup 6 0x134a437c4cd09960b5a436c41d2a421202432c2272835209604b8fa88947107425146ef8b26444234dc3bb09c10c6e2928623212e125c42a953921a909ee9dc83a8834318b41d4881510c9054e1928eb881bb18d4207407780ee01b413d8f310b0e054c1ee882501ba01a404881a11312261c5ee8b890c520c6c377869b030a064c559886d0122225c2108b7529211a6e7988b89063618a4559869b10db328c3dfc6f5226643a4390469b9e622e2431489871312161c299909f09c21bac37e8701074626341e483cb1936129420e91cd0d362dd43ba46ef81223cc45c4831b0c52261c4c48069018a03fc0788ab321ce082c1778ca30a6604fc84f84e10dd60e8c222898d07920f2c46c41a180da037404888250342021c03481530a520f7413d858700ee1bbc3df864b2ada22bc24b886d124a21ba3dfc06d01ba024441286ef0342054c13d8077097219f422f8bb7276a3fac3df8629170e290c53347bf8a522a343df8e61052e3a5a377c1530a521bba437c86f14cd21b65ed8f7d149a2154252882322ae2f620d0c15300ee21b403b806d04f6161c0a98529104a03740488337119e14cc04381a1213e13840b186eb28ea38cc1ce83a3170655b455c8a8c970712e45ba841d08422e0a467cb8b024a06144674b8b810e024410a80f101fe031429981a1213e138428981631c660e74222847b1707439c491898309163342467c0b7018a0fe446888cf112d2dd62c390da957353dc2ba92dc953f122c91193b2931b14a43908fb707e9037613d807700da3cc460f80dd104a01dc5db8a8d124b290c60e48af95722ad206ec077151a01dc13d81530a52249403691af153e22bc092814501ba15d4abf859c81bb120c24b88c3156a26344c5841d07f2038c05b802301ba041a457d1af0b0e49248728311115e2dd42ba8a8c96eb14a42ce885513a23082457c53309c20e7424184971186262c21188ae95732f7c5218ca4953f20940a9806d00ee0cdc0ce886d824a21b454648c3892e230a437cab10dea4a6481e95248ddf02dc3df86ee904b01b413d8f3100ee307c036886f012201a413d81530a520f7403b88250dde192cab685750b3e21544118c21092e3a548ab84a51835209604390d107ba161c25c867d153e117c1e28a8d0e061d947c98824953f14a405b8a8d0f7f06ac2ba87bf0b3d21be036827b1e6201dc60f806d21a2054c2948077124a1bbc0d585750b3e214c42a90411056208c879886e949b0f7474a9251092e122c20e8c9c90df14a41ee93fb033a192c188956d0e4a1c842798c1d1842125c43783f0924b09ec25c810f00ee01b413d8765287219f40a985290b0e02dc3778575104a0fe42cf8f93024a215437592690339236623d8c9a90db14a451044d78c463e0a1fcc57524e24f320c3d27709ad054e036827b1e6201dc60f815304f6061c25a806d00ee149454681ab0aea167c42888531f964104897809311b20554a9b81d082a709ec0368f3100ee307c37781ab00da061c049827b096a054c03b85250aea167c42888531f9641041fc8125279a02dc08380cb03a2055427b90eb124a30821fcc0930a721ee425a8d5327f64fcc0cf90e502aa104c20681d1295a0ecc065954100450ec62478c8082a70fe413d806d0972054c0c380930a722a7c55c92e9149a19049a6956526ba0ecc1d8844510da141428583d307aa4ec490e4ab98a72024c19b914121d6144c0b1840d0766054254fc06d030e14e4049827b0972054c33e8f3100ee1ee454f87651572261c89f4ab980ee50e40368539012609ec2c385250aea20942cf8f9310aa1bac41587230e3e0c44310919f21d52a7e03681870a72024c3dc827b0972054c03b88cf227d163e198954687f301b413d80770a660fe40c380931aa612d484d83af234a24fc5af43f980da14cc868827b0972061c04983af081a144c8b4950884f701b403b858f07f22ae413d8529153e324464785810a6e1d9c3b785af0986325c6498483095a1c3c64683cb0d0e512c9074a9f80da2dd429b827b0ece16042d78483095a01dc54f8b8318492a7e5ba80770ede3082410c125104109ee03b827b0b022a7a5a9c50902ce432255cc07718322ae403b806d16a62dd47e684ad1f9a120c3b38533184a30845c1d27b18352e0634182ac96eb0fe45c74b5387f201dc3b78c1e957301dc2c2827b153f3ed460b43f980ee306455c83f90b3209ec03b93ef1839290e7d28f7c8f6f18a418d872487f301dc60c806d0b0a166413d83f90a4a01dc24885730b3a214c42a904110562a7c55c87b728722a340d580bb0c4201dc4128739287201b404891af0a661614263852526ba290c375872312820c4492481a5028a143c0b3950c8f6f14942b9859904f612442ce8ab900ee21544158853208221444178fcb0e662a340d587651842188c3db80ba957301dc2cc83f9176d2a7e42a882b10a641042998bb7153e1bac84e812510b22a3254fd52516c529de2ba8eb284f701dc13d8c1e93ff1a1c91790c691af4b64322427b93fe01dc0c38c1904f614941fc80770ae6235c5db859f10a618cc8998c1c91af15cc03683f904f629dc03b94390126149455a84950b3a21544158a7911ae0c440ce812516e929de04984bd14ee4ba452686412aca21b41e392db0db6180c153827094ef14e419b9141034a144c85580490819)) (q (ReplayFast.packedGroup 6 0x3e1c537518b963a49ac6258c570e161454280918b24eb1da4610518b8a4a2a640d5884f10a62154820882b231649dc39186eb24f6427c93a527baa3e2a6293bc311062e068c0a38bc2a4d72c749358c570a4a1c2c28885150a022a640d581f31842213ca89885310aa2f0c820882b231649cc0d1831106621c945b786210c5230b420984b524eb545461c52739532547c62b5271a08244ba8c5c093012230b45b78321231549be54c884f10a6410429285752a7e422c1888321024a2dbc936c091034549ae62b876900ed22660ac8323113149a6072931e99730ecc2b48559096a4cfcaaf91570232431c0628cb9222d0ece2b48559096a0ecc934525f953215d492f859ea4d3031c22e52638766022c206525f837230443e28a98a17b41040f790bd2116304292dd3cd038a2c740d881ef217a304246bc5f711ad442e300910aa4870bdc372462b83721cfc1bf8360844b08949e1862a8eb31c3c3ac523f870203bc3b185670ad6120428981e6a45f320c2b65229812e3e9a911c0d9053e4baa8c2d1850b3d486e37a831d245948467e9865d20160a0a907c27704ea083c113881aa0d341a485c520b824a4072793c36918250d96103820506c93c9603082aa9e470da46084e699e463c9c3558f2480e320743ca80709bcb0fb43cc428b9cb639a41458de4a41317b4aa74f81844e016c91f4b5382c62d4a32fc5950eba197a754cea91f023d743558f5e9d533d847b286b71ecd338675492e719c23bc2754cead1d9a0a247545201836e077a7a1cf431c8d46068c082df05d23ad28c0cebb05c63cba7a1d1811e85450e2bc9142a34707a48d14eeb82ca07b477551f18e1e166a8f7c3971cd90d8e8cf836297272e4c1c651df89d649b28edc3212b25474e8f885d8a39b083442851cb8a4a477c8e04889900a2224439906109d6482a041c16701063e9a7d8cfb11a7621428dcd2970ec546d619190faa35b4104a8a507b86da32c483d467b8cf6176254fc52307962a7a8d2c0e503cd3a0e74194e71cf9467e1b98282a33b51ec273909d08ae14c4912519b9c4a3a3c1758e7c9fe317ac7f851998bea0f12806c42b07d20ea27f8c4d1201a3fc437d449b8d5a11a424d4f37a00208bc0318516880f101c8c842ed9cbe39b41198e6485cb0bb47188ed105ca3ad2176c2ed1c820b8c72a42ed85da0b8479b42c38dbe0b0a3f3c0d30f461f9a8c8c5f50c9145e629c900f0046020c206517382ca069471b916181f245760da81dea12b12b484a515b82ce07a406f81dea2af024c29c8583075e4cfc25a94db081a04fc80780c523ed04e60898138a2a30f4c20842fb85f63dd24ffc48913fd451e08c81bea283357c4b0513f8402080c199826ca277410442985a0a26f14948f0473d83561cf286bc1f30126435a898c1f11f6916de7f687bb27ce16dc16151278bc20fb400092ff075140f63878bc68b371494311859b207a1c7a5f5c03d043717dc10d4b55a90e2d543148beaa23b14cc0a29450a22b0594992511182ca41740ef810d036a439a885c3032941442602790f9804e01ca656c5e103f60ea440a87dc852f0a5c65650f586fe06e4879c73f0b2a53f2295d46f050505ce29584f502e60fda878c533223943b629895308f5b08ec3d650e98cca0a0a86fcf371da20b6c7a150db8416397a106c82f20c2083286ac52d06461c8a5fcc12517f1433602d825d01313d267558ebf047e3a82717ce2f05ca3b0a14bc2971e920a447044297852e0a4c6fd4cad9d9a32b47a450cb8c3a0f6a864c3852a1e3dea441c12d1105431e08c814a89e70e1403b420d88e60834279920ca18b42e442e880f10a6410442887fd0aea1cbc1b581b106960e34857c287039142560738eb303e215542ac847b210b144c0ef50658d322632825c0270bba10c41f683a8a08f04dc6ef5045a24e3fde0da8e36885305642144fb98aea167a7dbc12f1105317e0d9836903a9075e1b681d681db03b462f4fb183661cbc8b982c483af41847e581d686770cec19c4fa5810a50327c7c095281d3d2e9f68f4a9d6707c49e24e9d8a364b52269c51b09a533062928cc09d0314749e04e798d9e4d0a737c52924c5398e244927a9c5314a486a4dc18a5a486a1e4c3c909e648a42404d3b836641847e5872f1a75368e1b6868719613566351873929960b242354d5786da313a48cc91906bd35363528ce29a670db482541d783aa075c2a684f09a571b64369845e99c70df49334cd1856e315a658cfcb20c21d4c3ac854d1a552926341898c91130db4402880d111241848488a4909e132b614a8dee994b17dc64ec0470439325e1148274992742bc0bc4c8fa53e52543a743b9a5be0ee410e4c8787420e742314c83899a132c1694c678a0a11ea632c6a51319318e25a913098c317dc43fc25f21951bde43f86f6816b09f405a4c5f883a51ca461cf9717b10ec61d888c3190d0ec624b83b0988f0cb4a2d4c27901254ca5fed2cd14092f6e2928fb0886712ac219482586622092066c0cd0d161e9a5c7c331012e0c3c7d4820f20c92e262559462871f12541c7463b8c762e225c5c3a523711afe34186be971318d42ec4b8782ce068a5c1c42101692ae6264929a956752a442846bf8c461afa533cf691e0e0a247904a4d840e51824c6c0e9124b129446cc41d08f9233e0ac890a915f0c8c50144d38ae2) (q (ReplayFast.packedGroup 6 0x1e0e280070b321dd20e2c1c51822001c61084f31422468c42a90ad18ae242c4678155163a06e41bf91a4838b13cc5088a990aea4a94845400789e6284454c92a51532001c60881578aea422a003c007163a027e0f79268800f13cc5088a99000e312c85c8855215a16144b489650e72149c0ac93cd016e45348f0888b06ce032c188817900d2042462b832528aa2dbc3828f93013e11248e281490282470c907409fa126139c27f850302920504925881a800f13cc5088a991f4213cc5088a99000e215485c400789e628442938a990aea21048b283a3000e310c04f817900d2055c61683d1095610342818c57121642e461088532082496c05b90bd02122c7406591e082af2a642ba84f31422149c8b283a312ca25a474083e9187242c42c384a5083a214c071845d208202dc06380c5038a4f3401181b1163a133477c8c10813f164c54c857509e628442939165074625944b48159163a039c04f8c2d1d0230e42c384a5083a11f423d80e308ba116c30b8505018e031433f9189217e15b204fc4f31422056458e80e709ee05542938a990956101492f868303ce0d9c04f8c5906fe30443c09194813f2acc85c400789e628440038c210ca211c462c83a710823a7454c857509e6284429391650bd6130c2c4896712c643640bc802d18ae1bb438d9365064a13e442883cd079e4184039878b260216e2003c3a709e6284477584f314222a6485c8853208215d4293884122ca001c01981c2800f13cc508815b02ae214c4208e9d153215d42939165074630b436e85eb12ce258c04f80070752204c05c877688e30e9c6168a990aea13cc5088527108245941d191a310a641043b48c2118ae233c845890b064646fc58e8c1102aa05dc31081b906fe3e1403491af081d027e24388532082214441784f314222a6427a815702b648f4238809f0c151b762798a111532152c20b84191872161c25a845d016e4a940d643a7953215d42798a11091642c4429904120920e9a328c15502b24c9458e43a789e6284454c848b2162214c8208851105e0f2c2ba8527108245941d38e9d0bd611bc75e926f013e4434305409f8136027c0d6460b89862a642ba858909e628444b389630ef61e7c30586510f4e1b7493946518aea162432892738a9e06ac068460b8a4e162430580d102b213e2938c77b0f3e0342937c04f02b605e241ec83d105e495a935c0e526624ce47cc8104a35f03ec0f351a389e6284485c8a98a31706e42b6435d8af20d72421c3232432242a0d7c54b108506b62bc812f0389001e2bc90410c6607148b281ad035e17ac003511982360d6a886c1ad038d3e063b38c589e4716342bc84c30362465439792a89dd7242c62b47b78b0a15b2398c7bd20824184429875509d6167a279cf2317861edc3988c5912ca25a462b9467062e443462885370b023cc40fa8f8122aa30e42d784f30e5e30b458e8c112232059482e87f31dd6312c8d780df2b0544367918bc30f6e1cc462c8a9920ce53b41b3836d18222c740dc816503d207827c0cf2317861edc62b83170e62519c62c838512ca25a429b85811e6207d48aa8c390b5e13cc6168483095a2c7429491191886059482e87f322e6312c20c83cb066e4eb48d790dd26625194341836701be27c47c095630c420ab495682709e471edc3988c590b1a2a6479191a318a2443460881b10e5e3cc42568c39188610648688c4b18ae223444e91c0a21b50a48d18c510a6e3c8c4b2896903ea462c58e81651dd641743f980df221a067a8c5c1f52315468e39887b70b3241128c5c7b709e6315a8b0c16506f64812892d26918213c8e3db8f230e6241161c287749e4714dc0fa85810b5d1ede23f8c510e7b1dcc610447f8e7a308482290410c66315c2928a990aea4d9442a882b0f6e315c0f98f231532071c0929249033a2dbc049847f18591ede39894671e462a64188832f06661c945e18b6f0c4244cc3db8c4b2a2a30b498d8c38a21f02340d1504583e6214c54c85750b3e16842918483185a024c0864f23953206ac0d88b1d1e8e304239ecc2101962a642ba8731208a315c29294671e46167461688551056039458e873d06ce390c18883330e4a18a45b75045a08a30b424580e91885411662b8f23812614e40f980cb0e62316454c85251e4630447a38b1d226e3ee40aa885324e2067a791ca9922ea039458e47318e6249d2537c84f064244923f9c16503d241748b090e68e631fcc60891a30e611fce54c876718a215d439881650362315c292884f10a6410484581250fe614cc6259143178607a49fd8b6f0642137e26f93aa8fe72a643b38c510aea315c42788532082422c09285250e6225944b4838502ca07a47bf9045033e0c4404393ab06ce4cc2398c7310ece3142398c769163a49cc3984781a576315a398cc2123162c74791873118ae1a946218683153215d40d5884f20ce2144429887317863f2c3fe882f208249e45378155182249bc1c681c90a7230b4143931708dd1cc63998a990aea06ac4b389630ec6315c1be884f20ce21cc608885110a62f0c7e587fd20824344950838d039249e40ea8c4b026a04a404d815f0f021fcc143834b0e620d12791c733153206ac4b2896906ce3c8c3b18c57109e214c820863314de2f0c8998c4b0a661614887909c94df1a8c54c896512d2532c85b95151872) (ReplayFast.packedGroup 6 0xd0e09291d082e30e7429988e117d61382035c6f71a0e01ac4d284c112e23304a5889510b160e741a18999136226b44d183cb09864a642b89255074a478c9f7885110aa3dc438c871d1262208c31488471e8a0fcc48b8171066222ea1a1c6f71a0e01ac4d284c112e252c44a4839d0c463dc44a783a512b101ae68386f70eea250437b8d0712e2161c03589ab197626b41a18597132a188c1ce80110742008400e80170e662ae427481a9109e15d44299041039226ec90f434393560d0447a83691f6226bc2ca920c80d7252426186f71282341c4b88cc129622544035892f0ae2122c2ce885110ae21e446388e10b2e41848e089510b0e0d042c5839d0742173c2e98021003a188c4dd846308b603d447382830e660adc55c90ff1de6386416b81a908da3c2c1a1854e937719ac15b8f82918f250437b897112a224bc2458cc10b3a214483091c110ba203c2c388c706820e842648021003a0da47c488c911ce06fc2ed9346925f1bdc46e406b9282341c37b806a89af0e0497b406b92c215e40d8858712e225442458cef016e321c335806b056e135a493c1e925ed23de191892f0636249a37bc7670ded0d1e1ce801100420d1c6b888f18e0a052a37bcd0712821bdc4db89bb236a22ec478860b11ed23c64dd89b7236a23c445d46f78dee25c2478c59123891bde2e78d070b921a9ca58894112a248f492586870dee46d46a38f648def07d430586f711e1492e47e94bb0c16231291ecd070b9e17243538951247a1a1c0f88e8ca47b267c3118951091a52c47ae85ad1d1143fe24690fe9a0f1dbc683520d8e663042683c94912a2258468390ef0a4651dc904c853208247360d895149a0f253c4a889610916148c87781b10aea0b144299041039202dc68351c582ca14dca1a51af83e2550a8d6c4bf03e23f32717c347253e35c2716c59903ed0b8e28d91e285c30b8471682df05c638ba8c0c85128ed437e8c090dea34725246a9894ea3270044010801d002e23aa892cd17133d1d4e39786870ea5448e42e880f10a21ff40d8836b06960a1c1c6435d862a0d72099c31f026543be0088021003a005c03c4ec38e72353e2cb81b915712fae09281b10aea43ba170ce2d1a9e0b741708ec2932709a45f546918906345c4c9468f8a46464a2dac68f0b6a1a42843d087038544362c29092a1ef46b442950cb85d24822831c5751d7213dc4454df98e5e47ec83193649be737cc6fc82351bd942fe8a99122a17b36ec11e8ea2a1630ddc30cc1ef0b2e03949348e49264a42c42b281b70a06145479b85c50c320a0c15750b183de03949348e4905520ac40db91b6a14f081410180e506ee0aa2239c48f0d0e11ca838c1df0ad2428282fc1f124d141261e5848d0d0e4d6c9035033825a15e490d501b846a3c4237bc6231d3117ae3878317117d0d761ae809d0bd61bda749c72f1d253fc62b4845a9f6f04b442c4fa182ca07a48384f8190be04949234eeb82ca3af607281de89df4fac277889c9d3b0dacaa64e93a1ee1d4a72cc041214e05326f1d2f925bd37867fa90ca98b306ac3eb4c578356216481981d298a313349864c4b818e466217dc6e305f5310e82f82ae8107024c8758083033a058c9b34c399dbe092c76c4c2d896a1182610c0490781304600e8021037e2ae2324c5c70c912f0e9ba84f304292dbe2bc8fb6963b06ac8414ab3809e0fb403988690c612a6616f82c29423112c8e14967808a406a3f3c5f5244907f605084690fce07f24b2c78b00dd01d60ba802900e9258e0cd94b480e3013c01685e707d201c480648cf8a66424a317c83b0c5d21ae73582891cd900d601a8ff08b6f044c2db483d8b0613ca3e5c5f725211ed611c860900aa4f1a112c60900aa08923c0c03f24f91cf674b83ed1d251b7630b8e6c8ca319446f182851bc1194614882871cb1185e6f382871cd5182e0fa80768b730c5495b454986da32c2278c89d0f921cbc27890568a7b20f474044f380964d5226fc091020911ce8e6929888e3149438785490a7a4aca1e6c36720d504ae0d5907d071a13dc402880720c2410489c8754824f4834237409d825e4592003ca9909e628440038125025e04b46258bc3098e161438293610fde139c62b909d18a230b41d184fd0aea213c4298803079a01ac608873903723e4c2b684530cd6105caad8c3880d70f340e78a99000e04942798a11025e312c0968bc326c2314462b83a71842213c429904110a220bc19185750b0a1c1484e85010a5a139c1d187ef185a04ac093896712c606c486293ab18b207241b387330ec61a0c3528c430796122c54f846f08e601ac04e9270879f0f340038125153213cc508812f1896315c0968bc326c231441d38c2106461614382909d0a0614b426f43cd800e049454c84f3142204bc6258c57025a2f0c9b083a7163a01b60fb806c874f13cc5088a99000e04940978c4b025a2f0c9b08c510aea1fbc6168c570e0a1614273896512d21da485c87b518b221445b78fcb205a471418483bb074e2c740ac81ab10d649e40e88c1106ce032c39c8f93058e4674224881b00fa04221d3c4f314222a640038125025e312c0968bc30b0a1c1484e85032649001e0038c510e7a001c6288f81153213cc50883a7163a05640d5836d03a61f2c8568eea874f13cc508800718a207c462b832321f644920e2c36d2299)))) (q (q (ReplayFast.packedGroup 6 0x9046e742398eb608e47a4823b04863aba3adc75b1872091c1278edc8eb73a8474f82551d4908e6119823920351bde2cb856d0a120782348c217042a16f400582828bb739dc2ed86af0d663a5a2edce750d5639ca2e4c5bf234d04ee09d81b10aea42e442888531f96410484081c9163217242ed8c4e8ce71a9491f413b941a06c42ba895312ae19cc58c836910e60e2c348885110a63f2c820905718be422c0e4815d02be026c017877f0f5604ec18b8c4c8d23213c62646738ce611b462746738aea472c62645db952a1da460e83811152283485c885d101e10d63b28435000d173e1c086a501de48fc3ad91b88b931cbc891458ba29a2c6221ad533064631321e7c2b314dd05c6198926c80d705c40358771128101ae0b8876f02e21bdc39c806b12e20e8426483cf12c2149421a85db12f21c3c1b686730b1606a42a0854d035615b495988a70b0e1a422c5c97100d605c41e78961086a25e43398d27119a22b44a7869121a203046778958886b25841ce8435126a239c52192a1135e0494096858509c214cc46244358a4a0db46938435119224a40d590f71f7110d618b8a80879f1d940b8c3cf0ed201ac0b8807712e10f3e0b883cf12a205c42e785c90d4e44144bc41718b1605c44b485cf0b921a9c468858b086a1bdc035897112a21f3434389b50b5a25444b8806b0dee10d42c588d10b9e172435387cd0d0e26d447380110042357ca58899f091a188c3058347118a05344d7812f1cad1f363e689b50b5a22e46af899e8f9b1c3c1b6930711461f3438787750b5a223c45c81a903a6465c27a89ff1abe22d4798899091a310d44a048b987ba123431194b11ee5162e21a89410022008400e801700f225c40358435039e14944a88e2d12d2123c1628853208206aca8a82b7129e468c6a9862329623c6a21ac77312c2173c2e487690d4e01ac4b88951086a07cc45644e98c4a0ad436244358a4a1da40b78159086a13a42c58fb910a220bc8308979129241244b4458ba962162c9d188e111ce234c343870f079620cc6cf84f8886b23342928fb910a641043c3895880d701ac49e8435232606e44474435886a2582419c833113e412221ad193117210d2463c749061d22f6849830309c122ee17b82f909cd22e604f86f6916704bc8ee4435886a464a454c165124d10d637b8435111b16147614435886a140c418c1b906f6469221ac43512e223344ac884f10aa42b42cb943502aa059441888ac886b0e842648ef9129e1d9439f8d4f0b0a0dfc0dc89710a4a2544243947710aa215c8568879086a48148dc815502ca1a0c44688a910622344a1988e091532614a1989ac911b22cca1988ba906304bc4858940886b25444b8852528ee21444178487019636d496786832146140428a8f8512920e741cf80fb01ee10320e0d2571062200c2bd84190b160e9429e888d038210d2447c591074213242c089a083ab06ac0ea484381263ea239ec255049e36da38cc52324ae20bc8c041278d0e049a37bc06b1279135e2818156874f1344728406b92e243bc4a8806b0e3214940d88575074e123c2ce885110a64184820876b09ae1bdc86186f70aea0e7434781c712b204942c2876909ce1c1449a46f78ed22312347c575223d137e192906289af25440358719074e15d4292848f0b3a2144830876b03e6135c29c8d53012635149c083332452137c9208155019644dc3b488fc89af25440358719074e15d4292848f0b3a2144830876b0ed2267c38c89510aea0d0403586f70a4a0e9c247859d10aa208c311868f09ae16642608587296207cc1ce85cf0b921a9c88a8e991a7e39cc60886af0e8e1cf226bc06b03e6254437b8719074e15d4292848f0b3a2144830876b1a2e52c426b876922491dae3979216874f1bdc1d3806a8e3325843b9806a8def1dc403544e98a62055e2c2839d002200840ab84e089af188c74a406b92e201ac4a084d710861bdc87781b1109e15d44299041038e04942748d050e3113a61ce84e88def2584682876b0ded210e29c85350a62258438cc0110042007400b8079109e214c82088ad232a256237bc76f136a46d445c44d792e201ac4a080110042007400b84d700f214940088021003a005c0d8884f0aea21444298fcb2082071c09286f7220e465445689211a8a423441288eb02aa415a37bc5750362213c4299041038e04941ce89590a6213a62c284e089af4504035446d83d2059426b434383d20c6e0b290ea82e31d9c4b0415791e2424a035c951073a341c37b806b0b0a05c40ab89b31336123c291831b117a425c429904111ca15d45d3908b068624ca18dc523073a14cc47284e10aea04943e2909682af25444a08d070dee01ac0b88585073a055c29990d121261bac18d846d09d2188c4a444e98e420c5c490446d8022008400e8017111e4244427807886371bdc4b0415792a2250468386f700d605c42c294b1073a055c4cb88b911ba0c6c273870508da393a18dc8b9064604949618c2682af25440b88525091e0b144a88171091e214c82084e9024a0c6c0ab88a686371614191831b02ae234a274c8550b0a0e7427386eb0e0a13a41918e2910aa42b44158585108611b446944e98b0a0e742738705116a22a418b89d088db04b447b41718b0a0e744cc89b7136214a4245817111760b14429904111c215d45d3908b1262) (ReplayFast.packedGroup 6 0x391403542239fce088a73bd0a9233939d634c806b1a05395e07d82b09a5f003c00f814d1499006e00d8d2e9c9f3c8470682871e0d358e6b18f0c9bef18541584d639c760b747844d119ada358c1438d10851f0a3c6fb8e4f050e3822727cf031bef0a541448df69c97006400680c88f6f131c3db4e45895e11ea71fc00f003e054268ec13722663e7c9b5428d9a3a0a32716c03d25a10a361468eaa8c331864072955c9c5314cc6e34e1989260e9421b4de3807203226e5cfd308c5371e2c28db7a34236da6e1c58509cd36de6f190929adf15d46b74d9f824206fa68ecd1d1b3d36d600681212031367e75382891d81366e30e92d9047135d62c290ec9adf4ae40e44d65801638fa0c6c18d1abf00ec0a54d53852a35926a7c5bd0b7e45f41414d478c024a426a2c03d04290a361468eee9a4f0c74096852d210d348681682769a371a9c2ed4d0785fe4dd2682c5f70c8933f6351871519c5330673e8e7b05b60b7c16e8e8f1cbe442c7124cbb9cfa397c1738e24995b07cc043819c990f1ce440d4c3985921ba2126cc39049a094c7574c399e22092475f4beb8bc21e9a5d3c53f21c522e6ac588b8973b3c9c58f4b9598a62a6c6268b918aea1f163e28f7c9717314c7be8c4c9573053c3288306907f21649509041107e3132540c9d11f822a02559cf79204d2a0618f8a12949f1614a644a458662443a521cd7120ee40724ffcf9f1d0123ae1bf88ea8bcf179c01983a893a32d8c7e08b708fb701bc3ed93ce937716eca0849b7848a26da230c58708c126de01394ce936b16049eb49b38b0e11724d8c05303f60fbc0149028898b15d489d81c288131314204851b0a42293a4d7c5670aae4eda4d6c52f26a126ae101820505552696004907e8e33293c51e8a450e3229024d1c00b2405268618e81310dea392a4cfc5f50be6424a4cdc8511f7105ee18e817a933315d47224997828a04fc9274995a012541457f4991a1ce067a4c2cebb173a3d0249ac31513d520360aa92b68f5b17f499a4727812209da1dfc2b7000d0ca60fa924885871cbc1b5838b20b6477c4064113877e0b0c1438d610a0a141c19481130e4e1322089c7ad0652044c16182871ac2141428384c91faa34946c98d8b0bfa1fc46c1802f0d66086430f803d053633d45598d1a8f5b0ca408982c3050e35842b28563098e141428384fb0f5a13247ea8d251b1617f43f88d830432187c005803d291633d48a8829907da0d7c5ca84d113091eb6264832905860a1c6b085050a0e1fc430f825b0e920ca46c587ad1aed1c9e9a587f086530ca4264c2951b1d0ca608982871ac2081405b8561099613242a9865d0fe2508419486370c761b547ea845d19ea360c6c383e9085a2e42194c2871ac24e9c21387f10c2a508408982c3098e1d246ad8cf51a4a364c6cb80271aaa014c3ee87e3102a1e4c7fd832882270a546c78113047a08c41df937b19e9044e0898d5a875b1974811411382260eb430a8d4b0496362a1d6c113046208bc02d8d4b049233d2089c2310e4e50041438d610e4e1fc4089829519f9044e4c882871ac21c9c3f88d2504a6095c01780b71b1e365c6bb8d8b05e20a6c49a8d751a36360c0ff81130136013c1cd84d10eee204c1d6499185fe33d41298d76926b15842638553248a3f7420084608fe3081426584c90cba17f42ec47278c2a1c9c12b8d8a8e4f33d42dd8231283d181611f91b285870b0c1df432980e624d46c142c386520bfc17882871ac20814331899105b20a8c14e8d751b2e34946c58d1b0586356a194c3291aed0b0e089823f23661fc41614329850e3584150829506521d246c74329850e35841028663077e0a5439386050651264626584c90c1e17dc2ec46059b1e18143d6c71d1b2d181610289331b150ca619482b7070e001c3658d9a865308ec16c84cb09922dc419482110fee17647f686050f591c9e14e8d5a877f0a446a5403f898e141427d8727077e00fc209498585f2365a0eec1dd03ed25a6040802292af3fb46aa4953896a04224a8c4c7099a142427d815103452526263850509f61044209844b248922c626384cd116124d61ee8fdc9267183c49848e587da2392498c4cb099217c4944492f809e01ca1e0c561098e154c92883c09253131c2669572924f34940ba8cf4922f13eca3e449b8856126a485c60d27b61bce379868c91fb026c02a846927b61f8c3d180d2851f3c746fd828f1de123de1908aec88ef11dc23c48f592be1e9a23bc5930a0a11dc2b648399e864b8471882e91ca9205e2f9870886ab0d54690449b8ae60fa440b88390935194608d814c8517194414548eb83724a12473c3ed075522261b6888886f307bc1bc48e5805a32b2470c02d224d22e624988b89167009c9fc48658a3622ca040c08110c90276290809c8ae7179c80642e38ae60b8a46ec24d2195234e01e90cc91a335bc035468981ce3aca212c0b30849033634480cc91931614a2f48c58aaa3eea45cc51f1715061e28f8186910f147c44348b584d650aa1dcc583077121b62c9886c8807100ca5346858aee1a12453c523212d228e04a934c911f01f487e47cd82ca4eb499847ab940204bc544477f808e0bf410a469b8b061a6a3adc75b0efe3e4412a82531b8d1dfe3ad8dc31db2095c76f475b8eb61dfc11e823f1ba51dfe3ad8dcb048a3c423adc23b0486)) (q (ReplayFast.packedGroup 6 0x7d429b81b112222c640b2846d01ca22a446892cb03be0d9c2ac81b522aa0e2418889551c6d0e261c488051012418441591c1219e3312488cf31186a07d415c8af312262444236909501ca44445d58ba5090613ba806c09f0c162c64661c09103ea14dc0b280e5033e49040ef8105066206d49b64c4f83560da4aa9489981be019a33dc7591132027c33d820c91332264806487390e626fa44cc1ab189243dc42747cfa2b2070a3acc007141a313480c8cc320be2efc80c8b190ece4b2c6278d571132510c97888850f9e50ec45286b30eb141feaa2953299872efc80c8767198540660038a0d189a2efc1918c49247242e266cc09f00ee2c62047c4b50372469405a85030a26498c8ea4085811e021464344ef8e5e16342774cc3981a46d46274c3f813e0836606820d18912efe04f8c1c87670ecc7ff409f952a1dc404f8bbf1e8e2c6461f9019013e07cc0d58c350af6330c2d08853208207240608c349987121c24a8cc30a863362661c4950922330a83bc32f20470dcc7214cad828632b25dfcbbf222a027a5dfcc0d16322efc8ba8c3f8ee631222a1c0932931027e3b98a95141a408c04f87711892406461a8769000e125485c88531006214483088550a4e16246278b19189a05648f092cb019615ec060866f0872497420b8543083213e41e48c3e898b0304262488b824a222a831c5670ad20d7a811cc0d152a28346249019186a482485c50198ee6406280dc3951e294066213900d9f823122804c37707313f0605d8a948b174bac06c81e4817702ec2c5820c9f73155c2b3845c9f0b0a8c084495981224aaa2c5c7690176162c88a89589af3024c6bc458b8b16083405d458b986a02ec3b4858b14192f6e38781528b1742e44299041036215d42c5895903de039485381c9016e18640859331094a01aa4accb1922ea313a2c5c36706ee162a106c13b183902ee54a80bb1819036e25c9170816b031421081bd01b602d205dc20d017619ee7d08b188ceb19d433d4757862e0e4205dcc35041a02ec60e81ab0aea05bc2c3873917b633f41be87651f0a0b64a148acd12b23134003884f10a62174820880f056e54cc95081c914de0c440178b6b18ca1d5c0488c3f1e12483c24782c91e323e1c25a8f8b1f253e165ed8765189a001c427951124712f6e2cc8d57189a313c42792cb17b621442a486830eea14942c3867d1f261bac38f862109721b6a75bc20f2659312e4df800696eb19f42c384b916ea312c22d40bb8176083274fc48100d502ee05d8bbf8ed2313a05dcf4701762c6223fc4b329b102ee0d58751070a15d43b8847f189a1494965884f10a62154820882b06e602ec5df832f1c8502ee05d862516d6106c72147d986ce1f640e34adf90a63ee256ec0e5255622860629166906b09d49fe8270886b07bca35420d986a083454a8a0d217221744078c1d181a20d421a8c4e906b307485c8855105616643a887750b0e19f47c98c4d0dd61c3c86a47d983524692106cc0d186a1da43ec8c4f0e7230d42c3859908121dc450681ef06ea06e40f186f70196105c20e8eb715ba2b7c5688687091e3a7c106883510a222842ce853f242d3ade06590b910a220bc0038c3f1d3f1a1c75b47d99d3e1da462785990b0e10243b88739141a2a542ba90b910a621544ac8007163225546269041105605648a691e10e1e0d9c0658f8508361f6489785870e721d3c184830f058e0b24107881b1f0e01f4113920f0c1e0ac23ecc95512b21bac2cd871f1852188404a84b504ee483c0848949081e4a7c3ec81bb12cd3e16a448eb916d53a7e6068e9f067607bc1ba83989d3f283454a90b910a6410474f8b188a8b15147c24de1884a0d5230ecde10c3a1c5a7c2c54321b93a462c6872f0af613be3b5841909dd067e29b81ed02ca067a49ac57f0ddd0cd62cb82d3059e320c373918a843712bc07387d322de3e140f7821b066a3f0474889350e92400619c88389ff70b4c1724935895e039c3e9821b066a3a4449a916f1f0a07bc19c4e9184024a4c9958108926b0cd4073821b0fa612bc49a820326565024084493584da2474995433584363e148b78699095e039c7e081ef066a217c800936f0da63a445a88335107224d471994b89f83052c0c6804102113a4611c875b007a520210dcf851d223fec80480e7095e04247e0804304353fee7488f851ff6402607e8993052d3ff6100820519c13fee07384af02123a4431e929101ce12bc7e0d1e51f223f4c6704fbb840e08041724e91895e3a427dbc10d0072042a7d8c7d3265604327c8c37b1f2124d649a8b629f3f038c20e8ef29f231a649a04f858d32039c257847d10be15a48424f839da23c841488e0c9ee7131c99c83b69dbf3b7c7644f718dc21c5a7a4cd2d055119262df86489e8b07cc1999248982301ac3e9859301ce30427a1c5e9065a4a4a788c23f1d2d3c2e1178ef38012004c0644eef80a618249884e979fce46ca424c4ff0a02187a08fc11f02d91f4e1d08e968d1b0fb44db45b384be1854abc45b18f3e1e943e9884903f216c42d9868c9dbf3bfc1428f189dbb397c76cce6b050a39b223cc39f074211e40354ec384ce2452759cf0d1bfe0a547a04eaf85920cea753c2c71ff93a96a478b1a9bc7029c6f14ea1815a042a74fcfb7177d3a66053919e8ca73b5c1428eda83fb194c0fe4e97873e) (q (ReplayFast.packedGroup 6 0x23c3b7808f03ea3cc429b8cc5034e2ca45a28b4f0e5e16048aa85af1682120c25681c1168d069e0478cc5099e330c84a88a906ce001c609846f187e3112076c0ed198a0db45b78a1281db03b43b7808e81db33140c181a704f2279447c88fb1652075c3ae872f01d9069e0479095142633140038c13188a0dac8ca90310ea5060e047905f163d04a629b81651986039419b8ff703bd023e0c18129011e069c609412998a6060c094808f05862f4a0d3c72f06d604dc2bc908b0f7a1ff40d39041100e41843aa838b09d60b7c3fa41838252023c0c1857919d2300c1ae8c7c8fef457410d408f8252314c0478aa917891c661c28bc51ef6284c406883088df2554003434b86da2c7a195cba5060d0b0e7be8853208221443fe851b0af206c4397836b256a0d2c1438b9284f30dac1b68b2883af06ac0d88b28825309e46298cc51efa214c82088511f96146c16c8579099e2c7c4b7896b107e06ac1b681c503ae49e409a812903922e4c835809b02be1ddc3fb82b3065509e66298cc51efa214c82088510ffa16342bc84c3011e1c6460981b10e5e0dac161908b256a0d2c1a4854f062225c44b68a13024a02dc13c82bd082e07a40ce91c701ca3e8c873408f92da25c40dc8c53198a3df442a90ad10a64104428882f0a363e84072837b142646947c6812f0d1e0554289816b0386152c0bc80c100d230ec0478add122630bc0038c450d0e11ba741c82d1f3533160c18c5a93ff40fc5da486d9cea0e84953806a8f8b27fc0e1435d826e1f12076c35d1e4503ae39c858701da3ffc01180eb10d930fe3438e9283831a1c0e047d78b0e42621aec7d70f7a1f0482087fd20c22104403834b06ba0d22095c36d025530a61b6813702552e968a283048f5713dc402880720c2410489c84748e230dac5da46df81de458232ac1370f550d7632a86df0a4215e43aa838b0e220d725cac203040209b25c5d2a31429060e3b3818318a62e2c554d03f163d060e5e287670305255615c8b7082e3140428a817085c31bfc85b418397160b64170857918a6146c2cf885110a6217442b8fcb2082203c43c8183173a2e4c83589bf056625543b28b4e92ab0b840b785790356216493c81d5039204a409a896f12d60cac0af906c830733f41be942920821d94566818312e2001c5b88b1f056e54cc0d58859062254540928c3b18ca02d462290e7091e25540d188430a0230bc933862720f125562ca85030a12145479b92670d0625520c1c37d159a1d9467e94290e7e0cc40488e83030625c458f920f03562164a8a812518762094554418386620df45668cfd285214540b3818324ce1a74352806b190e53cca4d4b8b88da0b82522d0af06951d860a18a448ebb04bc2bc9195038e06ac59442e18ece1d941704719825e133c5ca8c1285c30b845098c5325462c7a30dc6eb10c90b86170861a8e2b15e486c904d01390b8617083850e32432419c81b906fe1cfc1b291a50b9e055428a806b21461c54315827d053a475401e82750eb61d7238ac1b906fe46940aa8515214605a40b5873f0e2a34b411c875d93e64abc5d6471985c20e140dc837f0e7e0d9467e91a50b9e18ac0aa851502d605a403588eb04fa09fc851881b29e60b2414e8af304261c6419e932b10691c6611c830f04de27cc5d689d111150b861c082e11f8214548d281b90c350b86170861b899e304c5098b8b23290b863078381099e186c0a78385037246940b490c906721c642e4902521820b4c1708bc48e330e040dc91a5067205a439983650d4a01ac307871504be264c2fb8fbd25220d8404793a71d651c560dc838106ca1a940358361053a09f4995826c8e27389474284d11d1d186e389861b0bee1f7c32287152019186e0728713070a133c38c8761067a0e045b58fc10c2a501c30d90250eb91d863b090a28e33183c389902525a60e1419e83811f1a2e9418747138e3225b461480e7187e25b4614871901ce530c38994d30e2a19ca389c96d1852039c3894c2981ca1c6466285f100d630a432e90e1201b0e047e0c7330ec5331607287190e2630fe12f8b6b87020ac2389c71907021ccc26787631f1a46e438981b905ae0ac41308b6a971741044298b8a96d72dac1824c298e3224c61c082ae8e331a9438c476186fe145490247198e32080c102838101ca0aa23aed38706151c66035860f0b2a1d843ae871929a61d243a6865712624a3485b90a501ca30a412f9211055130a632b928d0596039430789310eba1d842ca9211099e0aa413088c72ae64b8a5dfc5091ef11c663ae876100d61a0ca6580e51f1a133c3a785590b0e46940f185030a261c64107814d077e38ec0978a128e332e94187826105520a5c05380c9020201149b48719025e38ec7188bab852639425d2c4cf16d70534020829687b71104227856c82c700540b183da95e71a940359074941b123c58b49558d8a09641218dc51cca040c772492581ce2492489c0e720e51d663ac89118ede19ea3accc4d141a2efc488875918923f04204867b187e0dec0dc91a50a060554289884f10aa20ac965943b215a40ac429904110a21624a8a83cf0a8e2dac42383e5114630a2488c09f0eb2307458c8d57141a453462447598eca19ee0038389989a1d6433d8389122240bc58c4911813e182a1c4c67b177e1d6404f860b201a30347988c350af6) (ReplayFast.packedGroup 6 0xb424d48e78bc2239a2dbc2dd0b6d13562bc84d494df29bc0474b299d3a023a56fd0fb011d0fce1cf83f295630cbc65645e78862179a3a0c7411871288e8da808e813b15e404e4573805a15ca508d513011d270e833808e9337027c558469b8a661a6a4c8c045142125be427808e819f2e5490740cd819e03324b6c2071ab110ee5ca843a90372b3440d4083873a020a287c50f16a51ed60f491728b6f09042db45218bc61ed226ac52109a913c61b784f092ab081491141318262486a49ad2a1011d242e04788f9870a0ce4a878e7c918b0c8c4ec478386da023c3879447117e0e2c09288090f064072446cfad1a065462439c1bb1ffe4cb411382b090db288c1b489e6907f023c29681ab1f7e0db4375920b21051f3e234890a8f930db404783170bd63e24a278125101213b480e882b17911d4e18b8afc87eb188c29483f48e630c8c38cc6230d13309c2a5c82b25862fe4390451da34238ba099c57d0a5e1234a7a40eb864618944e18132811f03ac047446f8e72131c2c887052226114c6b84329a3aa2552075c0eb06521d9c2be91310d1246b48d7905f000e30ec6228c2f18b61d4c609434b81ca1d54935432981d61dbc075854b0a3a30ec2bd8b1f14861d9c62d834b035603ac0038c451b461a1c40287bd20f60e2c0e3846f06220494194454b81d63cc428ec0eb0ece03ac00382b70a3a4d840928b1f0256316a28ec3851ef6316ca99834b100a3f2c58f92f1142513ae3a4909286372284084431381821f3ca9941c1896e15f4263841d126a53740dd88a12ac23ffa075cc53062607042ba80eb18262c7c837876518b507061c281c109d6434429981d7024a07a477581b501d603943e9846d06260c6c3988c1289d70c4c28e437f816e4aaa189c37f0e320d2c0e0808f0a6613ac0758c530aea2c7c5e2888912de0e2c092831106262dc404881a3248e055445192790a9630ba38cc37f0ea20704047853309d60e142cb8165037207a482e81d7286a456c9d6813f12da008a2dcc4191689152e7e58523133513ae0e090d1011d07160b281e920ba2642047c08f1899070650981c10e320dfc62981c5218a2ca20e0c3850e3207dc075837f0f9213ac2ba8527038a42e40e08b0b10a2214c09685b9105e41048c284f50386071c03480b70a9640d49ff8b4689d71f241bf871917f613ac5a547c986fe1f2438c81c5163d1f261bf8719011e1d640758b4b035605641b692790f9241042c287051f2619f4a8a8cd486ff0dfc62d47198e32284a36fc5850dbd1c661bf871918a6304c8628c5a8e33314c0478759111a1ce40dc858510620dec281816b02d20d9438c86df8e0a321c262c14921390fce2e085d310d90dfe3b280eb81d641120ebc16503d23dfa075c00701d60dfc0eb8b9d18a615d44398b1e86ff11b41f940eb800e023c33d837f107e0fcc2c2853301d6293c84e84e1073a1bf467e837d0e7e25b40a2c5d904fe2b7a075cc53027e0514092896d0dbe1a944b880eb098a30ea36fc575163e311442c848f22750dfe1bf873f03720d941f98165240a1654047867b0a66131c36f8cfd00d623e42c28a4f0ada427446286fd242920fe1f9808f21a219ea1f9ca1318a620fc1f98f2722990fce1f98b1e907f0fcc41f8c5314262c7c0e28c5a907f284c41f8c5307e64b042dc8bc4907f284c62983f32172214c820837d159a023c33d873f22260b8467e8b1f12e206ac7c3951518750fce62983f30e32284c609899917890fce8228c53011e19ec26b8c130e0a0e042ba80071426149c85c885310aa21748208823101e422c41f81250ce61fbc6e18c45185e0e8c24783cb07e605d4a99483f8a02145444d91a489af0dfc0dc873f06ca20c426b883102d205ac2818585107e4d4471988ea907f16140dc85cf098e1c1441f90f496cb16b47ae4a4383ea535a441cd71095a12ec25b8a4324fa470c2dd85bd1a35131624a84c489d70db44418315025a14fc2754b4f9cea310a5a2c48523e92d0687395628d37051434d4adf86b64c141b04add961226644f14aa9a16e26765798ce292df216462b904109da2b7a4aac1b906f625524b5d0a515e525561b2924e91f73eb48e948f9827e051406c475386d64d643a9473186d615d439787312115226e2ac81a916c9086e211821a907f427c05a911689d7416c1c584f709d644d229ec1e91dd50c6e0f485751dd622a40d48367038e410440388530716167c1888523063614f240fc04b081d203623d806a8feb46847ca47ab982a26645e3475d8b06039405a837b0fa648147c6816b0eaa008c7cc8adc8eab080c10282a88a7b267471b451d811e0e14106435d91a204a20e0cb0b062a27920c1c76f000d03b618a82b72a661a1c3d58894811f060c0768cc503820db40d5808f03ea3cc429b85790b021dbc8aa85af090612b41ae8c2922861ef48208fcb100e074c1c5815506220694048846e86bb2fcc5ff8bed17ee14741d28da30d0e0f2c44d881f20f61ae41f841c1811e07d47988537198a133c1c285810ede45542d788d1095a0704094c16503ea14dc0948e3f1efd0b0e8b685ae83832c2c5a28b4f16822d1c09b86870a79060e0768183011e1dbc0e0427980d64cb20e0c08f1e620704662836d035615e42378c3b0182554a0e0c08f03ea33149fd812519a204aa0d3c331012249020c1c0ed0306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c0bb872f23820dac44f89f11cde0c4419083cb24821ed4048890c82ef07b429b817706220c8492087b5012224120bbcf31212a1c3c867882b106625f463887f3110e04940cf415ba3820dac81b40eba05e02fe0768759011e0c4c0e086f1064604bc0c1846f0a3e03ac15b953322be201c404815b208218cc85681c3013a05dc05f80c104f50c4e2378312868f12341a3446fa12a023c076875908de0c8c511905f0306188c8df8833181511be84a905f0306023c23788af056e2ca2237c08f0e1e2b7c8678a1d105620ca1a3c623068d04a63b784d50ece2c843b3858122aa30c4076858122aa3cc42f5808f026619ec3b38c3d08de234429b8623074a04a40d3864b1ead17ae8f98c21033d04a61c2812888df07d43b388d10b0214dc2d784ad0906455423789b9199a337c0d387f307962ecc0cf8629104113563b38b210ede17ac3b38581226203b433d808f142a04bc191919509aa460c61887c107da4b0a2f5c76720be30522bec64b1d1218943118b9a838315e40e0808e8a97134421b43f58a3e188c8ff83f4896304bc844808f0a3e04bca8b43af891a537a161c5ad081907060978323209e13dc916413381da04cc50889108267023c18b80ed038204cc3548389026e44cc3df9213108a188c27b878905860ebc2c0876722aa30c21d7c3130ece279a189c58103e25642161c17b011d0706047831701da1c3c909867b0eb212fc58c853703ea0b0a099c08f062e03b43b3876f28ce484c33d40ed811e0e14076860b01da15f48aa84b1011e03b486881c1075e0c4c84a80ed011e43441d784b103820c4c0f68fcd090604cc798854b011e06c45dd857b09de2ef22a5c52f0afa2bfc5e681ed22aa290c5e58e63179d0ebe07681c10ede023c258813321a215f41d781b1238222748208f3116122fc40b281ed22aa4474aa891ce896303b486881c10f8d11be3b78730875f1dbc5e841c1875e1f242be80ed22aa070404783af030604cc076852f29da11bc5928b23148607d47318b2688df023c1d780ed0afa05940f6911d239e04948b185ea875f023c1c280ed0c1603b42be91550382060c1d7876716410ebe84a80ed03da05947e6905d0afa44748e7813f024a023c3b38c3d0af6120c18b852f0a7a03940d483af29ea30c21d7c06b0d521f040e580b725ae2d02189c52f16063cc452181f506262c121a3c6870d8a21d44179061209104ce04780ed070a182c09943139cc62c1a099c0ed0afa455418981c1011e03b409981830a5e290c0fa8b171626398c58a43138ece04cc59041c19e6203b2099d02f01db023c0998323068e288c41f80ed06262c3a076c0ed0e0a11bc84d81c10afa3e4c047813303060d1c191883f0ede131c2c883af162911be0e08133011e0c8c1a3883f0e1e060ca9988091056433c5894347811e04cc19183130ece0d1c81c8b20868f04cc1a3831301da1d9c047852d06464d840928b2b27da2c72189c18301da4d840a487050ede1d9c1894347811e060c099832301da4d840a4857d0a5e1c14849876f098e16447c98767068e30f493e83af876a41fc0d48fe8868f07040768767011e060c099832326c20494382909b0a96309a189c1f111063f32099c3130266060c15b8b2914050c4e0e08133030603b49b08125056e04ac4ec41c18ede03b42be852f0e0a424c9b08149098e16440dc8f9303823fa41da927c838306e423740ed811e03b40e08313064621b43b380ed178d0c4e047950f01da07044eb87670f0503b61a38183011e04b40e0831701da0ebc189808f20b22c521d7c347025a023c296818303821d9c18b8689215a452c5904347868e07062be91310e32023c25881c106460ebc436c83f15f91c66047871909620704191905f075e1d443878a2316de433c415909510662f3a3e3c767178d1c6625881c1011e0c8c3b78719161220fc398c76718011c66258876f0382023c191905f0ece2d4a258c08f0306070438c9059096204b419180ed0e620c4c59d4731811e060c39881c08e331d9c04781830962070409683230d12152e29690ad0a96452c3118b428d13023c1918c268963023c0f888f8875f060c3b3808f03820c8c3b78b4b184d07064fa81c1068f04cc3e489d8838327d4076876f011e0c5c84a81f11f9a120c0998007038228d451b857b20be28640d884ee838307c47e68483212a14bc2be94f5113e20cc8e0905f143904ce3b38a1481db0d1c297857d098e164407684b1225a4cfc84d83af2356268c4d2817d0dfa1d2422d93390046107c08b8ba481db023ca8791af0ece1dbc1a3808f026603b45ce8689144620fc57f8fb3161223a439c854b038220cc5834689811e4bcc3448c0081db04cc047852d235e0d1c09681830f8e4164511871911de2c8c39c81c101da2cf23e3c183011e04cc29691af0ece1c645a1815924691c6638c808e826746bc3b3813313ae1e0e3c18a0082671d9c0998a3f0f062772099c76714a6023c099870f219e567c4484133811e1d9c52986230a520d1c4f388c1035604cc52382b70f8e21b439c81c08267023c0998c2694a71dbc4f187c914a52e962ec83d325b2102a5cecb03107e2fba5b7cbcb15be2fba5a9cc0115be2f425a5c54b000e188c61847cd83d21f3223cc4791f392d1e1f99170834f07a40d346698e8619a25a2c0ef1f212a061c28a808937) (ReplayFast.packedGroup 6 0x2d3a1dfc12b12de217440788551056214c319904110a241840478525034e04a43a983bf0e1e4a3c3928afd0dd618848998b1909c604940e1913908ea54cc0608683000e04cc58a43bf811e04ac4b7885d101e069c3a98391077e069c3b28b2083830704095808f034e05141b683cd879e2bb20e0c12b03820efc1c4c08f0eca067e1e78b72828b25bc42e880f011e270c1c5832116a104ae0948145079a0e240cf80bf21a211bc62485790255067e1c48129028a0f340cf808f070a01dc1b681ab0ea202fc3ba80bf12ba25848689429066212c433e83f109aa3adc9be44b1817e31240488331186e3eac25880c1185631043e280e90d323e0226ac67d07e203cc14f828e896302fc6248579186e3eac060951518561f0c1d284851d050fc604885870cfa4aac7c988a119f2020494f92468713023c05f959d025205141c483cc833f023c0cf80bf29f1067e0a283cd011e0db40d5870f017e416c1c59447117e539429f872d0e56201440384ed02ba057c2a4943d20822a840e485df0c0e00bc04d819e87130db40d5808f0e1e02fc82d838b288e22fca72853f0e5a1cac402880709da05740af81250dd61524a1e90411542181c0e485df005e026c2718389142224b449587a68713269c4d487a6833f256c47a4177a28e15b20a2c129017e0f341f8814521a2067c1188331189202443b280070712303c15b8369011e15e405f895f12b606ac0948c4f20fa0e34803815509ea13dc0ae815f100e202404d90411056208c0e38125026a05da1c4c007017e25744b083310e6616541be8cfd2852033c15b8d6b04f630dc33780c11e3a37ec3a4874d29a62acc7bc8b8e84f70b8467e85871f0e3e4ca65866929e5067e094814521a202fc04784d5017e023ca7c81ab06fa0b843b28acd0cf6147c2bc8b6d0962001c3128391100e20244059041105621e40e48725016e1c2c671899d0d061a9436286c118821234335842f1856318c61b417790861ddc615878b02ed05160d58129017e023cace819f028a2f044b0895d181e28441b48c490a6616143b280072a1653bc81d880710121bac27b90411056427486781251856422c5af827a828b067c05f8765000e2f044b0895d14220e240a282b7017e023cace8f0c833f02fc047819f09ab2db4607918f01d5067e1c28337011e02fcace8cfd0eca001c5e08b6d0c4a2844895867b0dd614cc2c2910d033e3fac1058ebe828b1ccc1be8cfd028a165426a41458e021bf40a244d58b0a14cc2638091221a4274024818f027e4cb4ab1810d08962aca258c2b316d912665a6876516910f3605f8b1b034f04a404784d5034e15d48e58fa109320f3449e893909610f3624c90d11f42023c2ba91cb16c230344548321079912664b7808f1f4221544158853208215d48e585250e1e059405f8385176a24f449c83171386484c9478367041a1bac29985850931069e26a8129017e023c27881a729f213c40d388a906ce3e8404780bf181e2db48c691c0834f03940f4816520ba0cc404881a70b1e2e5408284ff09620324489806a89e314f40da88a906ce3e840f4816520ba023c38780bf070a56744b0895d1782303c87392132382083445288970746203c19b93371de64f7406d800689ab04a426a846d09e117aea9980ea89e325bc4299041011e0f3c2ba84f116e607a429e912927f513c65e3916313851356094846d07e112c629e81b501ca07a40b2905d034e163c27f89688933226c4cb909c88df02fc60743f1817e31521d7c629198d0e8e9d6957686270a141438e5f2526379a15cc71d1e3509ee2bd8c36838325bc42e880f011e29bc3ab8b50833f267c3224183a13e3f82099c4b90cfa1b6a094c08f070a02fc09481f7030504a604781330252067c05f8129143e04cc04786f915bd04a604781330e1e1d442c680bf070a20c428181550a2604a4292896f079e214c42a904113d61dd44518a070382282c1e584f90986151c3ac95150eba28220e0c4af168904ce04781c1056e09ec50a80e5025214942ba896f0266214c42a885d10ae4104411880f10f254cc45792b5016e54ec2c38c651416123c15c8a07012a254a15cc623075e0f2c36283f10cd61a0c1d18dcb126109ee0e082b7011e0e140dc81290a4a15d44b783cf172621741b3880f2a660c44a8789d11156285445680e510623e3428a816b190e022491d41c181d628520cfc5752396280a0c1c07713b1056e1c281f7121504ce4b7885d101e2a041c882b913d504a605f8a0e81db0e1454088d4817f04cc0c1808f017e056c8ed836d0e1e03b41c2860b0eb215e40d58599025105de03783f482b71d9c0478385017e182c50a413381da023c1c280bf0c161d642bc81ab096104ae1b681ab0e5e13c459490410ffe2912094c2b7137e401c83e907b0256554c40484f502be1a1c09a80b9018220ac41180d30f3e1e943c7882700de0fd424c944081d71d9400340bf817e060c0fa8ad4817f04a405f808f118a060c35480ed0712023c09480bf2a6620144039061208218cc4ec812f013a44e40e183a3242e02dc0608b170fae2c5205fc581026603b404780bf0a6e07b42d7876f0cf603ac898909511a23cc40c18177033e056c188832124821ed40488906833f120c5e5897b18da31ac0d387b508322ddc188950282ef425428f84c3090607b429b870f0b1a)) (q (ReplayFast.packedGroup 6 0x20ac047802f064605bc41880cd02aa40f495790d50eb21bac075c58501d504ae05f8bc1005e04b40a28751070a04ac047832302de0ce447c80b91c8e0e0437280e502523ce47978e1b031a052c0ff8dd1004a0104024804f1bfe3cec04d839b01a21e7c3d0877b10020afc1b84145825604d601780bf08de288c62a412b826a02fc5e08751017e04ac0a282b709310516017812d02de023c418815502f61ecc319913309ae1d6209ac0bf178200bc096808f064605bc05f92c520661d642c28b1b02de20c4281815502d24c2c9a8412b805e023c29680bf112a05544188b1a825305a40da91a4822300bc0b786eb0e0a21943ac40eb811e00bc191850302aa222c84e40cd92de214c8208575005e023c19192b7138604b40aa87d8817302fc017816f02b50146034808900fa05fc9988155237900be095896f00a202e442e880f0eca001c0178369137d00be047812b00a204a4017896f10a641042ba908b024a03ac0b880b90eca001c1988091248e215c43c81a7019a473415b8367162a3f046328683162e36b42478b132aae1b12075c12b00a202e44b7885d101e04d41b4838d056e03aa028c129028a024405c802f06620144095896f10ae21e442e880f10a6410404785750e6604440d58935039204940608171248e30243b28c65000e302c4df82b7091e0d9c3b186831b5a1b14aab8c06828b0144095808f079e2d82088c1a700a22c3a05cc12b022225bc4288fcb028a317c065885d101e0da442990410aea4ad405b8129017202440849175035654544df8c3d0972001a0a2c12b011e25bc428811102ba0db4a1e80cb035602e4028885d101e214c8208575025254544df81c918120514003415d80a23052088c08f00a204ac2ba81a70222472c5874111834e2c8205cc051005e04ac4b7885d101e214c82088511f96023c2ba8129017206ac0888311064239fc0e981d502aa032ca8a89bf126a0e340e48125050e02dc5be8e7f21a21ff40ae91cb0a922de4341867d255654f49da813282bb43445bf8ba3068a210c33e92ab2a7a0af40438fdd0bfe0c2a088c0b900a204ac4b7885d101e023c1e78e7f071502e6028812b0aea069c0478111064202e2088cafb23962bba05cc1a700a204ac4b7885d101e3d2c1c54051805e04ac09480b906ce05741988acd00a204441708935024a05c4a2e899c8223044405f9044822302e4028836d025625bc0d58739005e04a4868836702ba0cc4a148853208215d43b289792a2a02440e48c3d019e02dc33e86411a563f7414b405181720d9c0178acd0e7204a486880bf034e0574095896f10a618cc401904110aa15d404780510eca001c476827b162a0304a8a866f092a49fa028c3850eea0cc41b39429105614942c486a90122057c1c388ed16322c846b48dcd019e1c3c36986d90d9e18843208f1d1e323c7c38f8b130bca0f8c327849107d213e4338916502220144425816082bf0d9c4768b21019e1c3c99d415d825625bc429904102ba06aca8a808f079e02e41b3802f159a0db409d890304f62d9a0aec15d02be0adc095896f10ba203c04781a711ee0e420afc12b034e023c1e78af682bb02e4095813506da0e2209dc19f011d04d609581a7079a023a05cc0b9019b04ac4b7885d101e312a05cc129005e50a4095896f10a641044288fcb011e15d40d1833121a21d940e081ab03a6075427b815d02be032c04887d3172a0fc4a8a8935039230f44a6894b0176049409a80b91a661524923872d0e561a0c42f8c330d160334378813a838300bc3b2812903460cc4a14812b12de2174407885320822144830808f0aea069c0488b9511da2c848fd838d0a9a44e40e49515024a0a5458a819d0cfa13547a841a3825200bca14812b12de21744078853208221447e5808f0aea069c1e7838b062223dc0d581d5126a0724a8a80cb024a02dc526890316ce4aac05a90e6828b02dc4ac40e3883a1294071831a827725bc42a882b10a618cc047852520aa1c7c269813517d500be095896f10aa208c4158853208221447e5808f0aea14940d3812903820efc1068bb5132a246c48f91752a7e4ad4845905718be05145e38311064200bc092815509ea13dc0ae815f013602440d188430ef214cc5dc878d0eca04ec45983f5000d0836095896f10ba203c42a882b011e069c09480bf070a0c5c4e18a112a161d5c49a8f4b041a24e409287650a66138c52780070dd61bf43a4872115e61acc35c8f6683830704118812b12de217440788551046214c82088511f96023c2ba852502520efc0d589350392049405b802f09620db46998549287a270c1c581d30e56032c04d891b123e0c440aa84f502ba057c421877901222ee43c6879d021201bc069848307ee2a7c2f080cc896304ac4b78853208215d41df81ab039202dc49a81250382215c43c808f0a4a04a4258800709da2f1c1be84f106220adca8a8bbb0122163c0aa851523c23f040658683021236b425a959a8b1f001c0d18fa90a022ee47388fc089e348e44b744ed825625bc49a812510aa20ac0478525025202fc1c28317138628441b3867b0a66138c52786eb0dfa486439191e10e16032c3aa899d0ee912c609583bf126a04944b781c110aa20ac047852502521d944bc8975178e0c5c4e18a1106ce355c29984e3149e1bac37e92191cea478406582b10452) (q (ReplayFast.packedGroup 6 0x7fc06081a31bfd07fe5d08cd483db1d243a3843f0f6e0d5c86f8397257d04ee09d810e835f052c8639484830f01440b7814f0b0a268c0d790a90082052c863811b030e323c64e8739135e50dc0eac101033f21ac74541879a2a33840bf81a70f6d05fe20f8fd3233e418a0adc16f005e26246558775063a056c33e90a91922030419c8dfe82b7053c2c2817d134a268c0d790a9008212e445090c7022e056c8d09321191d056e2c28d1519c2056c0bdcf9321d21d3a0adc4c709b61c0437e87450f6e107c0ad412d80a205c4096817b1c7604b40b7802f0eb2061c3a48e550dea32ac3b88ce5056a2eb420d817e830f39440f68293052a0a242c38e31030e411a0bdc5851c76067c14982951c62377c8d08d471b8505c6096816f005e16043b9876f11a207540a789a3134a05f40b881af016e42a402091af1142431c08d81c30f7a3f2c0bd8cb316721a849788c6906ce4c220bdc12d03861f04856882b005e0c7469392c31b822cdc31186eb02f507563b787730b0204b40b7802f1c7607543ac81ed0e92395437a8caf03fe4a4c80041ff805e38ec15a8b8d208e03041488287192a38c471c84b725a2393404486b502120a8c72941ed9ca20a4c14a82891c62411c71c80431a8e029c7c9943683ab147480e8e310e922eaa0e9ce6d1bce0a4472f413b872e04ec07541af851e0a5c64781a78e7243a20cfce510e92370c8ce91a11bbe0a4471841718a5e131c3b785810b221d1c3a495751ae226b408c845302e1061e9568e3882ff04ec723417ba1362cb205fc02f16c5014602880bf178103366a28215008e0672028c19f02f6033405f805118a6257438781a706220ccc9098b6d013e082c2998187072605fc7528ec4834f069c7a286e5035e4a7ca4a8e291eee027c6b2828303831bd453341af83e60e64048826d21be1d2414c8ce0834f1c3cab39213013e14cc5b6820b1d76061e9ba87f5042905fe299859702ca50d43e6417b819a02fc0288a0f02f60824714809f18a60bbc188902282f71dc40bd809f02fe04dc2bc870f0dea061c909862106221c9cab3417b8ee205ec0bfcce520460ccc5d6820b056a3ab20bdc5330b0a1ce43b8817f02f64e0400d8ef31c963dcc99c8023014e33b20bfc5850e721dc434d902306660e4c566915712c2001c5b68c2b02fe0ad41a38c40834737bc17482970e923e0a0cfc0bf141d05fe252841d01d2319c0aec4a5083a5604377415b8bb239d496c8132819b033405fc77300a202fc2c081ab005e05fc3b7819f0cf6068c29b91550c1607d40ae815b191232542d781370cde124c34284ad0832327a0d1c02f146227dc68e8a26833f1dbc2c0802f033e290c8aa860b02b632546448c9f0cde15ec0608493083220a47f1419f8a5e131c3b78581035616440178a2f144e19bc2bd80c103921ef469d8a170e723dcc70487492aea1a047f481bb1359063676682db1e6905fe79880b8817f014401780b90a6e02fc2c081f50ede16bc33d84831e6205fc5808b39166e2cbc09b851f0dea030468e866f035d05fe02880b906ba02fe29b802f03ea3f34241876f1486547405f417b852e4b8caba8fda817f05ec81780be82f72ce45988b2d02222cda0b8cfe90d01014662a877300a1058645c8e8082bf406c736415d8c162f820adc60b195d05160178c2282770c746294135891213ba095c02f176d03b60178c18817f1dcc0178c2303da16043b78773005e014400380bf01da306c4da8c1681db07b429b85af090600bc076915518b903b601781b1182e216c7488c18817f07b40b2911d0a6e00bc5db870f0b2250d405f858b06ce04ac0d8872f23fa227444f87ff105603b41a4412b805e3012088c70f0d0e04441e5854482231c3c2c6862310660f2c73740ed8a52433c31182df0e3d03360178c1e817f00bc49f40b9805e2812047c3931e190146612802f817e00bc0b7838500a2073c0fb8077011d0146028808f019a00bc191876512de2174407812a80a303344b7808f005e0c8c834836710a6410405f816f070a01440fb80b91e961ce43ba8e7d01da04443ac812f0d1e38940d48cf282231ce4acc91131d0e19f458a930f09222c4a066c0bf1636014605c802f011e0c8c088896f10ba203c2f5811112de21744078855215a214c8208575019a00bc047852d064604d451193ab256a0e444bc813b12ea0d9c05b80c1056e30f400380e500a24aaa09ac96f10ba203c42a90ad1056214c82085750b1200bc047852d0646305449e89390e1e0f3ca99943b20d22d84003836701ca014409a81a90a8e469428181550a2640ac27c88a307ca301a09ad51503920dfc6044111819a00bc047832302de02fc09a83810eca303c00381b12a660adc83f88071012202c61b9041105621e48ca87590e0a426c61590cf0c461c2c3398fc118821a0ca9140eb9bfe3c341488eba819b023c017832302de20c40aa80cd255e04440758758819b0dec0dc802f02de20c40b4816b0a260554281808f064603343b284d70eb243648568809025754cc00340cd8e720d94017808f0a5a0c8c0b780bf258a31544b0858d0dbe1d64261812f21b21c548af87b10f120adc15988471122001c5b6943b11460f7c61540b9825602e44b7885d101e023c01783230bd502e6095814501720334047802f064641a438887aa828b04ac05c896f10aa) (ReplayFast.packedGroup 6 0x1ce4643835f05920724076836b0eb103b685c8855215a00bc09790d901da4954188831f13a2021460b41c98392251430d875886d71c142c284c4839320c4281875c817710dc1b590b910a6410417a802f086a15d40d891cd0176072405b8c190cfa444c25c84b086d700bc21a8a17146600bc1b54437805e10d460242f5805e10d42ba865f0ce606e41bd88310e8604a456681550a2a05ac3cb8ce30e7e23ac31585cf053a0b2413e806b133a4cac91d82110f5a20d418882f5025a444c946827b0aaa19ec39092af10a628bc40184368ce710d43cb80b9000e00bc60290b910ae21e442990410e621ccc1c0802f0b2e15d40d8868f038e072433d8125098e1614889909d0fde370ca3d866b242214043398fc107621a0c91b86c308920a1c77f47978b3210d43ba4437805e289c24a866f018210dc68c83a51452428451247318dd61c14432867a8cbf00bc21a87b306f620c409485090a2a05ac19e8a050e621ce40dc837b06c209f41af82c919f619cc3b1899d00d6532c3cb8c870cbe084c3a68585061e396414b47318aea00bc39880068f6710d43d5802f067a301485c8853208215d40d8868f038e19ec09287b18e0a370c7ea830e8f5710d405c46c59faa22ea1a5c1ef06ee4c941a58e4883170ccc0c5417f884205fa1cfc39f26890c7e18f86c48d9b543c5fe4485a1921b320d1c1a309090bbe12b82ee877b1c041de46f1813e1bc22ebd0d11c51083622b820c87e7175c1f947a7a7ee098a3d0c9ab10e518661bb86188f3b00646da47978b0e25b20b1c4cd02c509161228eee8ca7194c75140db87e6036a1f0c2451361089611f822482e71bac3828796810b2b3439c928d010a033a077d0b910aa42b4411882b10a618cc42885270b12125c31190cf02e60f8206cc0ef00d603623a1c743244d10d61bb843521611e665098eb913d51e5e432809e877b0ef46e1454186da1502390c3b123621c842ce40bba39a02ea1b5c57514620dac6fc43e1898604bc04e884707c205e23c4c59320ca493425791eb01d214142aa856702163edc1db47838906122c4c18b468eab22a41b38c8912fe31746459439168e1cbc3aa453f86da14fa396c72d183d1dee22a89668ef308bc11c4751a3fa1d421b5c36b14091d5e59a802f14bd15061c6853f900a22247e590610a8214fc69a475589064aca3a9d0410f0d1d4658f917515351cc65b18c2517b6308a396c02f152d1cae71e8f2909a23cb21a5c5590a060d2a05dc0bb0d1f06c434747218a462892046c08d009901b60e7806c8e3304940a388592562027a0f2c0e71226144c0f247078b061c1a1aec02906b91c5682c8ae08e233d2c5884131863a1a1c098470b80b60262296cd49055d04c6296870f02621bd45d346f9896e117a379c67118451bc6599802f14b91b7e596802f14ad1b365fe8f7a8d8b05bc4268c228d8316f499746a18536204234dcdab1ce6094472d4699805e2a3a345c02f14e9041e07281068d1300bc54a4685909a2742338c02f153519a63ac899a8c5300bc53241fd809e07f2306c1cf03ed182e0ac852723c117fe23384c08b1b00340208ffa85cf0b9c2c645eb82821fba248c8d3021108de11b8491090e32022f2c1db03ed177601688e68af715ec46d45d3995e00bc5744485997e331c669848519b5163e77e8e3909a23c1a2c6cf5d1bae0fb47aa41a3996a068a2c5c2871c0915ee01789868a9b05a48ae439f873e0e84406454986aa0ac22a3cd4b1ad60a446874113822635aa2a2cddf1c061344706451d847608fc79f44f99bbe0b746fe4237990a121464d4233846e08cc76d418b80b6062c4b1439187223c6c78682591b990e261c48ead1b9a094478d44f783ee3a2a27ace210512385202ecfe71aa9016602c805c89e316dcac344ef81fa3a2a276d41d21cd136e2ac8ff0846f08cc11b8eac89af014c87c44d58e26027a258c5571ff112962ab92208933156492c446f995200bc571442d8bee3fca1fbc9271aed0dc62e983a115e60dc2168d38b05a10fd620e93be85cf0b9c7ab83ef1ba90b9e1f383e91bb10b6e16d8eb505ba38c216dc2db05ce390215ec09b057908de11b8dcc8313065c0c4851687e3004c005809887cb17dc3ef43e3a3aa079a1efc41b065a0ee21e7c3590dce0b5a1e6c0430096118a089c1131a1d0f2e32787ce877f365c6c184d11a490e461c88dd904a63cfa1c8c25704aa37421c5c2931ec50e261c48dbb04ae3b2a1c4c24b04923762119d0bd049208cc6e2437f9cbe0a4c7454371873e3a7a177c3ed05dd0da630686f3279d0d961028fad21d10d760ba8138869304047454347809e034a1a2c6b5000d0c8602d825d1a59030e013809b22121e5c061431b8d7a3a5a185c6cd246d0bbe01685e1125e21a49ef42bf81360f9c21685e10f310af62ee84311bc908362fd9224841302549748641265107fe6488ca3074a32120f6d4d1183d073654693d51515068e65b8cbd0926333a0c3cacf074a2b1a0b8ca4113be51b450d415ba80a2cba028c05117821dcc095413b82b20732096cf930e9e43a4670405180a205c4096816f029e16140ad81870e8e1d2409d8e770082115c22390c7122e443209dc12d00a205c40ad8187292a1d243a3877102de053c4d1942325c61974a45919f119206bc01d813b03da13044dd80e929a604149c7839704ee)))) (q (q (ReplayFast.packedGroup 6 0x29420a2cb5516ba2ffc3138bec810b2b3439f80851d4e206a0a1c495148104de293815919264c9a093c2f703061392042c06b01d20212077cbdb000d02ee14a8f18813b161c23540338ee2027404f903f013e3df442a882b006602ec28d80ef0ed22f1481e902306220ccc9bb872481df027c04e80331efa214c3a989f4813b027c01980b9013a04dc43086f5163d027605c8afc80671dc401940858b820dc2019c0bb20ee001c05d8033010a027404f82d906821da47be8855142a25cc4bb8126813b00cc0428157013d021605c8769164100ce05d814320ee027c003857502ae1c3c0198311065a4c4c3cc4033813e146c0ab870f1efa215441588530c6615d40a28033012a02141d093f100d502161b987391d4e34bc04f8085019e53ac0a340338e1e027c1a082d9000e3df4429863302a60274077839b128600ca0a9c73906e634bc003809f0a3615d44568a07010a47c43758146828b027c1a082d9000e055c387815313d6240447f814482a7027c00383730732055c3878f7d0aea054c0b8809f000e15d438781531efa215c43c816921760e3c50441698e1e3df4003857502a6215c43c816914161a1c27441718a361c3c42a882b000e189438f86eb0c96281c24b8391020605846a8809882c300f401d830e82af3df442990410f0e284a0a1c0bb20ee027c0ab8311065a050c05c8575255e4b040038bdb15d9055e05d809f0a3615d42cf88530c66050c0b9809f025e0dcc69787390a3602e42ba8007163e23b426f8aed028e02166978739270e0214195835f041e3ffa042c2c9058e194417b9573007609b413b8229052e4b8c32e808529a5051e1b98309188e0c3c16482c7041e206c996807d044e033c15882a90c1e4a02095c2b5227902ee3b880ba824f049c01940bb8ed202ea08ac4b50c9502ee04f80bb025604544ff414581de00ca08ac0bb022a3052019cf7d10aa42b44298633208221447e581ab0a3604bc432815923ce06b404e84df0065049e311886501de1c6c8df4115800e027c05d812b18263df44288fcb035604541978127012607cc7d381552462390a093c09f1efa214442a882310a618cc197870f20c220bc0f98c07024e05847218367181630245248cb0822b027c05d812b18260b640a283dd0a363df442a90ad10a618cc82088511f9606ac2ba893b126e280c097886502b2479c5ed81ad013a00ce376817924de026c88480330f161eec3bb82c10229051604f80bb18261c3c50180ef180d04ae09580bb813e05c40ab80b91642001c0eb80bb028a02e40f9854315fa04dc50691d8828b075c05c8575162647c437a8afc817702ec7be917510a61954abe40bb8362130c05c85750b1205140a3872f043608dc05d8f7d10a241842a7876b082e4fc458342378e1e02e405d89d701de2c0a10dc0b901762c2a0b8c171043645d40038c5b03e61c647a290d70af9086e05c8b2102e2027c28d80b90aea075c3878ab103e61cbc1978e4306ce4c8c00384830e1e4ea42478b130a72024c2a18d170f720434479932c83af02e458f417182e2027c8ba8b8a82e306c404f80b902e2410c4f34171813e02e47be8853208205c434789e282e306c42ba872f0b12027c2618f7d10a2153c20b8855104620ac42986332082418405c868f0e5e2794387876b240e278434193f1131a03a44ee8171079239748674157a2ea02ec5e34147817202ec586414581722b720a1c0b913b104ae05c8b0e81cf14cc2d1876122ed02e60738fa10171039e017812b180a0cec0d8812b017205942ba802f03d2051429280e70286423410d812502ae260c0a3898128ee214c820958d0395051e8468147068645a419b4157897a2d1a0a1c0b9028a14940f4833b025600bc0a18157046e075c101820512fe26044c1947710a220bc2dc925701962e020ebc0b903d20cec0a1815700d6039c29981450a4a059482e81b1025615d444b833703ae0244092813f0746037c7d88105090602dc2ce923310a508de095802f127e0d2a0a1c0b921a2039e05c833b01ce12f4846836b0172039c0b281e90126423429c833b097a4174095802f0f72050c11b90ab127e403a11bc0b901ce42341a18301067619f48c3853c81cf04ac01780e7046e0d2c10385c3040217544918e3f0e120b9211bc0b908da039c095802f183a02e40f4833b02ae05142928341025615d401788a90eaa1e0ca1c8c1906ce4fbc9918be281cf04ac017893f017211b41a581450a4a02e40b281e920ba0cec1a0812b0aea00bc29e94390ab215a42b581b51822439c073812502864cc41b391eb0eaa1e0c60c932324aa329a073c0b9025614f42b4802f028a07a419d819d21ca0c440738c19183a166401782370a4a4d8c4298803208250e42ba92c90dd606c48c3866b26d603042a540e781ce39121b5ce3f168d0d2e05c80db067702e42cc812b08da1dd20f2cfdf03c90516095814485eb081c8a9421b81ce41c20e4c377266105ae325853911ad04ae88a80b881db0e5c13b40bb826e2e4205cc12b01da02ec01784850172266495b815510623012095c0bb01da04aa0b4c007091e282a0abc4af02ae144c0b4821a82af039c82e87f6817302e4076c1ef01760ddc992850301da055c1a540ed86760e6205dc0bb0eca0bd205dc0bb03720bd421a83f306f620c43a18129159a140c0aa816b0f56) (ReplayFast.packedGroup 6 0x4940198c53027e339c63b8cd323fa06c4818936a827f043424181a5258a04fc63d8c730cde21dc0ac84c118de1afc24041599a86526431090d318e904fe28f85790362072c3de87c10f864184420882d23fa459466b83a50cde10e420c8ccb29323372041c01d20ee044200ec079066602447a282d9003a07cc3b983990ed20a6409f8ce10bae4a7c041808f019b00cc54d408f8a662b92041c1c1013d01e603c8a650ee2001c03c808f010600cc3b48b711c56149405c8311109e47bc428885310aa4184820882b0e461c9437586b309c6049442c9139240e2bea047c083065e01e43b9811114da1da4299408380f21dcc5b6808f0066020a047c1f30bae43440888cc1216a0bec65d408380f2299203dc07b0c4e1894664407b875e339203cc771046207cc03d864b012601e4066942f096a043a03cc08f01060cbc118807b21820a5c053877129460a0c7a385c90ed2044403c81ad025a16349cc407b811e020c197823100f64dd43488145842a4dbc10b800d0b7e0dcc16991011f2501ee008808f01060cbc0be87710462058c053807b1a2a056404990e7099a062c0cd814504164e14751419b9d960e2c78d415983e605620b1c08f01060cbc3b881f3271e0cac118809321b60512043c23116b62ba43138ac480f700440478083065e05f43b881f32042029c0ce807b010e439c7ff84cd09da0d6416681631aba1e720b1c093041a066c0c9832f0462058ca0085510b7613843848ba9013d067611888110536043422889bb1e15023e041832f0ee208c41608ced25c63384066808f0712058e008832f02fa1dc4118807b0316500426688a11375023e1188083065e0b043b892e319c2023c066d005285e192c1e9845708a2342a047c23101060cbc1608653270a4e42041c23103e60e6404180cd156208642de85fd0bee058c0ce854b1d32095478d8edb0486023a12ac51d0b123bb412a8ee08b130a2476b454b8a960a3a0cec75b01fe3acc0ce8255047637d414a8eec833b3c6c1218eda82c7020c11881f3019a2ac410c85bb0bee50041c8408383e60e643b8816319c20a5c053919f0b7a1714053820504620a6411c86471af243ac041819d0a6e409a0b1c1f307321d241b98163069604420b1c1f307320dcc3a687490e8e1dc41188ab104c60d0c18382f5271609e443785c725da1724908823925c650040b1457d856a001a276c011032613b210dc21b1515155e14f810c8a973a848cf45378a26140c8d4453385b20142275c7710d0112b6597802f14b10ec61d88c851936123465440bf817e2992214c29b020903668e380d8882f00bc471417d882e05f449f4417805e232a1ecc20504024b8a0bec771040a080467085d1040a08049718ce108ae24743a48fbb02fa0e3c71f439d8aae4c82160d36f042a010c147416388a20432088c16302220ccc7a280911c860a6400e41118222058c32e82050ee20084035936f0b0a14ccaba868122ae192c0a2938f08ae13aa0b1c111004204fc035936f098e16142998ced25c61d1c3a49339076e115c1c7413f802207cc1998f450122408ca4a86e50e1a2e5400e874d0e8e1d2467692e304521ba40208951013a2aca088c02100d604442998dc719c104463b49115004201ac2998dc7052e01e60088d150a6616142638205014e4ce409680c90dfa1d1438091570a1e01e430e811104fe176409f90e7265a0f64011413f8a66131c09f81bb0ef61382088c0a70a660a0c20b85c51ee2058a03cc011040a05744c6869f050501ae0198a74804300845418021005e0b045ee40218b021dcc29b81f50ece3cc43b785af22aa120c2568111005e2a245438a7b14fe29f47318a84803b09d4652826c802f4fd410c85bf0e06152a008c8cd002e16141ce80110a661384092801c8023004405c88ed002e0e7400e81251b861c140088971115a10a4490401d803a004405c88ec803b00444b8852500d60e741fc80b701821f5c4a7401180221dcc4b04017919a00bc4a088cd11a200cc4b040118022008400e8017128200bc03c454f9cfa0b7c747454b85ae0c22189c86b1d1639ac1898e6c8a7f14fc8a4453d8ee2001a28dd0d1006513a6830922a865309f419444df85123c04783871d1ded11be237866f0985131670d8e1f0e3a388a261cc91005e2b2a242c02f159111ae4c5802f11bd04465ea8bdf17c62f640888be0886f03142108460886b161426392e319c233b406287490e8e111c0bb919c882f3f4c0539021037e43a468a87b682e705cc0b4437f872e0dfa1f9c6cb07af09e4157437f86fe47ba093c2f9024d050e85c8142879317dc7e343a380a22a0a1d0c9ef16f6513457a439b8e920c1a10dc21b15390e3e2c188ce84f303a413c4371938202e45074325864a4e844fa436f9c623b1c2688ed086d71adc78d434ba1be1b9441c4343861e046c183433b8676144c1eb8870867720dc240856907c5069627f851303490cae350810486333a1c35e8e8886034bec52a92fd22350b063b48050846f00cc028421b86de29520ebc625000d06b62e4881682b31a6c0ac8da904ae39820c1c47315d505e617e8a4a82e7027c0b9803315ea2d6418c89ee82e726f45398a6310f629b20b8c03316d900ee01d81ae82d32eb40198a7082b31a6c12582491b61055e5b6803314c9054e1cb8e64828715d442785a10286)) (q (ReplayFast.packedGroup 6 0x19f409981092a7a12c48d08fd52226167a099c201097219f407285c10b9e15c430184370e6a058c31b8e75026510de2b891a1097219f407285c10b9e111410084370666161c26f91131f4a3f722b8c4b90cfa03942e085cf040210dc19985a101fa161c22d839d083e1d3c1008d4705fe0de431b85710265173e2c38fd504320e74a2b45a1897203942e082010b42077c7ea937909b5170e06281b71705168625c810b018a16822e0c043007a04222dcc0b90e5916862a68fb08b3f02547ee45798c3e01e22b8c637296d14ae8d0845a89cb3c5470082871df5137e2cb8c5109a708040118471009611720d0c5e107ce181c0d044758bc20fb412243f58216506408443a7a0a2134a120c2411db50e8613c82ac85d30be417b8544846b14ac15541f989ca167a0b8d2010045054e6b08d6b050a352a096c12d014e33820a2c5810e9d050e89e858f05120e9c7ac413b896a392a09cc8bd1b6d04ae133826504b60cb420d91a1072e3a241cb8daf072e133c74285dd10263fb40fd815281df03bc3538f250a5903be1fa83af055100c600b80ef1d5a00c405b829723de3c341278235271e359c76d4031802e03bc7568031016e4b8c14b865d0ee21dcc3a487471f0617b453291ef1e1a2db4174803303f2133c46487d50c9622049c7871d0df503be05b829101de005c14b87491da21d1c3b9877125c619745328e5f072e3aec5b680331192192c9c7871d16e103be15a853c804b001c15a8b50802f0e142d08017253e18049ba87051f860864a0f890f05b200943b887730e923acc0958139052a3cd472880ef1bb504e67598fd5070a3c2471d8f171b9a05d409c8813103216dc3fd8edb064e03341c841399e3a412c2f385731e360f743268f188257005c300890f26ea1c147e18dfd0b42005c3a48601121e3acc3b98219004a4dd416c941f253e0e146fd8ddf1b4a03be0ba8253064e1fe43d4813902e227aa066c6151a09005e7ea80170bfa08640238dc30ee21dcc0778169019a027c0958ce481df168400b85fd0432002c7ea80470bd2370c04f85452916051485f834d07321dcc3b88769003a07bc0ab809f027600cc2b88a9d01de270209dca97258a001c507813b1635005e1d0890f0b7a16ec2df8475203e24543b98771028a168400b857902862eb415cc2b914ce137c7a0871d1ec5050e48785bd203e067c05b85a11faa00740808a65073a00cc0a187b110a604949b845798742243c2de85bb0b7e11d480f819f122a168407e8390802f0e8448785bb0b7e11d402181450b420804889809d1c96032400e9389002d11d610087391f260274956819f072a4d3a1d0d187028a3f542bc839507421ce488989090b3d0e867ea83a1008e11d21d0cfd5074211d66e1859e87430a3c10c85bd0506004c2fb85bb0af20e543b98769028a168400e81ef2712444c896872907e208bc295875b0d0629945b88e2b08ea214442783a1175d11d6830847516e515e614785a11faa0e642dc8047043216f48cf80ad0af116e66e184d4828b4dbc7f781450d220a3a1b1c73906c64c222d0c77f1faa341c6e1809f072e1c4a2a2ce4f227a15141438e3909a23bf22cfc54b013d0ae653382b91e19163639c85870e9e118c7f290628b133a9428d821a8af3006400e8105029a44b41f841a5818e06920b8d0d102e10b3e090835727ea0b3a2a8c241279d152e89e8545052a39447ac84d11ed10ca67af8ec905263c62038cce1052e029c00e8de3204e032401280450a8603cc080854b06523b247088dbb1c623b1c1cb80708653150c14b8ce1014e032402280251bc602dc1948eb11da636fc7098ed5009e0fa42a880730f261fb42bc8ec102ea27f44fd89e913f212546908641000d15e61c2902d16ae2d6424a82ba8aa33ac412983971d81152e2a1854b0aa115dea0a81f88aa3376c7288e211ebe3c747ac83970492013c1f485ef130a07e4a0980748a970a4c70b8e3b1e2e373478c91ef00e301c40ba89848a873a2c72f82931cd914764d2938c8a1f198c03c43299be242a471a401180220ca219dc01106750276008809c839300440e441478022051a073c01101cd0d96008836482bb00440ae43e380220f8a13dc01104f5038e00880e289db004447d44e380221e820e2c01103891386008888c876700441d944718022228221dc0110ce910e6008924e883300448bf440380224caa1d7c01124a50e2e0088cb8819f00440674379802253ca199c01123a90cbe00889548657004428742fb8022206a166c01106f1095600891788487004431d420b8022532a0f9c01116bd072e008843a8383004490e41b380224ec20d6c0111ffd06960089330833b0044330418b80224a320b1c0112311056600890e6827f004488b413580224382088c0110e75020e0088fac810300447c3407980221762011c011004500763b8801100f20ccc0f9801d01060e641b38091034a3d1489f877302221da455890d1027a027c88a82792ac6043404080b71142120c09f8135000e4a6454d8853100615c40ac8aa3155619bc238843882b34a6442890610ea22a7209acae315ca2b9c5538a5f159647f40d98577026a19bc44e8ad31006150c70c8ac0827f004403c809103e600740888ab11e8a04f489f95630666069413c8081004602a4868810d1142100c05b809f01061da43b9839906ce) (q (ReplayFast.packedGroup 6 0x21c2fe85f10ee2001c1cb938f02be09bc13b829d020605cc35e86b31ec105ce21a8f1882bf001c0188dff16e20ad41278dec8257032c07b829b04ee1d6c53889f315f2182c5d6405780ae1dc49d3808703a5015e02b86d702be05cc09585fd283e021c08743af9dfe162c78c415f87320d9c043861702bd0a2e10e832d043105ce043828a80af1dcc0b989bb25da174404392e30bfa005c3a687470e9201e491b865b003a0dbc211821d065a0ebc02b4423a5c613cc02580470a8a027a1d7d2e3043a108c1d784778242046418443afa5c60ebc04f814d0a890ebe1d7813888474eec8e1810504ea01841f843af89fe14c426083af09010dbe0438d1125da17444dd92e30bfa01e432d8fe90f6e133404f9245229e151202bd2ed0ba226ec97185fd00f2196c91b810b021e015c01e8095043a0fc41b7847703450fc60d680ab036617640df436f9b12361c7f44173810e4b8c00b812b2011021e00d8173007203f40e4817301fa03fc6f18e87010e02542f4807a810f05cc01c80c9003a0fc41b787730036392c0d184230b261414043436f82e603c46f186cb06de17a412e82ac86df05cc07e801b0072378c0e4807a82e71dc40b985e90ee6010c06491ed0bfa4ab491b800706de043429584c1055a097c4a480871b2a34c43598d3e8a5702942c98837077b14141f9436f82e617f491b804323da4ab41ca82ae82e71dc44dd852b003a3bcc1b78ceb0cba46ec3b483990ee61a0402081ef0be20ef446382770ef205ca1b7c01d1c9633b40a9874d0e8e1d24559836e8a571dc400e852b065a106c85485850e924672295c9bb1e863bcc295810101ea50bc3518ceb0cba46ec3b487730d02010400383bd045e2044158816914ca1a9c01984ab1d36440a351cf430a56163e0808edc8a5726ec802852b072e47a2295cf43003a1dcc00383970e920434abd91ed204e01146e1840f013e068c76f829b102205a45328e951c4e04bc9d24519861a0b9433a4437a5a214aa211c4830806108c06281a280f733843a4807a84b3096439e44358d623c7a1f9c74d1fd20fcc340436fa33a0d46971957306dd01ee670858f0dca01ec1c9830725c601040a98ced19c2021c21a8351069e405a21ac01d25c6010403d8393157233846768153086901ee97180410dca054c6768ce100f60e64179835b010e03148a383f38e8e405a03dd2e300821b94670839705ea0d0c1f9801d25c601041cb8ab902a633b4670807b086b10d4043c74d0e8e0eda03dcce125c61d3400e8041072e2ae43728343060e0bd40808edf01e603f40928773016e054c67682c90e8e2acc0ae8457213611c404e90930a321a8c30a822b27222cfc043807b16d9021e1fc843716b6021c5d846e5803a4b8c18983950dda404488c86e48ddb33842c7c74d0b1d1b9697190a9086a053a2c7d2e3233a0dbe971809f078e44f42c7828506dd1b1e16c90df202620e20d0c6b103411b164358db289a334f468f84d11a811b0e361848d092e2fd2361cbe9091e2f9a35fd0e90ad918ce2848505099a18ca351c4ff0a06019a350c7471ef11a7e2fe804704311a763458a788d3719748cf468f8e7248bc98446858d16014453c46758d161dc45db4673853a3382330c425267a338220fc5bd083d0046102801086970b641a5408586fa021218dc23f063511d601684748cbf0384999432584620c921aec6c517850b7616e835c8a1f081428742f585ea05f232ac2070dc601e2067cea7019d194e266879c8ca335846b582891b1d19360a6830c8c8f3f549bc845e8c774f84431463380ce008a313c2f72929186e41c90df029e046c9ab46199fd63fbc9b7845e8abb407c7e985bd0ab917b615086da8bcf352c6c782931ad50c7e4e88a810d0a0c7c51845dd9bb637341498dba8bb3048418441a1805a06822eac053205235522e1cd0d1aa635f2287c60f0a1d16861328d448b1b307c05c8a8c862f00bc18b831513a515c6151810a890b089c0114247848e373a128c24d090a094475544df889a414a242c25704990e0609a8ce286671aa424a848f090a0cca19ac3b1005e137a199c785091e32320efc5f725220a3a0d2cf511df60a2478a419d866622640114111834a041c351838101ca08042cb819d0bfa4dbc57981110432161c13d84cb001248447a4419d834a3f54083838101ca08040ef8335018a031c1f185590ad2067219acfd5051e3f4c2c3819c83bf06947ea81070702039434e82010c56163406280c7203e06e41f141a5820e1ccc2c386a3040206943a7860104162bcc10e8d470dc60f3414788eb1fa506960838587070203947c682010102132c3a490a5034a4b442e0843f0669069608387330b0e0e040728f8d0402165c107827b2422170c9998022833b041c1c080e504020f3422d846302020672083c201020e07bc1bb81c9034a1862083c1df008600f42b881f1096e041a098cac7157e271c53d81311589167e5688ad71396268453f457182661dd226fc43715a612345604437892e123c55e42c58d8e4e7c16241df8266161c0ef91310ee9077e21b81330eea161c0f884b70b5e140c82e81df0bfa1d1c10c8571111e137a2b8c5030ad23af20efc1f1096e161c2d785030402117c22d839d028a15a46a3929f05f2077c8e380df08e110de0998fdd235e1dd220fc5c5083e0702099c0e50972) (ReplayFast.packedGroup 6 0x81c0248ce11a2a179c038835906ae1dec1ed841f0ee202642f9850f0caa185407982b08133066c1948397016e1dcc00e81ef01fa1774076840f07de0c0c5cc8a69172e27b45788f0f0a4e05d41fc4071809233842f38d15072e00c4103901f1fae0b3c20f40498e9200c201dd02106b2405a018c04903de00c4038807b0076193402b8583098e115c22194230e8e15b201dc07100f6015c018858309ce046c1e7803100e2015c2c1909309fa139c08d812500f6193400e877300920e5c1ca909b098e081c26f901724220dfc0958149021201a401d81610806026402d82b10d96400c0b9938f047227cc59f8b6d14e215d409b41498236081c13c81491ee904ae08d801d0ee6012403d839700e2015c018909b0592357c084829b04da19240b9812a809301c402b80310b06131c00e804900f605a4849815709fa0e6432b834d0dce48420b4c45703a5055e2c184e702360bcc80881d28093015c2c180490c9a0ddc0f181e1065e140c1dd90928093015c2c1820725c6467402081c8806300743b98071006201240ab83990d8e33ac03d82d100d60b2cab9830e82af01c402b804908ae111c22c8031013e00740ab807b20420d643268d390ca615b4ab984d082af0e4c03880570092111c22c8031003a4bac1a8864d20420d6437b404983a600c600e877300e2015c103839706ea1a0c351830f27122ae4a45816100920d6416481691a560274003861504da00c40ab82b51be51a8e0a7883900d701ac5e046838c9a015c22c844708ae1144363902106b2245c06380fd15720c3c64190170dde142c6c4840d0d860d821bac1ef00f50b461ba82d08caf0e641a682d082d303ac13b81688ca30d648748019079d05a69c7817304b205a2326c56b0abe15942ac835724210dfe05391f680e30dfc6708297014e1dcc0968587204e20e418780708ae315c436d458b9cd2162c35c86af1ed9162e2c58f6a8c531b447c2457985360422282c505099615e230bcdd325ca36e2210c4210f6d182e05c899a8bb320743ca80008b9f02446a245c3805a0fb4a67458b8d663dba2bec9a30bae35922a9c67d00ad0cee341833a89e7026c068431d938a02e4516412992d60e02008c12900210c5e18b8ab7063a2712066c25f01990f8e00e814e86c319d4003430783720dec753801106c10c0e12c825085c3351c14742b39d0a3a346d78e891cda0bbc7074213855a3f7c154420b853e0a8c7e0400f840e003c00f864c832f3c3416f8f0880270df4566801305c22672042cab5155a12245574059800e28a42448a2680271d9c671837d159a09ec10580130a0613cc67186971a9a0df4566873f1d4e14e40c88199032e13041878213010a09e4779810880270df45668ce304161cfc75385950566084c2fe808504f23e4c8c3801307c6154c880890903ee01641788b8685670df46a68ce30d2e2b3413d820b06061cfc67e85950b1609f41839113052e040481380c90652011415985c3000e0ccc2be8ca28b8700bc003833315b615f6237872a856715f415986288afb15f45c243078e9a423c2fd85c30a8e43d48798357060e502c18645c38202409c6f1830d081e0d5c0d18d8721e5162e0a992e31e6e4e6a181c21106fa2b3413d8ce30d2e353439f8ea70606423c2c5862b03ee0cc4393458b853a09f420187ac86070a5c6708101053a0c0c31f81a30651158e19a800689e720c40fb44198e9e10643ba44eb807a207a264c2db060a19d2033cd7b00ce184c8c84381840a09fc1c044818086173a21ac3070ce910467b188e51eb10a2e021828a85b70b6ca5c42bd9b9a37ec78e8f1b1c2e0af478b42419b9a090478643d79e2e373478d88e51db50c0e14b80fd04e10bae331865719c107ae26384cd03d60532155c6bb000d025e15582eb012d0aae04b84c7248a0aac7ea42eb8996180c7ea86410c720ba43f8850f07ad0ba62638d610ca20f1c17442ab8a0a13ec25a94be83f34bd40fb4097855607e404b869f05d6343a04bc4fb012e141404a841085d713246b54097812e0aac1748d6103f20c0c21a85630a0a154c27d9421081a0bac3a743f784be2452175c6d5274d07e60fc82ab8556040469b41f98226025e26384fb090222c41fb803d25be085496885a1012e0bac2a581f90eb21a72175c5c309e613ac68082eb1a250fde27d8505082217dc20688b10902132c2638509043a430445a8fa90e12131c1df83f702bd14ae25d81f689e7170c69482eb1b4113ae33582950b86348c1758d728903141427d84810f961042240c50509f6264c07f840a886b12d415543d79b1e35ac6c986af000d0dbe6b082e99a1e0a1c6b542ab8a0a13ec2068227a842102a0afc09f145600bc4e640879e020a1c78d405780ae021c0af92e30bfa08743a687490845015e043815f044e00c419682e900ae0aac3b883d925c617f44dd81630e920c241ca874d041e00741b7811907ad0ba697182f71476027c92282af85d24b8a155c08702be4b8c2fe86cb246d089e3b88057072a001c21a9237010e1204113824f9c0e1acc7054227810e057c688824f002e10d491b86810402015c68483970e9a1d247f4842325a20aac157822703b20fc2240c435246e093c00b825f02be0aaa21ac5fd049f057c04392e282bf197402b808709d617f42f885f902be05ce7c1938f0e3a0e5c075415f80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x183c18186a705d6198c48a825f27350c0e30787710606113c2508f8b079204b2181c60f0ee2161c20e802508b617d407991f90c850bce14e8ee88327064c7b442d7814e02946768153202d0b462658153040a197403c407b80f607bc012422d8b96010411683a0859f16143db8917082a36dc67642158a0e14120d0c4f51c2d046e3e591a11eae4a4c7b18043042a08c40d08f5d023603cc07e8e1f05ce3764016857325fe24ba0d0c7cb02023a2208dc043042a08c48d087cb1a8e4a4c1008313014e39b47448e851d161ae41b082cf1d0e223c2158023034216848cd854f023639ea0d0ce87021a36bc151829b0b86068473342cf9d0a3a2407a80ff056636bc14e85c31cc90b362f983650caa0d7a165d0df08690abe1cb802484a3328c64c84871869054612886168297052c1c78150849f3f4c8d083cd08c6029ca1b41e3820e07da0f0c50124c9077e25d84b7078507362928a76810709d411482770422020c06741cb8b7207320e4d01f052d066e132941e81ab0d5435f400581aa001406b41939e420a547064183852e3ff413f9101025a05fe37e870100f105ce8318fd282d3335c3438cce82af08c412f942102ad037e1478ce100864b7c0ef82b88147028c06f802282c33d047288f351dd2376c2db802900a625920abcf091e1a3b6c71d84f11b9905260a486bb06d505267ae86b91e31051e78e8f630d663d9a09dc28b05fa1c1a076c09f051e33840218ffd003a03b45338ce1051e39649228142826f1d1c3a4830907e2108409f412b849e0a1c3598f04810f021c7034121861a05f2055c45908ae424c27f8912804b39b409581370242023c67581470732009409581370242015c2288ceb2042023c05582050082043413c811926110486055812b026e029c10285431a6e010c956801d01da34e4090813b0732467c0a486650cce055cab9811907b6155a0abc58302820d549bf413b814e007402182fd218e3ddca1b901306c5048609581370a864ab4021812107be0a2c7ea82151a0e1c1c26a41219a7204ac09b80a70a864ab40218d3701560e648cf85bd0b9a199410e813b06120d3414f810d05ae04841ed413b8256150c09b80a70732467c2de890f0b8a34e410292ad008603b469b80ab083e0d4c14c829f037e09d4086813b0db23e2a0a4c69b233e3ddc2a140ab8292150c3a4812b026e05242a18ceb0732055c0c99021006202acab981bb261102ae0a4854300ae055c09b812b19d60e640c98031257e40b40b08039014e03c4228902108b2115c102909b027e424c385850105621d0405590030632001a0b0c14f213614720abc137025605242a18ceb073200c4012d315205a1d2428c830d0049052609b812b028e05241c9828b0b420bc42de8603203e418c88092ad01fe116a0a4c0a70732467c2de890f04ba50840a386630bb60e147448e65053e3c44707414799d63d0c1cc41378256067c02b845708a2109c7368ed91cbe3a1c74285e91e8608c41cc81371b5e09a412e8e891cca17841f386bd0c1218ec316413784623a1c01683e9026e39940298073a7a201ca09bc23104be3a240d082a51d1904ae07781d30dba023c02b817f002e1d343a38749025611240a3949525a2370c09b9482828f0074196946b06121a6c9c480b1122e22f2095c0571366042c8d080ad0d3651aa077ce8b1cda0a546f340ab8da61b2ca63843a811f02ac0908031011e010c10380a50ad6015c3a48627252617a47a180ed028e06fa076c2cd020d02ae047803100ae1d243138459233a115c2fe809f077e03b41f9876d015503b62ca80ab8156015c0478451088e00c42fe859301da236423d86cb077903b607880f323d102ae01880570e92023c3138459233a027c07680f3015503b60188749011e03b494985e91e86189c103902106b2051a076c08f0062015c3a4862708b2467404f845108ae17a410380c50ee21d1c33b852d072a04342018ba90ca502ae02b84570e25023e018862700ae1d243b9874d0ed21dc400b812b0156193400380ed01de46849688dc3001a106c04f8ba9029226cc2b0841d05a6171c7d7815709d6097c15880cb003a027c047816102d200cc29989fc82d3273c2cf847313a9023e04f808f0066060c2cf408f811e2fea0b0c09f134201aa0abc017083600f47de829b0b81052621f868e81df03b401886270e8e005c3a4820705e2051a076c74d0062189c055864d0256015c33b8747002e1dc43b487491fa6522c48b8019015a427c04f82d710de171c37792110d4e0ac412e8149021102ae095803100ae1d241b78d110cee1d1c00b87710ed21d3421192d101da112422981570242081c16b85c7015606dc0778022815706fc055810904ba0aa20abc36f0e8e344402b80310e921d3421192d101da114c0958017040e197c0d6412b825600c402b87490e9a189c1ca813725a21d1c1a6829f10de48443d3809f021605262248ba8826f002c34d842282571d3401880570e92108c968812b01db03b4157809e8257015c1ca836f1a221d1c224845302420d3c1bb81bf0156042a076c583117501260198532806300c402480998e920a5a024c0310e920122038c6b70d7a3c72024c5430ee2012402b8ce1014e032402280fd01e604047258397072a00c437180990be6143c03881cb04fe0b5a038cdf70c8901261ca80310dc6) (ReplayFast.packedGroup 6 0x3d7c1f086bd07de3944290862d1d9a00de2ef929f1ed1005600a803680a708f402987da806f3a2c079828f1ebe3c7400282a3068a3d9a002c0051e3900a60178aba800b03e46ed80051eb2018c7af83e9005a00dc01480651c42042406b8ddb009e3d647af83e9005a1aa47b1840f0db6095c49782a5053a1a5c3c58f511e062e6c3cd80a105e60db406840d7809e1aa43678f6708d208ec497878b0f2a1e4c3cd87af104e1fb406b83470b6a127c15d80a10a7e0e1c14c8f0280cb018c07c803706320892031c0051eb203e46ed86d91ec61b4478e8f6705de388400ac0fb1d15001607c8ddb002a063401b8029000a3644101806500c608bc1298ecd048a3382129cfe1248a0784795422f86920632101c0451a5a08bc36d85bb097a0f0a00ac0370052501c36c818d008a3c743678f671ebe03e46ed8037040600a400a806108f238842348b690477094c1248f411d863b32112c579051d03e607c81fb82063a2a07cc0f9280600da07cc037053a13bc14740379dd200dc6ed84ef01f23d640c6c0291faa0a5a07ccee9031a3d8c01b8ddb1e3a07ec71080f101ee03e42b8828e83f708fc2f08609006e376c35480550c0a3c4411287e30fca0e143d1883b0c5a0f9c7af80ff0206382403b84f2831b3ba401b8ddb000a06346708de3052d063677480372842376a01bc037047a3c7201bc029000a063401b83dd03f63d647f0823b1ec60fbc7af8349052d08ee0028fe10fce0a5a0fdc6a908ea0fa47b186d91ebd0636016802b1eb23f547664037806e533c7b140379e3a17541974029800a08c478e80291d9a0a5c0fd8f630c7a190436c92251ebe3d642f780370476376c1f48e8b01e63884027892f0aee1e2c3c68fed102a0eac267818d04c23ba46aa832e831b0b647a08d99253a063211dc029047507ee014829709de18840fd8e2100520a5c67080a71e3a00146ed8271053a3d9c1778f590447011406441fb80520c6414b4029800a1aa41118ddb00523d8c153825b03f63ba2014c2231bb600a41478e091e3a08c4002864104be3f847748f590db23d7c08483e90546135c7b389570f150a9e1118ddb00520a3c78e80050c4209d414d8e21021212f47f086290629088e014828f1c123c7400286a9012a09741348fe11dd23d8c7ac82231e22388415180f90db5088e0178e8b01ee040c71082bf1ebd00a601484ef1bb500a61a68f630d5200a47ac8475054e3ba2014c351069a00143548fe107ba12f436d802904463882014cf631e3a08c47888ee904b60a741798029057639443f5929f10ce0ae431842a7869a3d8c78e82a701ea38843688302854f00b41a68f6307da0d4478e82310d521b6c17982a71c410d461a68f1d000a1aa40fd8ee904b63d041c38e8b1ea2040415286da83f701a47b18231043e182423a81fb04ea3d643f28fe1234220ec1ee82ff0c5a177c7b4434d9e3a08c400286412842097c3f38ddb1dd23d64029802d0d9e1b647b38f5f1aaa0fa4814432f8d9e3d9a18acf5906070bbc7b342f385764f244974223800a088c1478ce1008647b2111cf1d0462001435482a31ece0a6c774805d1bb6378c07b80f9052e09a42b840058ede12e47af82231d9a0c0c6ed802b05e60c54069816f1e3a338412482450d9e001418cc0f31d1500167b386a91c42013c234806f0f161e4c7f6879b0f5e1fb49ed80050b6a0aec774836d05330a647a8431584460a5a179c223052e073c1118ecd0606376c01584b91ebe109c3548f1d19c20c6412480f31c42013c12286cf1ece128c23480050f3e1e943cd85b10efa1e3c41387e927b601bc24e82bb1dd20c5405c898504c229aa122c02b1ebe1aa47b186db07de178c12282f2863312e48bd4303844608ee2778296844704cc3b784270476376c1118fd51eb254f448a80d31ec605bc47082571e39088e11d8ddb026612e47af876f084e08c478e830301a605bc11183131eb20fa447080011ec61e2c367825f1fda3d9c6aa8ee8862712e410080c7018a0c3c8688fdc861f11fc3208f131fb2209409e900e860708ec25c828f2a7a12c4314804b23421b6c23f9113233108ee099876f04760244069423b807a12e42778646844705bc25c84272342173c30c8f592a7a376c11888e10235034e03884f6817b08ec11140718ed200943b88007062602f414e828f19c204047af807107ee3d8a05ec31306063c743b88007056a00941ca82af1e823ba405e810101e603f47af8e211bb601c49ec8f630fba1f440698ecd04da237473c8f6881a74ab415440bd855e009418983030ee63c743b88007056a382414782970546198c1878e21017a01549ec87e30f46034c23384890d4e3d7c307810309823d8c6ed83dd136d0c4e18187731e3a1dc400382b5055e3d040128f67028e1ad47af81011c120a5ca1080fb1bb6388404d804f06263ba42a887e30f261e8c26b80d307ba17fa189c0cd052d0c0e3b88007004a3c741578427060638241478297061e3d9c0a386b50bee3d7c25a887f06061dc40038f1d055e00941ca84271c120a3c14b830f1ece1ad472b8f5e861f3c7415a82a3053a198c7108ee9013601549ec87e30f46034c23386a70c1e3d8c35e8f5f0206376c13a8fd508210c0e78e8771000e00941818f670d6a0c3a181cf1d0ee2001c01283031ec61af4187c1011ebd0c0e01283950ee2)) (q (ReplayFast.packedGroup 6 0x194157876900a20c240558017041e045c1478fd302261d143a586ff0ee2001c7fe80230b8a198c09080ad0e2e0364752858b1b021b042b681bf023a0ffc23092611c0203040b48f5282430a3c3318ffd02423a948e38281090a0ac2090c58b019a0ac208bc771000e02ac011802500ca03cc07c80d781ae407a07cc7690046009403281a501c707bc75240d78cc6040405ec2b1019a3aa2055c2af0142019467082971a2a00c47e980b7203e199405583050ed20e8c53a82370f6e06a46b78bc48157338414b901f014e34542f38ffd004a409c0f79147083d028603282d902fa0abc01280a119c20a5c2f38d1500620b6c86f80a7203e409c1f1841f0202137426d40a1855e01c416c91a10142087496f85bf0156524c16a8d4f00320a3c53380c902860ee404f40ab85b2028410e85bd25be02ac80f8a67032e0a2477b82df1de902ae7598193032e0b7c14a8dfc81430b64005800d0086011c1478eb30506173416a8d63052a13e2037c74921bd019602b85870e8e0194010902129163f4c2a394232015019601281ef00ca1d1c3a4808f00460abc03780570b0e19fc27292910612360402b801d014101be3a4876900ae3a9410d803300de20f4968406f8ed23a9410d803300ca005c15780250aa6023c01180570cee01bc3a483090282083c17a86770cbe04dc154852d04ba038a050c447125203140bb406f8b263444079852c80cb0abc3a485530ed2001c3a3808f0046009402b858729163f4c005801901624b4448b830900ca01bc2c48ea5029a1edc09c84491b12123c9c1406fa916002c2cb81eb242101966bf8d81242100ee0c5949680470e54012402180f6003a00fc2af011e0e6a007cce10cfe019401087490e8e007c971845108ae031c06280a10076426c207809300fe003c011403b80420194670867f0e921d1c97180a100de114400f8587015602f4743803b08e23e7c19a83b10ba600bc03b8a608143098c26680a107e500ee235803b0af601dc24b86de817b031422b845104c63a1c06980bd03ca2492069c4cd036a0fca05ec3350762174c0178e89017a2d6a055c0c5018e115c228826301e603f40a98edf07e6028406981e903b602ac19a83b1005e0b9c56140ab88a202ac007839e81a706fc2b1815d11b23f7c566406fa5c603140638ce108ae111c22887470e9219fc032802104c6161c7988d71001e01bc0f8815307e602840df80232ae6231c18680d7067901be00785af122e0284011806f118e223c19e40bd89060cd42358ac308060b9a00fcce10e8e1d24032802104c64b8c0a980bd05ae031c80b801f014211c4069864b29a6100c115860f0c2606740df822d061a035e1a7865e81a71d24063801f0e8e028423884572136034cab9807f118e14dc7c7833c8143098c08c80a081a7098c12a813d0143194c186401f803e52b4a59809b05ea55c4198814c80e72bcc03940218042001c032c67d19c10086032807b004202842cc8f310a660c5c069828d0e92186a069cf3100f60ce2050c6a9014103466b88774817b4b8c2288ce0814301ec050406580f6019433a80a180421dd2032c07b0042166434240218ed21ccc9718ce105ae054c2288edf00ca1d9c3a480a10d162f845808edd00da03cc01040a1818e115c2ca901702fa02840df847102960b9441c834f0cbe0cda050c65302320b92032c15319c2165439992e3202e06d4315817d08a20b5c06380a3017a07c40f480a100c902f63158ce102fa1d9c086806502b202863a48339069500861b080210d16125c24788c317a9026e103812080e704d47e0406f9f9a546cab940658d3a1a2c05c8bdc80c723c40a64055822e0534195818504e500ee20b898e806f50a40ac402b842a15b200ac64d007500161c380bc8007000c7b38f1d000a0a5c03186b506923d7a002cf1d000a3ba400a823d047e376ca108f62802b005471080551e3a000c7b393db0fc61e4c3d180630d6a051c7af8037122a07ec01540379ebe09a41a4802b9bb600547108e09020a026c4598071287e03440b7860c800b0014001814700c5001600280cc800700140018ee9005603347b180031dd23a2c14e828f02023d7c78e86bd00c500ae00186731dd1000e74580151c423c7402a802b0206376c11e93d1006e00ac08082970bee38240818ddb004e3c7411e860f002a388402a8005125e01bc1ee842d04ce3d040ba8e5100063272015c037002a00140158109052e09a41f2402b9ebe019407e8ddb1d9a00ac78e823d006e183c00a8e2100aa001403983dd07d23f147ac40659e3a03f46ed823d00e200dc30780151c42087c7fe80050f963b0c2fb8f4100c60adc03280031ca205d40b082f90eea058c0a240038bee08f400a8e2100aa001494f82f71ed23cd411087dd0fc611943c98a9900064e5c497406585b23c746ed823d1ffa4f643f087fb064e05d4728929f05ee25aa031c005000d00de00a8e211e3a3d8c3028609047e1f9441d8063051e338474580fd0202376c7af83e107de1af472880370c59018e7458f6300c6376c78e80151c42040c07e8f5f1c120a5c18d802f057e3d64301819b1e820e1c1508f5080c73c7400a8e210c0a1f8c3d18793047e01540348e8b00c6382408482970136442434688b301a20f747ac816f039e3f8425b80d280c7005471086050fca20ec11f86090202) (q (ReplayFast.packedGroup 6 0x1a540b1413d8272115c67080a7034d04e622b81390bce04ee26380971fb904e622b844508aa15b4004841523423452071c00900de038c060413185ce103c0604121847201c208bc0090de5033e5668403019d01de004807682271b5c17340bb800602ec75940ed80121d9c2c680090ece1cb43b380ed08da0dc2076c0c10eca19c400383232472229a071c1ff074a182a060c6990012305a05fd02102024c7a05ecf191b9a0fa478b409f87da381a04ec5590372484204cc00903ee074a047c297203e3382041c009151901ee14e827480e3002405f406b852e01ac147401f852a1b6478d8297097a3f8478b801f00f600bc0388aba80f7002400f82950db23c6c14b84bd1fc23c5c63f807187da373408180ee803f0a5c213842f003e4d24050406f80122ab405c84c280d7043ca1085708077059c7fa40298012251c24a8497005100ce004856280630024396401780121dd2007c00f0012026400b8fd50c02085c1ec85870e92118c3ba827b1fa5005e00b800e804b00240fb86dc802f1d2c00480170e0a083c30083d90e921dd413d8fd308c630b41e24017801218041ec800f002e160c6db85010e921dd437e899d049d005e8d0800f0b0e18043a48463049e1c2400486e30eea0df4831400f8e920a3a006c0090402081400740098ee6003400b8008803f10c414a8f16803b0a740554017801a1dcc01d837300624a442df8017255a392c169835a802f003401891a1002e027c00f80330ee600ec1b980250202010c00e839d035e0ee2018c017013e003400f80330ee600ec1b98025020203f4100803101063f54487806b255a136c1ce89090e0d01ae3b9803b06b64d3c1ae4031802e027c3b9803b06e6003409d82f1255a0d6a00bc00d003e00cc3b9803b06e600940808031002e0a2c178860322020d6c831845b2559005e006801f04021dcc01d8373004a03f40188083002d00c629e801f001a3fbc3b9803b06e6009407e84cf083609d400e814f234200c4375803301e6040435480bd053a050a019c77300760dcc01280fd040217a47a18083252500c6267801f0ee600ec1b9802501fa003410080170e72106c06782752522351c94982290b7e299c04e92ac803f1dcc01d800d06e60094079891504be0aa415886630c1e1b3c95683c91f2e1da4353400d8ee60034019801f007600cc39c8ea7003a0a5c8899573055e00c4182403380760dcc3b4803b0066009400e82af00624404831806f21be0b6c14b814f09ba45ac8544033874600ec0358b51205a01ec13f827d006219d40be8a7500661ce498481bb080609b413b822902fe060c46494d280d70e8c1b0801d178a40f41928625039a29d202bcfd50efe341c2a540498a26145430f402384520aa2004c009002e080401d804900464c240de87391d4e418c1ad8771065a1da413f80570806020c30783c927e21a9a02bc009002e083c01d80490046138c9844049801200ec00b820f04220bdc39c82f9011e0302006c373007500268d08071292a00243a48dc2801301c4968800b00ae19dc01d8009011e0d8a004c03b002e01c4968800d001252542fe8e2d0aa6015c8d082010046023c3a4835b007606e42af856508361da4003806b003a0ecc3eb816d0a7652bc13a829d00922a742cf8687026237747b283ed1eb501c600b803b23420abc0718559035215a48c384630ee21bac00380ed003a027c204806b00e2224c07cc66f152103b68c392df007a18042ac91a10ad2118c39c8c8f051e0d4c10086fd1aea0a3c13f8079045209d47e482b101d236740d180a081c700ec39c91a100460d7c7f28f930b0a027c45b854a81bf0a5400140d9800638e41448e3a81af3bdc1448f0c81771c7403240ab800619bc03286b907ad028600180bb1c0901d616e941700e9019670382951e3500ee0558023004a01943b88017000e00ec7e88fcf2486084410780a101ae1944060d1130e9e027c9ce854a814303e401280ab002e00ec7e78065051e03cc01181a504223f443b48ffd055208a40b19113006603b410d403b8ee202ac012806500460abc050929f00760a3c07980c101b2304c08b80de81b331e415c80cd0551030601280ab0142019401d828f016e044c06081250ed2070c820885301c606c40198d6f2172175c509403b818202840928771000e02ac00b80651ffa0abc06c8211024206c409c80330aea146c88981c70e6e1cd40b190410452214c01d90b9109e229c51e413982261da407180248243044c3b4802501c602ac050811701b3011c06c41178156005c10880c10ed201947fe80230066444c60987290e6e058c427822910a2305427482348227019401181a50156028494f8ffd004a045c14190e90b8a173404e92ad0225045e0328023034a0094053811380e2406c14a8e0081b315f4a1b40c195161da40128a9d03de007454d8301138102863b48771000e02ac00b80651ffa008c15780a10182044c0908a8b043629d4107811701b2027c7be885120c22a6c54e872f0ed6481c19d8a92824300cc2ba8585022e46846e38bc51b8601c429880df207a1bac337824f0b362f92089c771000e008c01280650225045e3828308822701c480d82950d7638040808f4e81af03cc06b40c1952e1da401182af00ca0144184874b0e8a045c14781131fa6030414180b10ada165c7528d808183) (ReplayFast.packedGroup 6 0x1a0425b84490b0e120c310866b1ada35ac78b84df24220fac04e864d06a604a40038f15058a06640dc411f8be202b4151948b053e03a41c080e5048a047c78c8f150da6001c246816d02d20db40b3411f823e0f74122810f01ca02b4a4585f105460e0407480e1053605cc369824882e7522c1ee85f10cba0f642cc85910da61a040038587034e110c32581731b0e4dcc22981bb09a505ce15b86b5091a382c6c9817d0522114c0288ecf041e06b208fc5f10cba047c0898680823f0f74122810f01ca17c4070829f049616443b78f310afe11742b081730c86184430985ab023e145a125c3dd048a02f408780e5054603a414d811304930614019816f1dca3d84702802700a50916056948b0be20a8c1c0865d0daa08f63408209896e005a0bdc58702f501d671d8f0900ea3c3208dc025042609c413a8209000e046c17e833104220bfc11e84b7089e114400b87330e9d08f608d8197056e010c95680c9014a08ec001874d07e6467417483bf0cd108ee14486b91e01046e02192d102361ae40014209820239b2101c2031e3e1ae47b24025804a082425e84b9042609c47f08101018236bc74483ed1d09086e6e6821b1e35085e6e682891b91082601286d7052e000c03284bd018204cc1f684b9003e3f8470141339b9a0a546d2402582621dbc11e810f0212019c01f92e31fc249147ea91a10a6209d4198841302f2069428980250ab2469201fc10903da17ec01f86cb015a03a40d387490e9a109411d810903da02b4a45865d07b2078409980790e821ba4104821706ae508c2b6423f9e363b6c4db8dfa847b04c40338131042609c49228fe104ea082417e87ee84773f84047417985fe05e211ccdc51bba375c1e58da6846f0c441208070846b16ac161422f8da60eb2115c007045308a435d86ad1e3d08a611a8f18842708a410980fd020208ac7ea813084572454114c071042603f4115800302023384119829d045e08a400386bb046b1abc7b0422980e2084c07e822f01e608ac6708233053a000c08085dd014e01c41248ec91c223b3c24d82291d8d08be10980f300e203f41158ce10466029c14e800302023c646e68e171e3e1ab424d80071e2e08a60228228845717a41198d670711084e0388e6d045617a41098d6705d908ae7368071000608ac6d780ff1d0e1aec003822f0db63a24109823f06423992117c9150a8508b603b81bc845739b403880690492095c11e8e5f1d12399406686d90b660432114c067019105960b28170844b0fa47634221a376338210fc0ed002d086e1f68f16842b33b40a986a08427397c1258e88840f3cec79e83e71e7d044e369811284071abc3558f1a82e315340b841ff822e001c7da80c10c4626eca69938e82d305a40178a5a83f73bf477f83e907ce372478094210da633820fcc1351551053e4e4802f029d05b656c802f02d907de29a840a83df09ac07341ed8db60a8c147400980120942068c00901a1078e00481e283d7002416741e5801228e20eec0090639076e00482128027002400941cf801207e2042c00901090736004852a80b3002402c41cb801210620e3c009063d070e004940a837b002425641b980121d5a0dac009066506c600484c2835f0024237406d801201b20d4c0090d99069600481dc833300240f6415b8012056a0cbc0090829063600493e4830b00240fb418380120ce20bfc00917ad05f60048aae82ef00245ec416d801232820b4c0091661059e0048c1a82c3002464d414f8012289a0a5c0091559050e004833e825b00244ed40e780120cf206dcdcd1b760a146e4408f902209c4038406b823255ca033c67d00d615ac0338499052e12cc0a191a080cf1d94035876f0896039c096806701b61b6c0a381b9011e171420380e5001206e408681db02c1051e004814681b7002467080a5236e06e40a3406780d604b403880e719c2052c06d82a300cd036e073814b01b6053c079854280cf15642b580450656338405291b7053a06ec0d6815900ce20420a7c00901ce01ac3b2844b025a052c2ac856b008a0cac0a7807119c202942af85650ede1b6c2fa81670232451c0ac8357021a0644a058d9b059614341fe86e109c1059e36d8ce10abe15940b381bb035a0d5c0ac84c90a32043403381990c2a3dc479b416780121c449be414f801233842b4855f0aca15640b6412d801201ac2b480e719c21d942af85650ab21dbc0a7816703d205a4096816d86aa0e0a0b4c0fd053a1b3c138412d81ce053c3b7806b0eca15a40798167029615642b580450656112c2af85650db611f423f812d16ea1bf426c861d0561059e00481f70bca06e40b0c1cb26f9053e2a180e780123f548d0806b014a112c022814b0eca15ac2b485590ede053c3498161203e0a8c0dd81ad1f62078c19580e71f1e3f720b0c0091faa46843b2876f033e03f418981e2829f1b6c23f911316e9052e7fe845707b1039e0b380e6828f07dc2a1406b8cfa01aa0a0cda51b9a04f61438dc8827300248d0813b082a114a099c849202901ae25c8009028246840258201027a04e43b784b1026601ac14781f707ea0244056830f0287444c7ee414182720a5a09ec1391faa04f42248296827b04e47ea813d28460a5c2a38452827b04e433e84b0827304f47ea8603040204e40a0863702c5050609e8603040204e422b844b0db6)))) (q (q (ReplayFast.packedGroup 6 0x8c400fcdbb04be08e40798dae803b002409880f502021b441594009804e000c09980510012030400e80472a7a007c36c809f1c05011e023802700a2015c252800f2241015e0238009043e009c00180070cde002400e8047035e03bc06085230906014414b81bd030a05bc2eb8c3500ae052c81f8a21035605fc0928cef0a960a5417c82ff0436055c3254057808e009c00181af000e19bc004801d098203bc0c282970bae30d40de80c109064ebc42e880f01f6014401782b7057a3c5c1c6854118c20d9c9438186808f0074028802700061be425f80070cde16b4082811700ee03940de401d801203040288027000604cc05080bd07d20a54701400980be1dbc013829700a2007409885f7021203a402f86410432011c0878d7501ca117c05081850a72103492380570d12002202fc027003a04241478003054608aa00ec4bd000e01440138297051e000c02f806121820074101406180a2009c14b806104ce096c055406180be009c001866f0cda12f425d84b5051e120c02881331d66018403d820280c308c41ee82970bee327410e8d75186a152c375808280bf009c07784b5004e000c337805f186a12f425d848307ba01440998297051e018402b8eb300f2152c02382190bee019410186b9053a08da03cc027052e015c75980030cde19b409986eb00f20e4415a80cd048101e603c8b9e80c3000c337866d097612d425e848307ba0a5c11880610dd60bfc7598083835e01e61d391c9005a0ea40ba85d880c30a5c108823101f6000c337866d097612f425a848307ba0a3c0c9854b024a0bdc17e8017022e42940d780bb0a1e475c12f802d075220745b58795039a05bc000405f80a214c4382910c80a3009c0018133052e0a3c7ea804b2342180c118805107ba017c0ef84b5097a10041fd8065035e001c33782030d720a8c14e8dfb1c2e041413a80c3066202e40e7405f80a2009c14b8fd5051e000c08482a30452001c32081ec80a3009c14b828f00063f840338051096e001c08482a30451014601382971fc23f742c180672342003c87880ef006b078c0768184804f009c9718051006a33fc01a80c1004e017c043821b013a0fb409d403580c2009c02884bd096a1d2472792e30bfa0c2c1ee805f010e001c0958dfb1b9a385c11f8f1f009e181c03c82c11faa1a7c03882d91e2e38ec312803480f3177c118825b21f23c343ca871d0c5d0186013806100a1017e028802700c2014436a805f0976009c97180cd03b5017e028802700be018607d86dc80bf009c02886d525c631841e482ac80a3009c084810f00a2017c030807925c63f5413380e1010603b40834083a5c63f742eb91a1009634441ec8083024e04da041c52f030901e6028802725c601847ea826700be110c025810f021217f41b78d1107b218e40e0874903b20384041406180be009c05780c10a6e3ee4028810f02124b8c2fe836f1a220f6433b867d0e9246ac0308079022207d40f88767046a045c28886e90c4e1514378815f0cd21d6438a4111a5c617f41ec86771a220dbc084810f0a6e19f403080790e923ee409e826703ca04d485286271f5206140d281110ec504f633e8d0525c501867dc86390c1e1844309816b046a078c0d2876280bf014401392e30bfa0f6402f8061015e19640b180c10c6a1a02057c0af075d04ee09e8da480c3009c1d7805f00c20304057c0bd02820fa404ece03050e3bf2030c05100c21b4ca17406180c2017c028908f021e009c1d7810925c617f41b78d1107b2099c97486810cb649843a6856d03b21d2404180470a8a292c61a867b000e1224568408387e20872030c0e10211017e013810925c60f6402591a11fc249142f5827880a3042401392e30bfa0dbc68883d90262012c8d080511fc249140f08531202a017c0b187ef036604fc05781ea80a31d1c08781090262009c971813903b2019c8d0804b1faa0f64028806104b61d241f84051810e0ebc00381170d7a188c6fd8dcd136e3b6a013c65d004e01440418131021217ec14d80ad01c21a04a4581a7013a023404781972341027609d8546811b0f64229808f009606b2041c051004e0f64041809d089a112425a800f018202342fe8747023e059c0b984df0c9a04a400b41739b1a36141f68cf682cf17f432e82832422002c0cb821c823f33d46c183ed1b1502360288083013a009c2a38389284610fc224844d0e8e484426f83551df2023c038809908520a7413b84e3031e023204ec0510106009c32e8681274e17ec3a687470a8e508c9c79211002e001c047811708520a743118ce3272a0302041c5ad096e16949d381fe80a3009c36b81310212019c14d803e804f1b4c0138dcd0be219743408051096e04246eb800705461ad46ee40518cba009c67a8cf70be21a042c38dcd1b4a0a446dd87472422005c32e85f107b204d41c0820b0792027408440278be219741ec802701820274084829b015a0a8ca45829f01c20e0411783b3023e4c248d58017021e0f642cc81f5000e045c0b3818b05923abc0d480511e1a0adc041416781ce01c415a8240823f08bc0338d2a813b17c436a84b50d01009e2f8865d07b20f7408f8109020a1b543408587096e003c3a3809d02ce190c307861519fa16549088b6b1a1e364c6ad802700a605bc0c241678cba1b542f8823c813b197436a87470be2) (q (ReplayFast.packedGroup 6 0x17f41f9856b076e02942b483f71d8603cc109818502de0cac020847d005a095408c8824805b030401980bd1bae3d547b08ee5005a014a020c1970bfa080430780410232064412a94ae803b000400480152526065c2fe80430402004c3a68213003a36bc7428d3707e615ac05283b708a204c47438ec307d2030431c8537071643ac023401d8e9a034c051810d08a23bcc0648747177e05c200ac009002a04c40808edd00120054098810101ea023c14e82b2802b004c00087490e8e00243a68213000e0074102822f08a2013c00a86c91ada362435a8d94809f35ac6c389330d6a364a00ac447018e197481082050be2005480b835502ba04a40c084e2803b00042f880130012054c676802107e6423c2b4858f0042007c00980071dbe00740609261004706d40d8848902c200bc569401f804604c400f859100260004004874d009e172c4dd860f0c2a031c0628447004208cc81081a700e20144079829f2166138c48b40518c661522027c0230002004c3a681310be2007c2c8800700120b44a698535094e45548988fb5081a1d1c3a483f301e60f547bc909300d6026c027802107664082027c00900d60004725908f045e06fc06d8edf0682013c78f8e1703fa3bc2027c2b70d6a02143348059025e394a011c01f0b22004c0038001001203d40808451097626ec060874d022e534c311807704363d5c9c882b70b521d1c05f8f7302b5007e2c880130002002410080430bfa007c22884bb13761a0406480c10e9a058c360811f1ef1007e00480010bd238bc2fe9293008608042c8801302623b0c1fb801f137618e43a680c50ece1d1c3a4804f020e42cc0798633295e0fcc02a811d061206fc326834f0045013e27d8131001200042f4801f1c5e004c4dd8f31000e18e406080bd056e19a42fe85910b560fcc3a4806b0e25007e09880130002007c29a94d2803f002409883f71d8638bc00085fd2526010c100859100261d342d780f303ea07c400f80c50c660fcc023c06b00831d2404083090592367a00fc74d0bfa010c2c8868101921d1c36080971ef1007605e80db1dbe00741f482851d8d004e0008113018212f406e92e919e204c2002c55b032e10da000c005000e000c01381490452183c00080c1000a004c7e280bc8027000c0a482290d760f241944001800a009c0018ffd0012084c118801f018e001c11481490c1e18fc0c680130082161c0b1804722aa0cac0f2875f00020a2435d83291dfe351c37f850e80030f7478c8d6b1b9a0ff40008f170f1a20542b94047800a00240018007004e084c0a48013022e011c0f2806d0866013c01782b7139e272c2478f18809f07740964047803e00140048003000e009c109814900263ff40f982290c1e18fc020823107ba216c3b380f31f2e06042e682eb0cc64c649c9929f1f86085c0d080d705b2000402787910ff60c9c01782b700e901060b191208027007c009909b02de000c01380050012084c0038149031a18fc114860f018a3ff485d8047012e3b0c3e58051008201ac17b896b033e005c2d38fae80a3198c8db81f90301011e7fe8ce105d6072414e850f030204a4757826c802705bc0048003004e0014109801f000e052431f82290c1e03140638ffd008e0a8c33182a1236e42ec0868181026a0b3400981ad0f96060c94540478012338494f8ec30081007e0138009000a007a020c003042e03640ba80d6803f084c00f8003000e06bc0a481e5004a10cc0da402580063c641948289255a3bfa00fc0031ffa164429a80070cde08a40a487670b02183c31f8117187a44c48aa8163037a053c0a28f7320b21bac3348c5902950016013800500ce04c4004821325d2007a002c0270012001401286db0c82084a012c009004a3384002829d0466010497480708083029c1114025800a009c0048043008249147ea91a10a62190445180250db6144c2d1876f0a62228c289930f23da03240c280a5054a079a020c13125d22452013c027097212f4002c009000a01147f08220804f009c001800704060024080811b053a067a013c009132201040808003000e19bc02380271c960324028814d00c650c406840278012264402084b5096e009c10f814680a3053c06480a719c23b0c36240478012010c2a140418012040407a80031ffa011c25a85391de6392c00381170cde01dc0de816500820712023c00900060304023811b00a2112c003821b04060a7411d4051808e03040018009000e01449568fe10476086a023c0091322084c01385e71a2a338400380a7008e031c2278441034e15b43609121203e3f241aa84e280a33384001800904060a7408d4047820203d4001866f0d82045c80f931f0459009e00280070012007c0808e6d00061abc0048005003e04041e48e8c803f00140608003017a007c1558dd6803f000c06080bd0526007c1128328803f000c002801f079208a200fc005000d007677e83e91dfd00163b786a90182002410982310006001425c8131017a1b3c1498117003e000c14980c1046200741f4802d1ec20ca4761825f1e7a3b9402e832300a5007606082311eaa3d6c763864f04be3b8c1b4848b0061001635480c10012084c1188003003a1b6436780bd05260a240fd8027008e3d547ad8ec70c9e3b0c12f8f3b1dc600143e78f4d053e3872023c00907d24ab419440278526) (ReplayFast.packedGroup 6 0x1433c867f0bf600b4207931d1bc203ec90280988023002497180030016508c2a38747242209f49c783d9000a03dc045807f012a06b42b680110026001a008c67d09521982007d2e301320dec0084009801617f4004805d0001002600280250182002400587490bfa003c72780010336006408b871d040d006e3b7804280330304005878100ce010a007c00b0e8e0f64002800300321dbc0074019809e002600587490e8e03040028003010e00642c881f50b5a1dbc0038117274e006c00484430272012c1e091a11faa3f74058921106aa00e480e82fd019d002600580870ede4e9c00285ad0e921d1c2fe83d9000626cc1bf8fd3000203dc716941f0336100c1188ea7054200247b2401b8536124200cc00b010e1d1c1ec80050006003e000865d0bfa38b401e805f11a6065c0c280ed020e003c1838282801f06dc2fe865d274e02cc365802a8017003414b800b0c02003c00c801b097a07b42758109012a086200dc00d0032014c00780070046004e0098070803300340198296801f003414b800f000a03047f08055003600cc029400b801e003414782971ffa0014001874f0e66069c00580ad0042015400c80c10036014c2fb942102c6086408486370039006e1f380268033003414780030e9e069c00587350e6e3e4c14b8ffd003600643488023812a000200dc5f70316086200cc005001a0a3c8c380030e9e1cdc3998735034e002c00c80231ffa0a5c007802100a63ccc1e98163042201c400d876f03ae045a00dcf330a26006c012c1030001006e14780ad0032002c7fe80a10212006c0498007030a1b6c150843880473ff428185350a72061400b8439097a090c2f640218e6a1cdc0018603248a0f0c8d08fd502c605e40c58095192d003e006828f052e0014001800f0e9e3e4c2b38733094a12c41278c2d020e12dc7ee90d10309003e14782971ffa008433380232a7a1be40074023800a10f4017806723423f5400786ff06f202542d5818b2029008614b800308c630b4017400d80620016002800d033d006e0148b89004500360028059001a4ab42a1400d80020014006803500b2031c0628ffd01fe50842408403012a09740cf84cd006a120410881971ffa000c0d3817b2226014437f929f005e157426d8ea709da048c1508048801b01640638005018a006c006817a80370164002800319c20b848d0874f004a0e72006d2df0a85001602c8003001a000400d80c50cfa0084a4581a7000a00dc02084cd037634e480b4041818a0034201847102b201fc02d81430c96010201bc00300b20034000801b004203140d380052916111c33e80370072100c238807f00b6192c07380408073065c26681bb01aa3a9a002c0c52916111c01c80ff0bd24a4c002807d08063a9c0d684cd01a9008600d867d00b219fc0628001007203fc0068003004217a49498005008e100c266874908ee0fca00dc059000200e406491bb003617f42f480952842011c9de9293032e017c05280a91de6392c078800d00061d1c3a48f7903d61424ab98171077e336408b401b80060852006c00d0035016602c80ee80bb0254a0f405983a6017469b80590db9017e048941e80bb065c716800080b301640e980030e72000413e85fd07b200f4a0f8e2d266e100c0d682c71d4e246408584df274e1e246f040598006007a02bc117002e33f414b80c129a6188c9c7402d81d212ac016405185f24b7a027c0c10087010c003402f9fba1c148d0402d8ba226ec97683d10006101423d9237211e1a942b385fb0bf207dc0e540038e9a16142c3802f248a000c0278051005a030402983e700ab380c06f8f1680a73c6c06f8e06805b161c001802f0e9a013c00085550b02014407780f7051e120c2ac8095012600b40c291f903ce008c2f6800680a31d342c3802f00024ab407e819e809f00bc019d421000100be3a6802f052e00c607e8000805f1d342a14029818200a424981b08007000c3a6802f0002040c05b80ee805f1d3400180b70141009607f80008007161c012874d0b0e16142c0802f052e49147018031000e000c0d7866f00de06f40a58c35035633ba018c581022e16143a680a1097a00bc2c380e302b6014403b402f805e161c012c74d004a378c000402583aa0092017c0530eca16042b78585005e014c08b803300621674428906100a237a408b8077005e16142c384bd095e030402a8057009e2b848e092691549015e0178acf238249a4551404fa4aa0b8c09286eb009d015637881bd10fa296a018c5810061014e003802f00a2161c3a680f91bd501463a680278142040c013404f8b0a161c3a68297248a152a023c2650bd1011613b807102a2096412682471b7901061378120806b0a5c02080350bb9010e3118116808301a4000403581fa150a019c5250a3e2b6a016c5130a063f54113401f8e8e484200ec5ad002d00562e48017294601ca009c625022d002631184c51c0e2d9447e8ee6800300240008013008a115c10685fb078e006c06491bb014a02a400e80150a160f4c0b187b6803b26ec0b181ea802b00240008013041a0f1c29888a30425004e00080090026001c00f874d002a080402192930bfa065c00e81010262013c1fb83f30ad602941db802d03d2034c0ce900f006900b60008013000e002400e810102620054100804f2526065c021801f0e9a))) (q (ReplayFast.packedGroup 4 0x183c158835309be04240c481c703de03aa000c00501ee0002007c00b001217c432e8681000e00341ec800528423f543228613001e0a7c00a82350c95003e08a8108800f0024019800b001217c400692e30cba1a0400194230a8e001c1ec80050e8e1d24908800f002209b4188801326e6042406582a301ca0a7c07480e10702005c0fa85ab0032062c1da83b31d5e0d7a00cc1170c420304a578529091a05540b4816d0e1e1c944428fcb287a07441b681ab02f9004e00384b7096a015a008c00b001a4b8ca1180030a8e1d1c90880090be21974340829b053a04241c08208801f02d42a383d9020602541358403012202249b980c10686003c0ae848d0c361a2c0bb4009800a00c400280250016002497194230006151c009874724220044060938f26e60f9c00d801902120a6c07480e1011a00fc0d1401b9c063b1c1488f168033002400580130e923e0c9c7801901d61c7408b401980164b8ca1180030a8e1d1c9088005032a003c04480e680270044060800900364e3a008c01d09760024008854700164b8ca1180030e8e484400e84b504fa12ac3308045011e15b40dd865d003217ec6f0800500264e540f4853900760bec0e1804c803b004400492e302120a6c0474019896a12f434040138022002497180030016508c2a387472422) (q (ReplayFast.packedGroup 1 0x2c369800d0012000401992e2800300340058003001e151ca11801f0002002c006800f2846151c00485f10cba1a0400380050e72191430986110c2a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36052 : (runProg 6 (evenMask 217) (s36052,get4 s36052 0) p36052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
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
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h78 h87 h88 h91 h94 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1875,Z5649,Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z175,Z3847,Z175,Z175⟩,⟨(R u87 Z1084 87),(R Z5121 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R Z2783 u86 86),(R Z7358 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4267 u27 27) u91 91),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1349,Z5237,Z1349,Z1349⟩,⟨(R u107 Z2229 107),Z6034,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2989 126),(R (R Z7600 u30 30) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4558,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),Z5373,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6572 u30 30) u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z5008,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),(R (R Z5668 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R (R Z7141 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),(R Z5139 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2076,Z5773,Z2076,Z2076⟩,⟨Z2830,Z7401,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4424 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1431,(R (R Z5257 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6176,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3074 u64 64),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z614,Z4624,Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5393,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6694,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z5033 u124 124),Z997,Z997⟩,⟨Z1973,(R (R Z5688 u27 27) u91 91),Z1973,Z1973⟩,⟨Z2673,(R (R Z7239 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u22 Z267 22),Z4118,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1275 u27 27),(R Z5160 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2096,Z5802,Z2096,Z2096⟩,⟨(R Z2862 u64 64),Z7449,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z495,(R (R Z4476 u27 27) u91 91),Z495,Z495⟩,⟨Z1466,(R Z5282 u124 124),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z6286 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R (R Z7737 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z676,(R (R (R Z4909 u27 27) u78 78) u91 91),Z676,Z676⟩,⟨Z1779,(R (R Z5593 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,(R Z5069 u78 78),Z1024,Z1024⟩,⟨Z1993,Z5710,Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R Z7302 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4176 u78 78),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1315,(R Z5182 u78 78),Z1315,Z1315⟩,⟨Z2203,(R Z5854 u124 124),Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z7527,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4496 u27 27) u91 91),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R Z1516 u94 94),(R (R Z5352 u27 27) u91 91),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3246 128),(R (R Z7784 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z773,Z4930,Z773,Z773⟩,⟨Z1841,(R Z5614 u124 124),Z1841,Z1841⟩,⟨(R u49 Z2525 49),(R Z6917 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R (R Z4994 u27 27) u91 91),Z883,Z883⟩,⟨Z1880,(R (R Z5655 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3860,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u22 Z1099 22),(R Z5126 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2052,(R Z5758 u124 124),Z2052,Z2052⟩,⟨Z2801,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4280,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1356 u94 94),Z5243,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2234 107),(R Z6054 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2996 u124 124),(R (R (R Z7634 u30 30) u88 88) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z596,Z4572,Z596,Z596⟩,⟨(R (R Z1647 u30 30) u64 64),Z5377,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6580 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z969 87),Z5014,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1950,(R (R Z5674 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2648,(R Z7183 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5144 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2081,Z5779,Z2081,Z2081⟩,⟨Z2840,(R (R Z7414 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z466,Z4440,Z466,Z466⟩,⟨(R Z1435 u27 27),(R Z5265 u124 124),(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u43 Z2250 43),Z6218,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3105,(R Z7669 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4675,Z618,Z618⟩,⟨Z1754,Z5399,Z1754,Z1754⟩,⟨(R u128 Z2478 128),(R Z6764 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,Z5042,Z1001,Z1001⟩,⟨Z1981,(R (R Z5693 u27 27) u91 91),Z1981,Z1981⟩,⟨(R Z2678 u124 124),Z7251,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4140 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1287,(R Z5165 u78 78),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5808 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R (R Z7455 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z505,(R (R Z4480 u27 27) u91 91),Z505,Z505⟩,⟨(R Z1489 u30 30),Z5303,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),Z6312,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7755,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4913 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,Z5598,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1031,(R Z5079 u78 78),Z1031,Z1031⟩,⟨Z2006,(R Z5714 u124 124),Z2006,Z2006⟩,⟨Z2731,(R (R Z7320 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4202,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1322,(R (R Z5187 u78 78) u124 124),Z1322,Z1322⟩,⟨(R u43 Z2212 43),(R Z5867 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R Z7535 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4500 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R (R Z5356 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u126 Z3294 126) 128),(R (R Z7792 u30 30) u94 94),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨(R u72 Z808 72),Z4939,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6926 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R Z4998 u27 27) u91 91),Z924,Z924⟩,⟨Z1887,(R (R Z5659 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2603 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3864,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u22 Z1107 22),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2060,Z5763,Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R Z7377 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u1 Z408 1),Z4290,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5248 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R (R Z6068 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3016 43),(R Z7647 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z604,Z4592,Z604,Z604⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5382,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6588 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5018 u124 124),Z989,Z989⟩,⟨Z1962,(R (R Z5679 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2653,(R (R Z7193 u30 30) u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z237 65),Z4079,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5151 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2086,Z5785,Z2086,Z2086⟩,⟨Z2846,(R Z7430 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z475,Z4456,Z475,Z475⟩,⟨Z1453,Z5270,Z1453,Z1453⟩,⟨(R u107 Z2270 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3124 45),Z7691,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u45 Z628 45),Z4696,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1769,(R Z5412 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2490 49),(R Z6774 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,(R Z5051 u124 124),Z1005,Z1005⟩,⟨Z1985,(R (R Z5698 u27 27) u91 91),Z1985,Z1985⟩,⟨(R u49 Z2692 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4152 u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1302 u91 91),(R Z5172 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2175,Z5819,Z2175,Z2175⟩,⟨(R u128 Z2874 128),(R (R Z7459 u30 30) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4488 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1505,(R (R Z5340 u27 27) u91 91),Z1505,Z1505⟩,⟨(R u109 Z2313 109),Z6328,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z7772 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),(R Z4917 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),Z5604,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R Z6839 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3823,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1038 u88 88),(R (R Z5085 u78 78) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2018,Z5725,Z2018,Z2018⟩,⟨(R Z2755 u62 62),(R (R Z7337 u16 16) u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4220,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1335,Z5199,Z1335,Z1335⟩,⟨(R u43 Z2221 43),(R Z5984 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2960,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z567,(R (R (R Z4504 u27 27) u91 91) u124 124),Z567,Z567⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R (R Z5360 u27 27) u91 91) u124 124),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2330 45),(R Z6476 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7818,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4948,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1858,Z5628,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u86 86),Z5003,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u45 Z1892 45),(R (R Z5664 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2614 113),(R Z7113 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R u87 Z1185 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2071 u8 8),Z5768,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R u87 Z2823 87),(R Z7389 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4304 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5252 u27 27) u91 91),Z1427,Z1427⟩,⟨Z2242,(R Z6124 u88 88),Z2242,Z2242⟩,⟨Z3054,(R (R (R Z7654 u30 30) u88 88) u94 94),Z3054,Z3054⟩⟩,⟨⟨Z610,Z4608,Z610,Z610⟩,⟨(R (R Z1672 u88 88) u94 94),Z5386,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨Z2435,(R (R Z6596 u30 30) u94 94),Z2435,Z2435⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5023,Z993,Z993⟩,⟨Z1967,(R (R Z5683 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2664,(R (R Z7218 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u22 Z255 22),Z4104,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1219,(R Z5156 u78 78),Z1219,Z1219⟩,⟨(R u72 Z2091 72),Z5792,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2853,Z7442,Z2853,Z2853⟩⟩,⟨⟨Z480,(R (R Z4470 u27 27) u91 91),Z480,Z480⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5274 u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2277 107),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7733 u30 30) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4718,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1774,(R (R Z5589 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6783,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R Z5065 u78 78),Z1009,Z1009⟩,⟨Z1989,(R (R Z5704 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R Z7294 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4168 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1307,(R Z5177 u78 78),Z1307,Z1307⟩,⟨Z2195,Z5839,Z2195,Z2195⟩,⟨(R u128 Z2883 128),(R Z7502 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4492 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,Z5347,Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z6364,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R (R Z7778 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z752,(R (R Z4925 u27 27) u91 91),Z752,Z752⟩,⟨(R u107 Z1830 107),Z5610,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3829,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1042,(R Z5117 u78 78),Z1042,Z1042⟩,⟨Z2043,(R Z5744 u124 124),Z2043,Z2043⟩,⟨(R u126 Z2771 126),(R (R Z7341 u16 16) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4241 u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1342,(R Z5205 u124 124),Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z6004,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2971 u62 62),Z7593,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4512 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1608,Z5365,Z1608,Z1608⟩,⟨(R u45 Z2336 45),(R (R Z6536 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4982,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,Z5642,Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R Z6972 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4991 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1876,(R Z5651 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨(R Z1093 u86 86),(R Z5122 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2049,Z5755,Z2049,Z2049⟩,⟨Z2787,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4268 u27 27) u91 91),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1353,Z5238,Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R Z6040 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2990 126),(R (R Z7601 u30 30) u94 94),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z592,Z4562,Z592,Z592⟩,⟨(R Z1621 u91 91),Z5374,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2360 109),(R (R Z6574 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z5011,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1931 109),(R (R (R Z5669 u27 27) u91 91) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,(R (R Z7143 u30 30) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R Z5140 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,Z5774,Z2078,Z2078⟩,⟨(R u87 Z2831 87),(R (R Z7402 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨Z1432,Z5259,Z1432,Z1432⟩,⟨(R u43 Z2247 43),(R Z6186 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),(R Z7662 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,Z4636,Z615,Z615⟩,⟨Z1731,Z5396,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z6696,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,Z5035,Z998,Z998⟩,⟨Z1975,(R (R Z5689 u27 27) u91 91),Z1975,Z1975⟩,⟨(R Z2675 u124 124),Z7242,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4119,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1276 u27 27),(R Z5161 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),Z7451,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4477 u27 27) u91 91),Z499,Z499⟩,⟨Z1484,Z5284,Z1484,Z1484⟩,⟨(R u45 Z2306 45),Z6296,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3151 109),(R (R Z7739 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4910 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R (R Z5594 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z6796,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5075 u78 78),Z1025,Z1025⟩,⟨Z1994,Z5711,Z1994,Z1994⟩,⟨(R u113 Z2720 113),(R Z7305 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4178 u78 78) u124 124),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1316,(R Z5183 u78 78),Z1316,Z1316⟩,⟨Z2204,Z5859,Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4497 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1517 u94 94),(R (R Z5353 u27 27) u91 91),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7787 u30 30) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z774,Z4933,Z774,Z774⟩,⟨Z1844,Z5616,Z1844,Z1844⟩,⟨(R u49 Z2526 49),(R Z6919 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z894 22),(R (R Z4995 u27 27) u91 91),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1884,(R (R Z5656 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u49 Z2586 49),(R (R Z7006 u30 30) u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3861,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u22 Z1101 22),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2054,Z5760,Z2054,Z2054⟩,⟨Z2804,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4284,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1357,(R Z5244 u124 124),Z1357,Z1357⟩,⟨(R u107 Z2235 107),(R Z6056 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,(R Z7638 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4574,Z599,Z599⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5378,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6582 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5015,Z972,Z972⟩,⟨Z1955,(R (R Z5675 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2650,(R Z7184 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4074 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5147 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u72 Z2082 72),(R Z5780 u124 124),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2841,(R Z7424 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z470,Z4449,Z470,Z470⟩,⟨(R Z1437 u27 27),Z5267,(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u43 Z2251 43),(R Z6236 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),(R Z7673 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4676,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,Z5407,Z1755,Z1755⟩,⟨(R u128 Z2480 128),(R (R Z6767 u16 16) u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z5043,Z1002,Z1002⟩,⟨Z1982,(R (R Z5694 u27 27) u91 91),Z1982,Z1982⟩,⟨(R Z2679 u124 124),Z7255,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z300,(R (R (R Z4142 u27 27) u78 78) u91 91),Z300,Z300⟩,⟨Z1290,(R Z5167 u78 78),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5810,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2868 128),(R (R Z7456 u30 30) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4481 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5304 u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7759,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4914 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),Z5599,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R Z6819 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩⟩,⟨⟨⟨Z150,Z3800,Z150,Z150⟩,⟨Z1035,(R Z5081 u78 78),Z1035,Z1035⟩,⟨Z2008,Z5717,Z2008,Z2008⟩,⟨Z2734,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4206 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1323,(R (R Z5191 u78 78) u124 124),Z1323,Z1323⟩,⟨(R u43 Z2213 43),(R Z5968 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4501 u27 27) u91 91) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,(R (R Z5357 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3298 128),Z7808,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z809,(R (R Z4940 u27 27) u91 91),Z809,Z809⟩,⟨Z1852,Z5621,Z1852,Z1852⟩,⟨(R u49 Z2530 49),(R Z6928 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R (R Z4999 u27 27) u91 91) u124 124),Z929,Z929⟩,⟨Z1888,(R (R (R Z5660 u27 27) u91 91) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2604 113),Z7078,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3866,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u22 Z1108 22),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2061,Z5764,Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R Z7379 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R (R Z5249 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u107 Z2239 107),Z6094,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R Z7648 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z605,Z4596,Z605,Z605⟩,⟨(R u128 Z1658 128),Z5383,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6590 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z5020,Z990,Z990⟩,⟨Z1964,(R (R Z5680 u27 27) u91 91),Z1964,Z1964⟩,⟨Z2654,Z7196,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1212 22),(R Z5152 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2087,(R Z5787 u124 124),Z2087,Z2087⟩,⟨Z2847,Z7434,Z2847,Z2847⟩⟩,⟨⟨Z476,(R Z4460 u124 124),Z476,Z476⟩,⟨Z1456,Z5271,Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R Z6249 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7695,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4700 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R u49 Z2491 49),(R Z6775 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,Z5053,Z1006,Z1006⟩,⟨Z1986,(R (R (R Z5699 u27 27) u91 91) u124 124),Z1986,Z1986⟩,⟨(R u49 Z2694 49),(R (R Z7262 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4156 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1304 u91 91),(R Z5173 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2176,Z5828,Z2176,Z2176⟩,⟨(R u128 Z2877 128),Z7470,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4489 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1506,Z5342,Z1506,Z1506⟩,⟨(R u109 Z2314 109),Z6332,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R (R Z7773 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4918 u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5605 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3825,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1039,(R Z5087 u78 78),Z1039,Z1039⟩,⟨Z2020,Z5727,Z2020,Z2020⟩,⟨(R u126 Z2762 126),(R (R Z7338 u16 16) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u72 Z381 72),Z4226,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1336,Z5202,Z1336,Z1336⟩,⟨(R u43 Z2222 43),Z5992,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2961,(R Z7573 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z573,(R (R Z4509 u27 27) u91 91),Z573,Z573⟩,⟨(R u87 Z1600 87),(R (R Z5362 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),(R Z6486 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7834,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4949 u124 124),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1859,(R Z5629 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6947 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,Z5004,Z933,Z933⟩,⟨Z1913,(R (R Z5665 u27 27) u91 91),Z1913,Z1913⟩,⟨(R u113 Z2616 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1186 87),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2072 u8 8),Z5769,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2827,(R Z7392 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4421 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R (R Z5253 u27 27) u91 91),Z1428,Z1428⟩,⟨(R u43 Z2243 43),(R (R Z6134 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3056,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3056,Z3056⟩⟩,⟨⟨Z611,(R Z4612 u124 124),Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5389,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),Z6614,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,Z5024,Z994,Z994⟩,⟨Z1969,(R (R (R Z5684 u27 27) u91 91) u124 124),Z1969,Z1969⟩,⟨Z2666,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z256,Z4108,Z256,Z256⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5157 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u72 Z2093 72),Z5796,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2856,(R (R Z7444 u30 30) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z483,(R (R Z4471 u27 27) u91 91),Z483,Z483⟩,⟨(R (R Z1463 u91 91) u124 124),Z5277,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2294 u124 124),(R Z6264 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3143 109),(R (R Z7734 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4720,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,(R (R Z5590 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,(R Z5066 u78 78),Z1017,Z1017⟩,⟨Z1990,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R Z4170 u78 78),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1309,(R Z5178 u78 78),Z1309,Z1309⟩,⟨Z2197,Z5843,Z2197,Z2197⟩,⟨(R Z2889 u88 88),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4493 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1513 u94 94),Z5348,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z6366 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3238 128),(R (R Z7779 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z753,Z4927,Z753,Z753⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨Z2522,(R (R Z6852 u30 30) u94 94),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3830,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1068 u23 23),(R Z5118 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2044,Z5746,Z2044,Z2044⟩,⟨Z2772,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z388 72),(R Z4243 u124 124),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1343,Z5207,Z1343,Z1343⟩,⟨(R u107 Z2226 107),Z6012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2972 u62 62),(R (R Z7597 u30 30) u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4518,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1612 87),Z5368,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2338 45),Z6552,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4983,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,(R Z5644 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1877,(R (R Z5653 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2575,(R (R Z7003 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z177,Z3858,Z177,Z177⟩,⟨(R u22 Z1096 22),(R Z5123 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2050,Z5756,Z2050,Z2050⟩,⟨Z2789,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4270,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1354 u94 94),Z5239,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2991 126),(R (R Z7602 u30 30) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨Z1625,Z5375,Z1625,Z1625⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6576 u30 30) u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨(R Z960 u27 27),Z5012,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,(R (R Z5671 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2646,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1192 87),(R Z5142 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u72 Z2079 72),Z5775,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u87 Z2833 87),Z7406,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨Z1433,Z5260,Z1433,Z1433⟩,⟨(R u43 Z2248 43),(R (R Z6198 u30 30) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),(R Z7663 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z616,Z4656,Z616,Z616⟩,⟨Z1742,Z5397,Z1742,Z1742⟩,⟨(R u128 Z2475 128),(R (R Z6722 u30 30) u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5039 u124 124),Z999,Z999⟩,⟨Z1976,(R (R (R Z5690 u27 27) u91 91) u124 124),Z1976,Z1976⟩,⟨(R Z2676 u124 124),Z7246,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4120,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1278 u27 27),(R (R Z5162 u78 78) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5806,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z7453 u30 30) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4478 u27 27) u91 91),Z500,Z500⟩,⟨(R Z1487 u30 30),(R Z5289 u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2307 45),Z6300,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7748,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4911 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R Z5595 u27 27) u91 91) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1029,Z1029⟩,⟨Z1995,Z5712,Z1995,Z1995⟩,⟨(R u113 Z2725 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z4180 u78 78) u124 124),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1317,(R (R Z5184 u78 78) u124 124),Z1317,Z1317⟩,⟨Z2205,(R Z5863 u124 124),Z2205,Z2205⟩,⟨(R u113 Z2934 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4498 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,(R (R Z5354 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R Z6454 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R (R Z7788 u30 30) u94 94),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z775,(R Z4934 u124 124),Z775,Z775⟩,⟨Z1847,Z5617,Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z4996 u27 27) u91 91),Z907,Z907⟩,⟨Z1885,(R (R Z5657 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z181,Z3862,Z181,Z181⟩,⟨(R u22 Z1102 22),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2055,Z5761,Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4286,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1358 u94 94),Z5246,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2236 107),Z6062,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5379 u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6584 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z981 87),Z5016,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1956,(R (R Z5676 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2651,Z7191,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4076 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5149 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u72 Z2084 72),Z5782,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2843,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z471,Z4451,Z471,Z471⟩,⟨Z1450,Z5268,Z1450,Z1450⟩,⟨(R u43 Z2252 43),(R Z6240 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3119 45),(R Z7683 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4680,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1756,(R Z5409 u124 124),Z1756,Z1756⟩,⟨(R u128 Z2481 128),(R Z6769 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z1003,(R Z5044 u124 124),Z1003,Z1003⟩,⟨Z1983,(R (R (R Z5695 u27 27) u91 91) u124 124),Z1983,Z1983⟩,⟨(R Z2680 u124 124),(R (R Z7259 u30 30) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z315,(R (R (R Z4144 u27 27) u78 78) u91 91),Z315,Z315⟩,⟨Z1299,(R Z5168 u78 78),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5813,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R (R Z7457 u30 30) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4483 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1503,Z5306,Z1503,Z1503⟩,⟨(R u45 Z2311 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R Z7769 u30 30) u94 94),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4915 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5600,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,⟨(R Z1036 u88 88),(R Z5083 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2012,Z5718,Z2012,Z2012⟩,⟨(R u22 Z2747 22),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4208 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1327,(R (R Z5196 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u43 Z2214 43),Z5972,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,Z7557,Z2949,Z2949⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4502 u27 27) u91 91) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1582,(R (R Z5358 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3299 128),Z7809,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z810,Z4943,Z810,Z810⟩,⟨Z1853,(R Z5622 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6934 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z930 u86 86),(R (R Z5001 u27 27) u91 91),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1889,(R (R Z5662 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2605 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3868,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u22 Z1111 22),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2063,(R Z5765 u124 124),Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R Z7383 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z429,Z4296,Z429,Z429⟩,⟨Z1425,(R (R Z5250 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u107 Z2240 107),(R Z6108 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z608,Z4600,Z608,Z608⟩,⟨(R u128 Z1661 128),Z5384,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6592 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,Z5021,Z991,Z991⟩,⟨Z1965,(R (R Z5681 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2660,Z7198,Z2660,Z2660⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨(R u22 Z1214 22),(R Z5153 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u72 Z2088 72),Z5789,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2850,(R (R Z7435 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z477,Z4468,Z477,Z477⟩,⟨(R Z1460 u91 91),Z5272,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u107 Z2273 107),(R Z6256 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7701 u30 30) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,(R (R Z5587 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1007,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1007,Z1007⟩,⟨Z1987,(R (R Z5701 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u49 Z2700 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4162 u78 78),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1305,(R Z5174 u78 78),Z1305,Z1305⟩,⟨Z2177,(R Z5829 u124 124),Z2177,Z2177⟩,⟨Z2878,Z7475,Z2878,Z2878⟩⟩,⟨⟨Z512,(R (R Z4490 u27 27) u91 91),Z512,Z512⟩,⟨Z1507,Z5343,Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z6344,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7776 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4920 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),Z5608,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3493⟩⟩,⟨⟨⟨Z165,Z3826,Z165,Z165⟩,⟨(R Z1040 u88 88),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,Z5733,Z2021,Z2021⟩,⟨Z2763,(R (R Z7339 u16 16) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z383 72),Z4232,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1337,Z5203,Z1337,Z1337⟩,⟨(R u43 Z2223 43),(R (R Z5994 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2962,(R (R Z7579 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z579,(R (R Z4510 u27 27) u91 91),Z579,Z579⟩,⟨Z1601,Z5363,Z1601,Z1601⟩,⟨(R u45 Z2333 45),(R (R Z6498 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u72 Z821 72),(R (R Z4979 u27 27) u91 91),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1861,Z5633,Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6954,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u86 86),Z5005,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1918 109),(R (R Z5666 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1187 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2073 u8 8),Z5770,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R u87 Z2828 87),(R Z7393 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4422 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1429,(R (R Z5254 u27 27) u91 91),Z1429,Z1429⟩,⟨(R u43 Z2244 43),(R (R Z6136 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z612,Z4618,Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5390,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6648,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,(R Z5026 u124 124),Z995,Z995⟩,⟨Z1970,(R (R Z5686 u27 27) u91 91),Z1970,Z1970⟩,⟨Z2667,(R Z7234 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u22 Z257 22),(R Z4112 u124 124),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨(R u72 Z2094 72),Z5797,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2859,Z7447,Z2859,Z2859⟩⟩,⟨⟨Z488,(R (R Z4472 u27 27) u91 91),Z488,Z488⟩,⟨(R (R Z1464 u91 91) u124 124),Z5278,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6266 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R (R Z7735 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4905 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1777,(R (R Z5591 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R Z5067 u78 78),Z1018,Z1018⟩,⟨Z1991,Z5708,Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R Z7297 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4172 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1310,(R Z5179 u78 78),Z1310,Z1310⟩,⟨Z2201,Z5846,Z2201,Z2201⟩,⟨(R u49 Z2898 49),(R Z7507 u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4494 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1514 u94 94),(R Z5349 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3239 128),(R (R Z7782 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R Z6853 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3831,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1082 87),(R Z5119 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2046,(R Z5751 u124 124),Z2046,Z2046⟩,⟨(R u126 Z2774 126),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u72 Z390 72),Z4252,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1347,(R (R Z5235 u27 27) u91 91),Z1347,Z1347⟩,⟨(R u107 Z2227 107),Z6014,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2978 126),(R (R Z7598 u30 30) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z589,Z4526,Z589,Z589⟩,⟨(R u87 Z1613 87),Z5369,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z5646,Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4993 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R Z5654 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R (R Z7004 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3859,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u22 Z1098 22),(R (R Z5124 u78 78) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2051,Z5757,Z2051,Z2051⟩,⟨Z2795,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z401 72),Z4278,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1355 u94 94),Z5240,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2233 107),Z6052,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,(R (R Z7603 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z594,Z4570,Z594,Z594⟩,⟨Z1630,Z5376,Z1630,Z1630⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6578 u30 30) u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z968 87),Z5013,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,(R (R Z5672 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2647,(R Z7182 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1193 87),(R Z5143 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,Z5778,Z2080,Z2080⟩,⟨Z2834,Z7413,Z2834,Z2834⟩⟩,⟨⟨Z460,Z4436,Z460,Z460⟩,⟨(R Z1434 u27 27),Z5261,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2249 43),(R (R Z6200 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u64 64),(R Z7664 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,Z4673,Z617,Z617⟩,⟨Z1746,Z5398,Z1746,Z1746⟩,⟨(R u128 Z2477 128),(R (R Z6739 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z5041,Z1000,Z1000⟩,⟨Z1979,(R (R Z5692 u27 27) u91 91),Z1979,Z1979⟩,⟨Z2677,(R (R Z7248 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u72 Z286 72),(R Z4124 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1286,(R Z5164 u78 78),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5807,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R (R Z7454 u30 30) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,(R (R Z4479 u27 27) u91 91),Z501,Z501⟩,⟨(R Z1488 u30 30),(R Z5295 u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2308 45),(R Z6304 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7754,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4912 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R (R Z5597 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,⟨Z1030,(R Z5078 u78 78),Z1030,Z1030⟩,⟨Z1996,Z5713,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R Z7317 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4188 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1321,(R Z5186 u78 78),Z1321,Z1321⟩,⟨Z2206,Z5865,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4499 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R (R Z5355 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z6456 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z776,Z4936,Z776,Z776⟩,⟨Z1849,Z5618,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R (R Z4997 u27 27) u91 91),Z923,Z923⟩,⟨Z1886,(R (R Z5658 u27 27) u91 91),Z1886,Z1886⟩,⟨(R u113 Z2602 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z183,Z3863,Z183,Z183⟩,⟨(R u22 Z1105 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2057,Z5762,Z2057,Z2057⟩,⟨(R Z2811 u23 23),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4288,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1359 u94 94),(R (R Z5247 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z6066 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),(R Z7646 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z603,(R Z4578 u124 124),Z603,Z603⟩,⟨(R (R Z1650 u16 16) u64 64),Z5381,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6586 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z986 u91 91),Z5017,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1959,(R (R (R Z5677 u27 27) u91 91) u124 124),Z1959,Z1959⟩,⟨Z2652,Z7192,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5150 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u72 Z2085 72),(R Z5783 u124 124),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2844,(R Z7429 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1451,Z5269,Z1451,Z1451⟩,⟨(R u107 Z2269 107),(R Z6244 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),(R (R Z7688 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4692,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1768,Z5411,Z1768,Z1768⟩,⟨Z2483,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2483,Z2483⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R Z5048 u124 124),Z1004,Z1004⟩,⟨Z1984,(R (R Z5697 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u49 Z2682 49),(R (R Z7260 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,(R Z4150 u78 78),Z318,Z318⟩,⟨(R Z1301 u91 91),(R Z5171 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2155,Z5818,Z2155,Z2155⟩,⟨(R u128 Z2871 128),(R (R Z7458 u30 30) u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4484 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,(R Z5307 u124 124),Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z6324,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7770 u30 30) u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z724,(R Z4916 u78 78),Z724,Z724⟩,⟨(R u43 Z1802 43),Z5601,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),(R Z6824 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3818,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1037 u88 88),(R Z5084 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2017,Z5720,Z2017,Z2017⟩,⟨(R u22 Z2750 22),(R (R Z7335 u16 16) u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z346 87),Z4218,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1333 u30 30),Z5197,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2216 43),Z5976,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2950,(R Z7568 u88 88),Z2950,Z2950⟩⟩,⟨⟨Z565,(R (R (R Z4503 u27 27) u91 91) u124 124),Z565,Z565⟩,⟨Z1588,(R (R Z5359 u27 27) u91 91),Z1588,Z1588⟩,⟨Z2329,(R Z6468 u88 88),Z2329,Z2329⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7812,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4947,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1856,Z5624,Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u86 86),Z5002,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1890,(R (R Z5663 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u113 Z2613 113),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨(R u22 Z1114 22),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2066,Z5767,Z2066,Z2066⟩,⟨(R u87 Z2822 87),(R Z7388 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4300,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5251 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u107 Z2241 107),Z6112,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7653 u30 30) u88 88) u94 94),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z609,Z4604,Z609,Z609⟩,⟨(R u128 Z1670 128),Z5385,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6594 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z5022,Z992,Z992⟩,⟨Z1966,(R (R Z5682 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2661,Z7200,Z2661,Z2661⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R u22 Z1216 22),(R (R Z5154 u78 78) u124 124),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u72 Z2090 72),Z5791,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2852,Z7438,Z2852,Z2852⟩⟩,⟨⟨Z478,(R (R Z4469 u27 27) u91 91),Z478,Z478⟩,⟨(R (R Z1461 u91 91) u124 124),Z5273,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2275 107),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7703 u30 30) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4712 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,(R (R Z5588 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z6781 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨Z1988,(R (R (R Z5702 u27 27) u91 91) u124 124),Z1988,Z1988⟩,⟨(R u113 Z2708 113),Z7278,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4166 u78 78),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R Z1306 u91 91),(R (R Z5175 u78 78) u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2178,Z5831,Z2178,Z2178⟩,⟨(R u128 Z2880 128),(R (R Z7492 u30 30) u94 94),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4491 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,Z5344,Z1509,Z1509⟩,⟨(R u109 Z2316 109),(R Z6356 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z7777 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4924,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5609,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3827,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1041 u88 88),(R Z5116 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2035,Z5743,Z2035,Z2035⟩,⟨(R u126 Z2768 126),(R (R Z7340 u16 16) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u72 Z384 72),Z4240,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨(R u43 Z2224 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2968 u62 62),(R (R Z7588 u30 30) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4511 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1606 87),Z5364,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2334 45),(R (R Z6534 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨(R Z826 u78 78),Z4981,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,(R Z5635 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5007,Z936,Z936⟩,⟨(R u109 Z1924 109),(R (R Z5667 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,(R (R Z7140 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 Z1188 87),(R Z5138 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2074 u8 8),(R Z5771 u124 124),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u87 Z2829 87),(R Z7399 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4423 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R (R (R Z5255 u27 27) u91 91) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2245 43),(R Z6170 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),(R (R (R Z7657 u30 30) u88 88) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z613,Z4620,Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5392,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6677,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,Z5028,Z996,Z996⟩,⟨Z1972,(R (R Z5687 u27 27) u91 91),Z1972,Z1972⟩,⟨Z2670,Z7238,Z2670,Z2670⟩⟩,⟨⟨(R u22 Z264 22),Z4117,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1260,(R Z5159 u78 78),Z1260,Z1260⟩,⟨(R u72 Z2095 72),Z5798,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2861 u64 64),Z7448,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z489,(R (R Z4474 u27 27) u91 91),Z489,Z489⟩,⟨(R Z1465 u124 124),Z5281,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2300 45),(R Z6276 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),(R (R Z7736 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4908 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1778,(R (R Z5592 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6789,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z5068 u78 78),Z1019,Z1019⟩,⟨Z1992,Z5709,Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4174 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1311,(R (R Z5180 u78 78) u124 124),Z1311,Z1311⟩,⟨Z2202,Z5849,Z2202,Z2202⟩,⟨(R u49 Z2902 49),Z7526,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4495 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1515 u94 94),Z5351,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6404 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3242 128),(R (R Z7783 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z772,Z4929,Z772,Z772⟩,⟨Z1840,Z5613,Z1840,Z1840⟩,⟨(R u49 Z2524 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3842,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1083 87),(R Z5120 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2047,Z5753,Z2047,Z2047⟩,⟨(R u126 Z2777 126),(R Z7357 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4265 u27 27) u91 91),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨(R u107 Z2228 107),Z6032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z2979 126),(R (R Z7599 u30 30) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4554,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1614,Z5372,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R (R Z6570 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4987,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1869,(R Z5647 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36052 ok36052)
