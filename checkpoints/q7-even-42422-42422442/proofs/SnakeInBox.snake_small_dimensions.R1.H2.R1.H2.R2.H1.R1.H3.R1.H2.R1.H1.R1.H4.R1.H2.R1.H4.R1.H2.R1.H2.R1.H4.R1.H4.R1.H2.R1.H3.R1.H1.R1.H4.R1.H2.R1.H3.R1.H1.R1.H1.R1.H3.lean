import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 8781713156148537688168) (lf 57349)) (node (lf 128105521160359) (lf 7600977371862391160848) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 900819989085880374) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 792723697592205324) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879669903) (lf 7822284261949826400280) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 9371900862525073948744) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 936826793187835918) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 1144021518340046878) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236851) (lf 864777997927317534) (lf 7852236851) (lf 7852236851)) (node (lf 1777875) (lf 122606552842276) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 8560081975002093977638) (lf 8523817079) (lf 8523817079))) (node (node (lf 1843359) (lf 7379382255796850196496) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702576) (lf 927833890268758056) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564909264) (lf 738665109706276872) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 1153049059767681072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 9371954874934276915216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 8855446061760190873654) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1071950177184858124) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 16040386703) (lf 918817894920978456) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 6494019616045590200356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253509) (lf 1008913530458210348) (lf 1253509) (lf 1253509)) (node (lf 105015777091751) (lf 8855364983772758523934) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1004417077924724784) (lf 6510288981) (lf 6510288981)) (node (lf 8523833459) (lf 792726996932493354) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351843) (lf 8264852992934283558928) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 9371765739143089799212) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 7674611221371986198536) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 882809992917844030) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 6715371531134182948888) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 8855355995265201438784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 17181376524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961376916589078724614) (lf 734173610880778264) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62126769446953) (lf 6715371534432717832222) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 9371954912317672259668) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 828760198977306660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 918841539252813888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532782744) (lf 7822194198753371848744) (lf 105565532782744) (lf 105565532782744)) (node (lf 761939) (lf 129756532932668) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 1153055656434892842) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10847144912192706764834) (lf 7084324422609508073488) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111478853765) (lf 7822338316140471222316) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1044936277747367944) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 140750239547452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124849165) (lf 8264916047727113371672) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 9372026958916594040896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 140753326931980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 107212585238552) (lf 1187857) (lf 1187857)) (node (lf 97318390276241) (lf 8264916051025648255006) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 122606955347980) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8707718976887310499876) (lf 16577896691) (lf 16577896691))) (node (node (lf 14564139161) (lf 113257751363619) (lf 14564139161) (lf 14564139161)) (node (lf 12953575607) (lf 8855301938875533361192) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 792708304429219848) (lf 794719) (lf 794719)) (node (lf 141303419248833) (lf 1062946276330930224) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727112241189) (lf 9371765723749927010320) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 9371954890327439704108) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375)) (node (lf 3326257) (lf 140753863868476) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 918813496874467344) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 8855355989767643299894) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 936838887815544844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468647) (lf 9371810764144247308312) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 1080973869785677896) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 7674701296663068655630) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 918841537642201128) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460931465252) (lf 7822320294045380313118) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1777815) (lf 140752454975524) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 140749837746214) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253521) (lf 8264825971336519286800) (lf 1253521) (lf 1253521)) (node (lf 175926223028272) (lf 8855446054063609479208) (lf 175926223028272) (lf 175926223028272)) (node (lf 843843) (lf 8707601867903835865096) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 882806693980307506) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 1342130966025822242) (lf 6198817661073102192664) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 15772278987) (lf 9372026953419035902006) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 882802288551657484) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626571) (lf 878288798419763216) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071953479747289230) (lf 9371873814539030609944) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 9372026965513663807564) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488242360368) (lf 8560054952304818077732) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8855392005370522796062) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 140752455073840) (lf 6510288969) (lf 6510288969)) (node (lf 2097396) (lf 101166478753834) (lf 2097396) (lf 2097396))) (node (node (lf 1351717) (lf 6346436645261274316816) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 792708305234821128) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 1071964475802632260) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898341) (lf 7600815246673852039192) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 8265069192104676802624) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 129749620326412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956875) (lf 878307490654584856) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161333661736) (lf 7600815249972386922526) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178546321) (lf 1080987063925211232) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 1062950678135930916) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 153937533673494) (lf 1008911880586788928) (lf 153937533673494) (lf 153937533673494)) (node (lf 1556650) (lf 9371720700947792756776) (lf 1556650) (lf 1556650)) (node (lf 680011) (lf 17180549180) (lf 680011) (lf 680011)) (node (lf 1153061708849987774) (lf 855785096081817648) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11342766215) (lf 7822194185559232315408) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 9371864818334892130348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 140749837500424) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1071964470836232252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 7084369463003828371480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 8265060189303468556360) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541540430) (lf 8707601871202370748430) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 26939175854089) (lf 878296495940796446) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607913) (lf 7379517371482252951582) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623812) (lf 14965768204) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 2080595979) (lf 116561319755860) (lf 2080595979) (lf 2080595979)) (node (lf 1564855) (lf 7600959370658021179432) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 936823494652559368) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8707718983484380266544) (lf 3195139) (lf 3195139))) (node (node (lf 26940786647049) (lf 7822284257551779889168) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 7379562420672666271798) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 8707908112678497615880) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 8781587032269226901566) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 8855364976076177129488) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 8265069186607118663734) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 140748494503948) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 3219847) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819194023) (lf 8265042148516679974936) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 8265069198701746569292) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 8781587005880947834894) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936845489248256136) (lf 864785697394393132) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638307680295) (lf 9371846796239801221150) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827015) (lf 1004399485335765034) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 140748628918310) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843345) (lf 6198817656675055681552) (lf 1843345) (lf 1843345)) (node (lf 12953575601) (lf 1144006672785539112) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 828753600028393480) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 104465953177660) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1417387) (lf 7379409281792660979736) (lf 1417387) (lf 1417387)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 140749299908620) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017446539126980612) (lf 954852740864573456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 954876378753957966) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 828759099465662500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691241495) (lf 927841589735833654) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1080950780041494558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 130856045183086) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 1044928579018129450) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 7527028265980833103888) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336097181701) (lf 9371810775139363586092) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 1153018270757289992) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 1071971072872398928) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 756688308335345688) (lf 59927477723179) (lf 59927477723179)) (node (lf 129756332400842) (lf 8265096213702441074752) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507057627309) (lf 936853181466918924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671497359) (lf 927848735823216664) (lf 10671497359) (lf 10671497359)) (node (lf 12953460909) (lf 756691606870229022) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966672) (lf 116010825875464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419117745) (lf 882795691481989156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253527) (lf 1008916278633300040) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 950373883335802942) (lf 1007643) (lf 1007643)) (node (lf 17249067249) (lf 1062950678941237296) (lf 17249067249) (lf 17249067249))) (node (node (lf 12282290311) (lf 9371720687753653223440) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 927836089292013612) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1062924286098374664) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 1071971067906097212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869319544422404) (lf 3342703) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 7822239225953552613400) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 7822347338732888768584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 7674611224670521081870) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 918823944785068062) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717969971) (lf 8855256897381701435422) (lf 7717969971) (lf 7717969971)) (node (lf 729159) (lf 950356287928270862) (lf 729159) (lf 729159)) (node (lf 8121131109) (lf 8707908128071660404772) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2089151) (lf 9371846801737359360040) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 828740405888663560) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1153029268558086192) (lf 3293443) (lf 3293443))) (node (node (lf 10920688686960707141640) (lf 9371810759746200797200) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99135754527527676485877828) (lf 8265006136212335362102) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 765690004797243404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 954842293893496848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 8265096208204882935862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 101166478606348) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 7600977376260437671960) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 8265096220299510841420) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 7674593222366639472676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1466515) (lf 954857689941966892) (lf 1466515) (lf 1466515)) (node (lf 105015777091763) (lf 8855355976573503766558) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 122607895969840) (lf 1630359) (lf 1630359)) (node (lf 1693419988264583256) (lf 8781587019075087368230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 303139) (lf 7379409277394614468624) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 7822239236948668891180) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 8707610875103090622472) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 129754720993340) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 8855148807692109463576) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749316948012) (lf 107764488110092) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1171471) (lf 89619862323216) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 1080947481506611224) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 1080977168320561230) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 7674638258362913259556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 7084324435803647606824) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368537) (lf 116011227922492) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 8560226092389193351210) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026913085091496068) (lf 8855193839290336739344) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 8855337969871575646252) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 101164197052424) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 140753327554668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 8855446067257749012544) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 1071971067906097164) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 10671480967) (lf 10671480967)) (node (lf 11879653521) (lf 7379472335485979164702) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 1071946878650122276) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253513) (lf 112161125761100) (lf 1253513) (lf 1253513)) (node (lf 69823216672799) (lf 7527136365566029725736) (lf 69823216672799) (lf 69823216672799)) (node (lf 14899888330) (lf 140753461993582) (lf 14899888330) (lf 14899888330)) (node (lf 141304358904001) (lf 855780690384879664) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8486322021408760414342) (lf 7822239221555506102288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 954857687056285740) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 1153025967338799112) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 140753058463804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 129753983303844) (lf 9371765728147973521432) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 9371873840927309676616) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 7674638246268285353998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 7600923336363444011038) (lf 133602945163411) (lf 133602945163411)) (node (lf 974919) (lf 140752454795278) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 765703200144965670) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552427150) (lf 5829855753602429288464) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833759) (lf 918826691014000680) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348688) (lf 1152999579059339272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 9002947953457562779696) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 8265042144118633463824) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 7600959378354602573878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 936826793187459084) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473729) (lf 8781695128555888640080) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 7822338300747308433424) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 101166075904012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468651) (lf 8265006119719660945432) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412361) (lf 8855446071655795523656) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 1044913185855340558) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456911) (lf 774711505823563816) (lf 11879456911) (lf 11879456911)) (node (lf 7852154917) (lf 9371810767442782191646) (lf 7852154917) (lf 7852154917)) (node (lf 1827033) (lf 950373881590972452) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 101166210318374) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953313433) (lf 7526956208386795044880) (lf 12953313433) (lf 12953313433)) (node (lf 1441187619047702576) (lf 9371873823335123632168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 7231862342004387381256) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 8781713125362212110384) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 1080943083460100112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 1008906380142968886) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 140748897206284) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 13087211555) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 9371864807339775852568) (lf 16040583311) (lf 16040583311)) (node (lf 101553901283135817486237712) (lf 1008918474770874444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 828755800930730020) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1745049) (lf 94566053412899) (lf 1745049) (lf 1745049)) (node (lf 105015777091735) (lf 927828392710619166) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1062972119417978928) (lf 5973385289) (lf 5973385289)) (node (lf 8523833451) (lf 7674638261661448142890) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 8855148803294062952464) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8707628889501600137224) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 140750240546878) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350187) (lf 7084306412609045069848) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114947084) (lf 918839885153534016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 107756703416332) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961593089371192508422) (lf 878288798956634136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695639569) (lf 7084306415907579953182) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579089) (lf 1080980466855444564) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 101166076100644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 927848738507571264) (lf 1253401) (lf 1253401)) (node (lf 12819259563) (lf 8264916056523206393896) (lf 12819259563) (lf 12819259563)) (node (lf 761931) (lf 129757338239036) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 7674647272159237783600) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10847144904496058220550) (lf 7379472327789397770256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907571875973) (lf 8265060173910305767468) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 1062950676256882696) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 936856480001851452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723173) (lf 8855211858086892765208) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644899552838074382) (lf 1144019866925072448) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584177088541573222) (lf 140753863868428) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9346855575561) (lf 1144003925751349272) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833321) (lf 8855211861385427648542) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632900) (lf 116010288283660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393353) (lf 113262784872526) (lf 12416393353) (lf 12416393353)) (node (lf 140200686117047) (lf 864783495485456424) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 101164196659208) (lf 778319) (lf 778319)) (node (lf 1157564758318907584) (lf 1071953475719888944) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26940786663433) (lf 7379562399781945344016) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1080958476622889004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 7674728344649111994430) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9371864802941729341456) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 918834387595395126) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 1044925280483049484) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454313395251101828) (lf 3506553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243151) (lf 7527172385566955733016) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412305) (lf 9372026963314640552008) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 7674728318260832927758) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940553) (lf 107213658980392) (lf 14026940553) (lf 14026940553)) (node (lf 169332575797298) (lf 8265042151815214858270) (lf 169332575797298) (lf 169332575797298)) (node (lf 1728711) (lf 116009617293350) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 882796790993616934) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581209) (lf 8855121781696298680336) (lf 1581209) (lf 1581209)) (node (lf 175926223011888) (lf 1008898683561574440) (lf 175926223011888) (lf 175926223011888)) (node (lf 942187) (lf 8781388844198808289288) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 1098979476094484530) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 6346391613663047041048) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 1144014369366933558) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 936845484885409804) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 864780748316999696) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369614) (lf 8265096191712208519192) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178595533) (lf 1144026463994839116) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 8707628904894762926116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080579607) (lf 1144021519279570988) (lf 2080579607) (lf 2080579607)) (node (lf 7010591510958326464662) (lf 8855446048566051340318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 122608298688574) (lf 8120967257) (lf 8120967257)) (node (lf 2097388) (lf 140749837778986) (lf 2097388) (lf 2097388))) (node (node (lf 3020234789) (lf 6715371526736136437776) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7231916385199915925512) (lf 1990819) (lf 1990819)) (node (lf 3244315) (lf 140750643200068) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 7822176175558769311768) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 8855365002464456196160) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 130849266171916) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431691) (lf 900809545872900120) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914660876304) (lf 7822176178857304195102) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 9372026976508780085344) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314385) (lf 1098979475154960420) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261056275853262856) (lf 1008913531800387648) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1458346) (lf 7084369471799921393704) (lf 1458346) (lf 1458346)) (node (lf 679963) (lf 17181597756) (lf 679963) (lf 679963)) (node (lf 1153061708313116862) (lf 882806693846089776) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15503532199) (lf 8264916043329066860560) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 7822347323339725979692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 882780298319200264) (lf 16443613413) (lf 16443613413)) (node (lf 3457321) (lf 140750642249788) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 7379517368183718068248) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532717199) (lf 8855355999663247949896) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182222) (lf 747675607495917582) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 44531361898505) (lf 819744752982736926) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030800529) (lf 7527091324072197799966) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443449557) (lf 116012436029452) (lf 16443449557) (lf 16443449557)) (node (lf 66528306159701) (lf 8781587017975575740452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1270031589404983306) (lf 1080987066810892384) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 1062924286097981448) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7674728336952530599984) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128485) (lf 8265006115321614434320) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 1153035866567475262) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 128105521225897) (lf 927820696129224720) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769540) (lf 8855364996966898057270) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 91263491948556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11476983951) (lf 8855337958876459368472) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 8855365009061525962828) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946225) (lf 6494001601647080685604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 878307491996762156) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 7600977379558972555294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 116010826154026) (lf 2023647) (lf 2023647)) (node (lf 1144050111280365750) (lf 7674701309857208188966) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1843393) (lf 6346391609265000529936) (lf 1843393) (lf 1843393)) (node (lf 141300197744817) (lf 7084369473998944649260) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 747672308961034248) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 107764488110140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 7526983234382605828120) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 140749434142732) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797121270329483274) (lf 954870333050617872) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416605737) (lf 8855446045267516456984) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 9371900865823608832078) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 792723698397610020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719529) (lf 9372026940224896368670) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901657) (lf 130856850489454) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 1062942977796046890) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 774711505958748292) (lf 7600815242275805528080) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 828760197098258440) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 140751448506448) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 9371702677753190219800) (lf 59926403964941) (lf 59926403964941)) (node (lf 129756131049668) (lf 8855392024062220468288) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906676941) (lf 936856480001851404) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892722831) (lf 954852741401444376) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 9371702681051725103134) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 122607895642120) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 936838887815741476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893321) (lf 1080973874818842696) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 819747499211669544) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 1004417078864248894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249067233) (lf 1071957878195994672) (lf 17249067233) (lf 17249067233))) (node (node (lf 15503646887) (lf 7084369458605781860368) (lf 15503646887) (lf 15503646887)) (node (lf 5302198343) (lf 9371873825534146887724) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1071931485487333384) (lf 16443547813) (lf 16443547813)) (node (lf 3309867) (lf 140751447654460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 96768634470564) (lf 8264961083723387158552) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297806) (lf 8265069196502723313736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 828759097989267470) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398541) (lf 918841536971112478) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 9371765731446508404766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974937) (lf 116008006680590) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 8781695104366632828964) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7600977385056530694184) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 639585917903945736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 8560226095687728234544) (lf 3326211) (lf 3326211))) (node (node (lf 10920940892388331913224) (lf 7527172381168909221904) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99135164195684672269221896) (lf 8855301946572114755638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 792711602964119564) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 8781695121958818873412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9371900831738748370960) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 8855392018564662329398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 93462515236876) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 16040419471) (lf 7822338305145354944536) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 8855392030659290234956) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 8560036937906308562980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 954857684640227372) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 918821193455861790) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 116010288382000) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 8707908129171172032550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 7526983229984559317008) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 8264961094718503436332) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 8781397851398063046664) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 130854232637500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 711652312061558808) (lf 1400971) (lf 1400971)) (node (lf 59928551661581) (lf 7600977398250670227520) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 114361557975052) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43432789811215) (lf 107212048367632) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446957) (lf 9372026936926361485336) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 9372026966613175435342) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 8560081973902582349860) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546503) (lf 107214598504502) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 7379472340983537303592) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 122608297689148) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 8707800044979138199594) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1026915284114751620) (lf 756683910288834576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 900814491527741484) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 855785093397463048) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 140753864425588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 7527046284777389129752) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 1008911877701107776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1098992666072973324) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 1080953530968047640) (lf 13892706439) (lf 13892706439)) (node (lf 16174686377) (lf 7527046288075924013086) (lf 16174686377) (lf 16174686377)) (node (lf 1728707) (lf 1004417075240370184) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1098968476816998436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1515673) (lf 112163273244748) (lf 1515673) (lf 1515673)) (node (lf 12953575607) (lf 7600923341861002149928) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 140753462091886) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 882802288551755824) (lf 17248952545) (lf 17248952545))) (node (node (lf 1384489) (lf 8264961079325340647440) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 9371900847131911159852) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 1071986461069115452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454789) (lf 3506545) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754184655012) (lf 7379562404179991855128) (lf 129754184655012) (lf 129754184655012)) (node (lf 44535523156041) (lf 8265096218100487585864) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114734831) (lf 101164599705614) (lf 17114734831) (lf 17114734831))) (node (node (lf 10035389090457605734408) (lf 1080953531370700830) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 16308920467) (lf 16308920467)) (node (lf 581655) (lf 950356289404665892) (lf 581655) (lf 581655)) (node (lf 134706416615636) (lf 828759099599880230) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302681) (lf 6346364587667236257808) (lf 1302681) (lf 1302681)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 1153035865627951152) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 8855337954478412857360) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 7822320307239519846454) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 1062927584632881164) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506497) (lf 1153049061915164752) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 101716705222821) (lf 8265060158517142978576) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035269) (lf 7822338321638029361206) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 90163980304396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243175) (lf 8855301930079440338968) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434569) (lf 1008916275747618888) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 1062927584633257998) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 878296496611885096) (lf 14026940559) (lf 14026940559)) (node (lf 7852236837) (lf 7527172388865490616350) (lf 7852236837) (lf 7852236837)) (node (lf 1777863) (lf 1004417077119418404) (lf 1777863) (lf 1777863)) (node (lf 8523800691) (lf 936849888703545382) (lf 8523800691) (lf 8523800691))) (node (node (lf 15100797073) (lf 7600743184681767469072) (lf 15100797073) (lf 15100797073)) (node (lf 175926223028284) (lf 8265096200508301541416) (lf 175926223028284) (lf 175926223028284)) (node (lf 876645) (lf 7674584199774221926408) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1153055656837546032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9372026932528314974224) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9371954895824997842998) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 101166881308684) (lf 15906726059) (lf 15906726059))) (node (node (lf 111062084075659) (lf 734170311808974864) (lf 111062084075659) (lf 111062084075659)) (node (lf 855780697633505422) (lf 7822347312344609701912) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461164236816) (lf 9371954907919625748556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 765702100633337892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1745029) (lf 94568939716652) (lf 1745029) (lf 1745029)) (node (lf 135802505339063) (lf 9371873817837565493278) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 1099000916437008432) (lf 8120901717) (lf 8120901717)) (node (lf 17248985325) (lf 8707655929791062081578) (lf 17248985325) (lf 17248985325))) (node (node (lf 1400995) (lf 711647914015047696) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153014972222357512) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 936856486981271620) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 7379454317788934766616) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 9371864829330008408128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 114354578489356) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961593097067841052682) (lf 774708756306296856) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62126769446929) (lf 7379454321087469649950) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 9372026969911710318676) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 936849888569327652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 153933305790472) (lf 954868685058244672) (lf 153933305790472) (lf 153933305790472)) (node (lf 12752142506) (lf 8855211866882985787432) (lf 12752142506) (lf 12752142506)) (node (lf 1007709) (lf 130856849883196) (lf 1007709) (lf 1007709)) (node (lf 140204310388927) (lf 1153019372953288752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10847144912192639614982) (lf 7527046280379342618640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 8855355984270085161004) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 1071957875511640072) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1044942872669356092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 774702706844860440) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 7600977402648716738632) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 738668408241160206) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175854093) (lf 1144021517937393688) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030833297) (lf 774706005379743774) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544200349672429731908) (lf 122607358050316) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880243) (lf 8560172045895129923620) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139161) (lf 1144027568137027662) (lf 14564139161) (lf 14564139161)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 74770817318920) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 1098975073886765104) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128487) (lf 7527136352371890192400) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 1153029269497610302) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 7822347307946563190800) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1062939679260966924) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583345) (lf 7600959361861928157208) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434513) (lf 1144024264971583560) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8560226076996030562318) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 819749701120606252) (lf 114910844559497) (lf 114910844559497)) (node (lf 169332575715364) (lf 8855337962174994251806) (lf 169332575715364) (lf 169332575715364)) (node (lf 2023635) (lf 122606687060006) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 1062940778772791334) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843353) (lf 684626316250775568) (lf 1843353) (lf 1843353)) (node (lf 12953575609) (lf 9371954888128416448552) (lf 12953575609) (lf 12953575609)) (node (lf 876611) (lf 1153011673687425032) (lf 876611) (lf 876611)) (node (lf 3326221) (lf 1062947375842558002) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 6715326495137909162008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772246155) (lf 7527172407557188288576) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 1044931877552914444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9887652990688889487364) (lf 900827137522073616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731336846) (lf 8855392002071987912728) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858316945) (lf 8265096221399022469198) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 8781415881189735350308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 864791194952532022) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1008893186003435550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 114361557999696) (lf 6510288921) (lf 6510288921)) (node (lf 1999084) (lf 882798990016872490) (lf 1999084) (lf 1999084))) (node (node (lf 88255274378863047984037892) (lf 7084306408210998558736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8855301941074556616748) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 7674638242969750470664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 1044949475108126800) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 8264898033328603856920) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697860) (lf 927847084408291392) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 134148203708428) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956871) (lf 900827138058944536) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 8264898036627138740254) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8265082710607389065360) (lf 1144037459111116896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419314353) (lf 140749837729828) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1261056275853262856) (lf 107215269593152) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575917) (lf 7379517376979811090472) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 17180647484) (lf 1007691) (lf 1007691)) (node (lf 9445881518900173848766) (lf 936849889374634032) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100616656707719) (lf 8855211853688846254096) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 8265069181109560524844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 936823494652952584) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 1044949469739221052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577771) (lf 7527091320773662916632) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 918844283200045128) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 7674593210272011567118) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398543) (lf 878301993499017246) (lf 44533509398543) (lf 44533509398543)) (node (lf 8855301943827363070096) (lf 7600878300367170224158) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16443416773) (lf 122609505796108) (lf 16443416773) (lf 16443416773)) (node (lf 8121131123) (lf 9002947946860493013028) (lf 8121131123) (lf 8121131123))) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 8855337967672552390696) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 140746615259144) (lf 2089183) (lf 2089183)) (node (lf 3227907) (lf 8560172052492199690288) (lf 3227907) (lf 3227907))) (node (node (lf 57727112224777) (lf 8855301925681393827856) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 7600923349557583544374) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1153055654153191432) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 8560226106682844512324) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 8265096187314162008080) (lf 128104984289417) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 927841586850152502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110232232) (lf 936839987327189004) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 900803496411463704) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 927853681478058060) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 828753601907441700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 918828887084204067) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 7822338308443889827870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 122606955495466) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 8560226090190170095654) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100747921) (lf 6715326490739862650896) (lf 15100747921) (lf 15100747921)) (node (lf 17248559295) (lf 7379517379178834346028) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 114361557975100) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 15772000427) (lf 7600770210677578252312) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 8855337980866691924032) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144620) (lf 12348522508) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887797121270128132100) (lf 1008913528579162128) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055115281) (lf 1008889887468552216) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 8855446074954330406990) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 7010555471708161441828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 1144001175227400222) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 17181597880) (lf 15101272277) (lf 15101272277)) (node (lf 69827243663423) (lf 1071950177185005610) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1026915284316102818) (lf 7822176171160722800656) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115941660810297348) (lf 7600959372857044434988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7674647250169005228040) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 1071984267011932264) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 6715389545532692463640) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756332400836) (lf 954868682172563520) (lf 129756332400836) (lf 129756332400836)) (node (lf 15906676909) (lf 1044949469739221004) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480971) (lf 954870333587488792) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 6715389548831227346974) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 116007604027400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014896) (lf 1044925280483246116) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416393367) (lf 109964249989192) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 9371765736944066543656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 140751650029648) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 1098979475960266800) (lf 17249067201) (lf 17249067201))) (node (node (lf 15503515783) (lf 7379517363785671557136) (lf 15503515783) (lf 15503515783)) (node (lf 6912811079) (lf 8265096202707324796972) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 140746615652360) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 1062977062656868412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110510650499207) (lf 3441009) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062946280693907620) (lf 8855256894083166552088) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125265038) (lf 8855365006862502707272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 792711603769704462) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398537) (lf 927848736225869854) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 729111) (lf 122605076447246) (lf 729111) (lf 729111)) (node (lf 7852564565) (lf 8781713118765142343716) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613777367054) (lf 131954482544752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 8265060171711282511912) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 7231763262812585050120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 7600959357463881646096) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527523827993837576) (lf 864791192066850870) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 101164599328780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 1153049061109858372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 8560081976655523119240) (lf 8855446040869469945872) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 954863184614424630) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255299691) (lf 936842186350477324) (lf 8255299691) (lf 8255299691))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 8265060162915189489688) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 954875279242330188) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 8707610890496253411364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253523) (lf 954870334929666092) (lf 1253523) (lf 1253523)) (node (lf 101717107957911) (lf 9371864810638310735902) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 122607358148656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988264484952) (lf 8781695105466144456742) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 352291) (lf 7600770206279531741200) (lf 352291) (lf 352291)) (node (lf 17248559281) (lf 8855256905078282829868) (lf 17248559281) (lf 17248559281)) (node (lf 1990887) (lf 828755799051681800) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 134152767569980) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (node (lf 1925291) (lf 9371657641756916432920) (lf 1925291) (lf 1925291)) (node (lf 100344827939109294114947140) (lf 7822338327135587500096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148748914294828) (lf 129754720993292) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 43432789794827) (lf 1144003925214478352) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695672337) (lf 1143997876692516888) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724066449) (lf 1144027563506466894) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 8707655926492527198244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 900825489529700416) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 7527046293573482151976) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564270233) (lf 116012436029500) (lf 14564270233) (lf 14564270233)) (node (lf 14093884494345342271550) (lf 8707908131370195288106) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1368103) (lf 9371702673355143708688) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 9371846803936382615596) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 882806691161735176) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 936853181466918972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477755949) (lf 7600833261072361553944) (lf 59927477755949) (lf 59927477755949)) (node (lf 100948774286038799349235726) (lf 9371954901322555981888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 140751447654412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 1080971123154092056) (lf 13892837519) (lf 13892837519)) (node (lf 16174817457) (lf 7600833264370896437278) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 116009482878988) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 140748494700580) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1777817) (lf 1144026468625399884) (lf 1777817) (lf 1777817)) (node (lf 1581247) (lf 7822284270745919422504) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 639585914816921608) (lf 6510321741) (lf 6510321741)) (node (lf 17248952513) (lf 936845484885508144) (lf 17248952513) (lf 17248952513))) (node (node (lf 26940786663461) (lf 8855256889685120040976) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 8855446056262632734764) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 140753326932028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110510650499205) (lf 3539313) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669927) (lf 7527136356769936703512) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 8855392028460266979400) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 936849887092932622) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 1080971123556745246) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177395601554) (lf 8265006123018195828766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 1004399484933111844) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 792724797909237798) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 6715299469142098378768) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 8265069178910537269288) (lf 1581121) (lf 1581121)) (node (lf 17248821465) (lf 6493992579054663139336) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 8707908134668730171440) (lf 3211529) (lf 3211529))) (node (node (lf 101716705222823) (lf 900799098364952592) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595147973) (lf 8265042165009354391606) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 1071934784021839884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522881) (lf 8781713142954398154832) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 8855355968876922372112) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 8265060179407863906358) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 882795691481792524) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879637135) (lf 864774699392434200) (lf 11879637135) (lf 11879637135)) (node (lf 44535523123217) (lf 9371954905720602493000) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 140747018305550) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559503) (lf 900812295390167080) (lf 114910844559503) (lf 114910844559503)) (node (lf 169328817618980) (lf 7600959365160463040542) (lf 169328817618980) (lf 169328817618980)) (node (lf 2023641) (lf 1062972118612672548) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 1044936279760633894) (lf 8523800631) (lf 8523800631))) (node (node (lf 15101075615) (lf 7822104113566684741648) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702576) (lf 8855392010868080934952) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 101167015624754) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 1342096881098178570) (lf 1143993478646005776) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 13758980235) (lf 1080963974181027894) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 96761050169356) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582155) (lf 878285499884830736) (lf 24740152582155) (lf 24740152582155)) (node (lf 1071961176731369638) (lf 8855364980474223640600) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858317001) (lf 1080976068808933452) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 7674611236765148987428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116558434287748) (lf 107213927415852) (lf 116558434287748) (lf 116558434287748)) (node (lf 105015642841239) (lf 8265096195010743402526) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 140751649767472) (lf 5973385241) (lf 5973385241)) (node (lf 17181868268) (lf 1153018273038991402) (lf 17181868268) (lf 17181868268))) (node (node (lf 1466531) (lf 9371657637358869921808) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7600923344060025405484) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 828759097586614280) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 1062957276547874884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 7527028270378879615000) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 7822347334334842257472) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177957) (lf 127550328635404) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593097067773902854) (lf 864780748853870616) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132547092496) (lf 7527028273677414498334) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 1144030862041350228) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347121) (lf 1044936279626416164) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261056275853262856) (lf 954870336271843392) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1556658) (lf 774711502937882664) (lf 1556658) (lf 1556658)) (node (lf 761883) (lf 134154579509308) (lf 761883) (lf 761883)) (node (lf 1153061708850118878) (lf 101166881407024) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12282306727) (lf 7600833256674315042832) (lf 12282306727) (lf 12282306727)) (node (lf 8412670172896167502018) (lf 918828890037256236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1098979473275912200) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1062957271447273532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723149) (lf 9371720692151699734552) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300559) (lf 7822338331533634011208) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541573198) (lf 7674584203072756809742) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751733905) (lf 9371720695450234617886) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262711230546) (lf 14160461836) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1108019665060905138) (lf 8560226089090658467876) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 2080595987) (lf 1080980471888609364) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 7527172394363048755240) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 882780298318807048) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 140749300006960) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 7600923328666862616592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 1144008871808794668) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1153035862943596552) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 8707800055974254477374) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 8265069165716397735952) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 7822347328837284118582) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461608) (lf 1071946878649925644) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379454317793767399558) (lf 3187075) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040468623) (lf 7822320290746845429784) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395977) (lf 7822347340931912024140) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8707800029585975410702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027202705) (lf 878301994438541356) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 900806794946347038) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 950373881725190182) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 1071947978161750054) (lf 17114783927) (lf 17114783927))) (node (node (lf 1581201) (lf 9371630615761105649680) (lf 1581201) (lf 1581201)) (node (lf 141300197744825) (lf 1080956277599633448) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 1153035865762168882) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1342130965958639626) (lf 7084261376612771282968) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8634004080183119200394) (lf 7600959383852160712768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1062946276330831884) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 918841536031588368) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176328683662) (lf 954846691940007960) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573321) (lf 8855392031758801862734) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 1153014974101405732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080563219) (lf 878307492667850806) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 9371954882630858309662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 122609506648144) (lf 8120901705) (lf 8120901705)) (node (lf 17181868268) (lf 936842186350624810) (lf 17181868268) (lf 17181868268))) (node (node (lf 95119098552453) (lf 7379454313390888255504) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505183301) (lf 864785694508711980) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 8560081958509419560968) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1062963873617641552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898317) (lf 8855193843688383250456) (lf 33538124898317) (lf 33538124898317)) (node (lf 114362968260804) (lf 9371873836529263165504) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175177901) (lf 17180360716) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431687) (lf 918823944382414872) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686313) (lf 8855193846986918133790) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 1144046255204139120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 855774093315112996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 153937533673480) (lf 927851485340483656) (lf 153937533673480) (lf 153937533673480)) (node (lf 173727132655660) (lf 7527091329569755938856) (lf 173727132655660) (lf 173727132655660)) (node (lf 614427) (lf 17181696060) (lf 614427) (lf 614427)) (node (lf 1148553160883421374) (lf 1044936280431722544) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 127005875314855) (lf 774698308798349328) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 8855364991469339918380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1044909887320457224) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 1062963868517138492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 7600878297068635340824) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 9371864833728054919240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 765690006005432334) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175837705) (lf 900809546275553310) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 17181696012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679253) (lf 1153035864822644772) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960965571011592206) (lf 123158389522528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564831) (lf 900812292504485928) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 6493893499862860808200) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 8781532981377116962864) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128457) (lf 864770301345923088) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 738668406630367244) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195197) (lf 8781587035567761784900) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 8855391997673941401616) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 9371873831031705026614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992018976014504) (lf 792726996127137804) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 12819193999) (lf 9371846792941266337816) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 9371873843126332932172) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 747687702123823140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 954857684640038947) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503480342) (lf 8265060166213724373022) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 116010826203184) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 8707800042780114944038) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1008911880251703440) (lf 7084261372214724771856) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953526449) (lf 7527091331768779194412) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 3326223) (lf 127555697705020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 900825486644019264) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 104465953177612) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270329483268) (lf 1080971122617221136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 9371954879332323426328) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595473) (lf 9371954909019137376334) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 7231916400593078714404) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 1080963977066709046) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 6715389554328785485864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368585) (lf 17181696184) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 140748897353770) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412490009117514285188) (lf 8264898028930557345808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 8265042159511796252716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1153019370268934152) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 140753059119208) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9371900858127027437632) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 1062963868517138444) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892706443) (lf 1008895936929988632) (lf 13892706443) (lf 13892706443)) (node (lf 12953460905) (lf 7084324430306089467934) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 122604673794056) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 1062939679261163556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 1008918479804039244) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956063) (lf 7379562412976084877352) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 140752455336016) (lf 1728715) (lf 1728715)) (node (lf 141304358904033) (lf 140749837828144) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005875298439) (lf 7527091316375616405520) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 8855392013067104190508) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 7674701293364533772296) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 1071984262045827132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754184655018) (lf 819738703118647320) (lf 129754184655018) (lf 129754184655018)) (node (lf 8781650092016033906830) (lf 927851482454802504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7010555459613533536270) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 778263) (lf 1071979316391034894) (lf 778263) (lf 778263)) (node (lf 16443662549) (lf 1153051257985663012) (lf 16443662549) (lf 16443662549))) (node (node (lf 12819095703) (lf 139651063988344) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 8855355982071061905448) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 7674485120582419595272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 8781587024572645507120) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 7822320286348798918672) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 78069352218636) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440961) (lf 8707908152260916215888) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 1008885489422041104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 1062942977795899404) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 16040583335) (lf 8855355973274968883224) (lf 16040583335) (lf 16040583335)) (node (lf 62127843385361) (lf 9371900864724097204300) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 8781397866791225835556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1745043) (lf 1008900885470511148) (lf 1745043) (lf 1745043)) (node (lf 135802102669491) (lf 8265069173412979130398) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 950373882396278832) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 828759099868315690) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 417827) (lf 7822131135164449013776) (lf 417827) (lf 417827)) (node (lf 1153027620231119024) (lf 819749698234925100) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892547) (lf 765686707470549000) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 17181376572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 8265060184905422045248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177963) (lf 130854232637452) (lf 16175177963) (lf 16175177963))) (node (node (lf 43432789794823) (lf 1144021517400522768) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737416572945) (lf 6346436652957855711262) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353741) (lf 8855446078252865290324) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 1153018272636338212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282159239) (lf 918839888039215168) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 7600833269868454576168) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627771322520) (lf 122609505796156) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 115457101795695841518534718) (lf 1153051258388316202) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10846928731713944436742) (lf 6715389541134645952528) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125908377215173) (lf 7600977387255553949740) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 936849886690279432) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 1062953972912341052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 7822194189957278826520) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 1080969471739166784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1062977062656868364) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600770206283894702214) (lf 89620399194136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 7822194193255813709854) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 122606552645644) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7674701308757696561188) (lf 1990771) (lf 1990771))) (node (node (lf 12416393353) (lf 1008919579315667022) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 738665108095467528) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 1044931877553012784) (lf 17248821441) (lf 17248821441))) (node (node (lf 22542605918217) (lf 819734305072136208) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 1008900882584829996) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463)) (node (lf 3309873) (lf 140753461166140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819243179) (lf 7600923333064909127704) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 954873080219074632) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 882783596854083598) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015049) (lf 107212987891742) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094058533) (lf 8855301933377975222302) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038938879508502) (lf 116009483075620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147507) (lf 7674638259462424887334) (lf 8121147507) (lf 8121147507))) (node (node (lf 1581215) (lf 7084234350616960499728) (lf 1581215) (lf 1581215)) (node (lf 35738356260913) (lf 8855364989270316662824) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248821457) (lf 828752500516749320) (lf 17248821457) (lf 17248821457)) (node (lf 3227913) (lf 8781695110963702595632) (lf 3227913) (lf 3227913))) (node (node (lf 128104984289447) (lf 9371846788543219826704) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 765702099425329164) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 1153052360450097232) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p40258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da4004502990fe219a804c1a12011245622485588fc7223c3f147a9829a1de63bc87a890d718642eb886a837306840dc486b8c6a163c431888f109d06e62e481b890af173c429c1a103711fbe2f2860e8fcb015c28e43cf874a0f3a3e2c5df0c211dd631a82c90bce21923b3c7870bcf22443ed458d8ba606ce0d081b4800f06cc003458b8c7a11b63ba886a869f223c3e041b3833636540d981f71b7d06ce0ce8da1034242fc0d985cf04de06d20d9c2310365001e48a8dad0342001c1a7823f08da06d21a7c0070342162c2e7834e8b17001c1c78ddb034237842c581b3046236842c681b9004e35a404c908e8b1b001c1f18de5036608c46d08de10b6e24546d685c91bbe1a7481488630ece1f3485a438f834200fc2ea81b88367378448a8dad0342421c0da81b31bb617246ef8d6908aa1a7421d8bc520ee0e3c15086d68b17378448a8dad0c32186c6f18da10462421c6ed8d6908aa0a6c21d907687c706842e9834f807606e20ddc5df0c1d001e6df834f1b6a076c48a8dad03ee08346ca8ddf0bb242fc0dd81af0bce09bc6e68de1060216bc34e8de50b160f8c00383a30b1a070c6ed87c120961d9c21888630c6d162e2c582f103821f043b388630c690f8e48a8dad041a377c6f0869d0b5e35a46e681f71b2a17640ed8cd919b61fbc0e087c10f861d9c3b587d90f8a1f9442882c905960cd4179858f06fe039408986191bae35dc0938de306460c941f147ef922a36b41068ddf1bc21a740fb8d950bb2076c18783111bae1f143b387c1052e070c0238d768f8b1f6486345e7a17e08346ef81f71b2a17641a78db503b6368485b90b505e21f3c3b587c30386001c3e28de10b5e179a3e2c34f1b6a373418090b88edf10c405a41bb80760d3c6da81a10376174c6f283011b991b7e3b787c48bcf432430d87d50b1e1dd442b446d9ad2173c12f8de087c713ac276851d082e0e9c02b846d0bce0f8a1a7c9151b5a068401d86df037617242e78ddf1bc21a74429834f04ba37321a7c1db05921f6c3b587ef069e3732864c61b0451214e0d0803b0dbe06ec2ca9005122a36b46e6837f1b7e0c646eb46df83b606841188da11b7e07dc10690b71b2a377c18790b50bb240143e787d10dbe1b8c3b5876f1bca1f0c42985b1038641d40038d770b1e187c6f182a30691431e164837d210143163118558a16b245485a8daca16f42dc6d050c38f82223c3ec41d78b5a00940eb85ad004a1c44860c13f065d42fe6b489151b5a096c6e650bd8fb20b2a85dc1a10ba61b8c0dd800f05f942e66f287251bcd42de0ed89151b5a07dc1068d951bbe17640e087c30ed61f3c85acd69216702641228226a1631f0c857c8910f9d42b60d081baa15742343c250a9874a00fc2ea83caa14f1d0c3b150a5874a00fc2ea83cca147066c0e050a1834217240da508d911e1f3248ad08d03422452848c509065d42360d0827104d637846b48da1212242346ed85d5059e06e284fc3a5079e009484ec42708a1426e00a83db024e14f420d50998c7602d484bc8690f1720fc3c550958f12424e43f8804a11b35a41388de1087616e41358da10132186c0ce823f0c76423443150918132186c0ce823f004e00fc6ed908f887602d43c2908d8ece1f34116508b8132094c05a5089834206ca843c1a1007e17540db508590ce420e43f87ba922b00ec0d982051b7d0e3e6ca85ed0562079459e8221071e375c48a80271ad241dc8418da10536378c34b8bc50db61d746e6837f1749420e04c907d0ece1f34113507d8f0a02d21c7c1e50bb217b448a82b120fa36846b4907701320a8c6f1861f0d2e08ac5e287cf0db61dac1c787c3174a07046df837d061e42060ad833aa0ff1dbc429858ea0fb0a5c83b507b8c6e41e63e6888f10c541de6b482b11aee044407289c4a0eb067402381c2a0e71e64838c8970f5941be2e68726a0db1b8c37d506ba0de41b4835849108f62842837d06f20d627ec23f89f4a0df41bc635848118e941be24c848d18c941b624f8493090e324a835ca01140e12144f95069808a17640e15067968e17cc5dd5065931a1bcc4c3506381461562830c5030a02417e0508558a0bb1c0438e905b8712416644288870fed415e2b4857d0e8d185e30b8ac5161e17c45864ad190f2204230bc61715a217bc56746178be617d459846158c2e164430a50558ad2136429a851ca0a707940ee8d86a0a315a4254842308e1413e2b5903ca09b10241fe851c883b189c3454417883a141420b504b874a13b42e883cea09306842ea81ba8c4f189c2ac504790864116449882e904b10ac23b47778eee209227bc4fd09ee1ce2821c56b07ae108c2538470a08308c41a4503f8ad212bc81ec3d708e940ee2b484b90b0140e6211844ca06f15b4387874f206b0a6c1a450338ace14cc095817520630534817c7ad112e1e7a816c7390f6640ae425889e894b0fac1d984a51053200c4488828a053186c31a50278bae187c3325025826e05e2811c5c50c19408632186530b59407e32286550b5940762998718a0370d4c80a50198d2a1a447ea50178ac214842ad8576a02b04c40b850138aba125c21f50119bc637843498daca01f1584250852d0af540362ae8561092e402e2968572a01300ec0dd5007833a08a2802c11905f9400e0cc81ac9acf400c017802b1acd400e70380291b05) (q (ReplayFast.packedGroup 6 0x44c626e8558a1d30da41a3834905ee43a2897c5e50c2144b606a8024a25712dc23a5129897e1602893c067028d44960699042a20f1fcc3fd889710961eb4424910702e1439e873812b109a05c43dac7ff0f691fae44387eaa2470524890c845223f221c3d14da19b4205c288ec31306de446e1778346a2331fcc3fd889710961eb44248171222f151c2bb50f98602225c3f48312a1c70d5487190ee9b0b361444a50f5a1f21eb2373c4dd0dcd1ece3d990f5070d44562b683730e9d444e1dc84eea22312b4211844ea21f107c229510d89b213ba885c84b109143ee2b690faa05f188435687ba812340bc0a4408f811e002c04850cb8bbe170c8655109858a19ec5a2510789ea15da882c56d01762cfc1b891038d121d3a880c6810b5943fe34086850b5943f626b84e6a1f719ec3a346738cda19cc2d64e898aca3a2287cc89710813a262bb8841112e1eb444a8e889fd3149c26b8fe8a1ef212487ac84b0ff520be26b8527025605243cf87a1112e224c3d6882f02e2151c27350f3912e2252878c64d0e5543be2b2870706aa1ce2876c841202d43ae2b2870706b21ce2874c23d0b59439e2968576a1cb1ce4871c895112e1fcc1c250d98242047401250d787ae106a866c5272023135c2ad9010a18f411c27350b987f220364178893101920c64438830a097135c290901189ce411c80b4fe989ce0524789c82f11261e82744c17109fa1ce26f2c3710e91378e2ef87469bc3212c3d94ddb8e32375e424884b111536861c28d958f5a361644b87f2835b00cc0d649078a66053242dc5b50d1a06646eb8907005606b43dc88910fb6216c2fd85d90bae3c4c7f482a1059603a474449079bae17b44838d85082d241e4838fe31b0b421c76f82571ca1241e1f689071ca2095c12f8edf1fce173c0da47c180de1f04447877a99b71c3c3a44cd9911621ae42587a68fdf171430747cd8b8e413430947bb8b8619622d0cdcd00b236d400382ff1b09016602c8dbe87331b0c2e185e503fe183a115c61f02c108a6029851c8383141c82b4161813a08aa02cc0590732433418d8d9506320c3c02c80071b0a06640e08161047e09b46d08d690452223c2d041618382373402c80071b0a336466d87bb1bb61f346d0824919b6336402c81c10f76376c3e68da1219a0c6c6ca830f000e36140cc8229111e1edc86c90b91bbe084c0b047cd807a173431289152096196436387288f7707046e690cd0636365417b830f00b2001c6c281990756170401987bb1b4209243f787b7111e08a63e087cd04511fbe6e680071b0a06640d690b9060a076c6ef8de50d86170c87147bba19a0c6c6ca830f00b21fbc0038d85006617040cc82830502378c6bb85db008e07143e0888f0f6e06b40ed90c683833734866831b1b2a0bd418f831d061e01640d380071b0a06646f085bb04c621ac3db87bb111e21fc3e087cd10ce08a46b48da10382376c21d82831bc6186431d41c1861e0e94808823b038140466e680071b0a13b480841c1800e36140cc803d004a01040e081c50b8e17646ef486b800e361486b8dcd000e361413185bb219a0bdc02c819919b2336c0d690b9060a076c6ef8de50b8a058443590e38df6183c30a84eb0bc61052870d08d0f6d437e0d386e305f9201e41f8806a1ab0d3c3db50b9800e36142da8199035a42e486a50dd87b2106a86ac1e11b29431e0ad834087330e646f35011860a3792435c6cd1bcd07060038d850332336466d83cd209a377c2ec81e1038117f62ec85fc8fdf37340038d8504c235a2114c229044e161c00281c48f9f186c31d476b8bc216b22f3c68f21a90cf6347886a84030f6c012405b813202d202ccdad000e361410081dd1b2a076c18d81a703d6377c2f281d900b2016c00a8cd919b60bf42ca86e50a3a0cf429e8612840336b43e782011b421dac6e642019b5a1f3c0038d85052a0a446f18dd71b9a09542f3868d20221a5c6ef85c304021fba3b5c0071b0a09043b587b7111e1f34863809d1aee0a846f190db8c3e401a2f3c76b06fe1ee42f382c8a18f001c8638d848f9f36b43e7888f0f6e37343b5c0071b0a066412a83051bca1b8c3b58de10b7606b40198ddb0ba213b437d476b834e1b8c3b580071b0a066466c8cdb0b9643640d685c10b6a40146ed8ddf063e0e9401e84ed209a0f3286cc0071b0a435e0178d688f9f36546d687cf2199435630c8634a1a7025407280ac8f9f1f343e080071b0a066418787cf037e161c2ed8005008e378c6bb90d50456434a86ac0071b0a0904869c29b1b4143360d3811905fa1b8c8668de4a18f066412082268f9f001c6c28199061e0c6c6ca81dd0381168604c80071b0a06642d082268ed70c7408d82fc8b43431c6ca87cf0ed61f0c3db8225000e36140178dd70b4209e20b0c5c706720d0418e831f02c2413428e85e30c2516860038d85033243346f285a12006160c0e0830f062236d485bc1a7216d16862e580071b0a336466d81db03ba07846d68dbf1bbe1b0c6e6860f0c2a0bfc2ce85a10bc617846da90050df60c74868c5370a39433600390cd1b09433e2e1860ea19b0c146e650cb8d5a1842863d0b91b7d42fe01e904aa173068c0038d851b9a0bfc1828db51bca0c6c85bc6e32009217643f885c8f0f22443c350b5912e2202847c7d10dbe41d23b2c765001141de07282c68ed3) (ReplayFast.packedGroup 6 0x13cc51f50578cf2415a8d0c70f0ada196c1bb874ea21f1a8c22d862f221d467e381871c99b715bc1bc8cdaa07b15bc06e903c89cb135c27243bf89de444c1df8658a33b45d41c5519b8de63fa28ccc0691b61457e2b3915ea32f13f438e51958c42445a8c9c5f10bea2ee27fac3ad1fe946461e983f6a3031aac442888710e945c623c8567228e12d425f917117462e9c5d2880b01760f4c2108897230145c68a384b5174645c45d3518f87a62e9a040c05f0102270416180f8a31b19745d3518b892a126c2448ba517462d168218ba68f5b0d5c3808567025614cc5a287ac8ee3002441f8770a1cf159c8735189825605228c3c4270ab146161b89108a30701940a650158ace0d6480a51618ada4582816cad10f49366e38e865d0fff40b4444479d8ffe1e720a7c85b011e053c6d84d8b9bd6362c0f08d9aa303207422e517f912e20728bec5df0d1545ee16082bf1399053e032806914b105160a784f5028945e63ad9146a21315b48845177967a1fca8bac14922e7447c3fb511389b2444a8b8c5f50a5e01a41e9848707ed45a642691658ffa0e2a8a4c355070944263a8867b0e9540b63548edf90f221da6d0c3bf09dd1fa63f4889716931fcc1c44b4780be106a5a2c8970fe622043cf83890e3a07bc0a64b3b8962413a59bc64d0e59240e2b38da090b72cdc42d8b4912062ce62b4836d0ea6336a55fc36d206e45aa42dc9030326216a51fc565205926a6299916890b72d1c59c87010aca240c59b81810322063455f89a9147e0d5c299812b0f5a225c3f988810f3e0e2438e8907058a17b402f806701ea2d1459d8369098a105c42d90871dbd43968ae871896871594872490392062cdc5a18b4906c70d8c8b24b439206063c4d4818b147e05fc55f812b16862d143ae910896872d0c5a3852b22a94426481818b147e2d1c0c789a90e022d0c8a49109168a22148078887108945ae2b7813d02f144265a18b470a5644168a787189a5713ec0a44cf18846156259fc62f0e59240e5a38b37120645ac387856d0e9e0d2466d8b430a5615843a88b4519e228fc1a08689052a2cfc19784890252448c2bd4cf1966e15b466d8751168a1c3c3a7865b168e2ce42958561031205ec4d482ed157e128488491050af621043449037112e2cfc678881d08be2d0620f8558920b108c326845092072d1c5a4870122d62d0c59c852b0ac22cdc481890516820d5c55f856f02fa05ec09e81791352037459f848b0af62124425888b0e321ba4394872d068e0d243b186470c7e0bdc14985ad06821c441974b41968e1c042958561166e240c482834706920bd48b68b4109b2048c51f83411a5615640519171157e04ac3d68897226d45c609e817901b245be0928024a2db14ac80b86f31bb545ae1b48b368f5b1eb444a81710aa21ce28a4cb470a5615848a4516982920cb666c871886570cac28d832ca2cf04ac7f4502da05a05c28b2c70f22c715b43aa8748a2c30db466d515f82e236566ca8388a2bb4114441514b8de61c62815c4d7075a138a59ec8970fd12cde59e8b47166e1c0c4818905032605fc0c7818b16862afc4d48a3f0a5604c48158b490ada1d54394872b0dd2172c80e914b06a21d243a5915b8d02445a815cb37168e2cf40c58a3f02fe2afc0988193168614ac2b0818f13521c0c1ac914b0e3a456c1cd875d072a0e745a28f49201e1a5c424902b0e79456e5a38b370e062cf40c58a3f03262d0c0bf8abf031e26a4295813106b245668a59157a03a453e3748728a297158444088851116225c443884b0f5a21143d381750af603ac0a650c789ae156c80b86f3218d44fe8798880906f225c41b84fea22f1c2438685ac967b2cdc59c911703022afc1a98b47031a28fc299833f032226a42b4913f0afa15fc3ad8753168a0bb45a482c51e9a417468b848d09321a6c24f85ed167e2cf47a88b3b07ae2454209513f966e2ce488b8181157e0d4c0c6833f1f460dc459b8b39222e060455f8353168e06342b38a3f0e062d2439486e9203a45644405117966e2d0c8a58a3f025a2d1c295856116721c0c88b914f157e0d4c88c838922ae1d445a2913f112e1fa418982ef228144fe2958561227d455e59c8353168615845a4876322ae456644b87ad112a40542a890eea2af2d1c29585610e062204420901d0aee1ba42ae872d0c9a2cf28a7d117166e452c51f812d168e14ac59c817d1352453c1aa8b490ea22d148aad123201d453e59b914b147e453c44b87e9025a2d1c381911ca2a70dbc1a3514f825a2d1c29591378f3e052288bcb37229628fc5a3852b0ac22ce43819137157e0d4c39486e9203a22044428897110e1eb44229117202944de59b914b067e05f489b514b831226a459c8b3702f62afc1a98b470ac214ac098911907120b145a2914b0ea22d248a788970f5a225480a91518aa243aa8a7c841202e048c5a0514d8dd21c628a5c18913522ce459b817b157e0d4c5a385610a5604c488c8389058a2d1438191498e521cac374864d0e322cf48a1c8850aba221c8a151478ad2131429d8580a28b1a5c38e5143908a15da8a0c371068d44fe44088410e3a1a842bd513d8ab61bcc82547fd8ffe1ff289dc89d104721e441151398c9a130c2285137967226a42b7836f1f460d545a4874b221219ec1768f56a26b14bc899c5ef0e3915ce294849b0ae5))) (q (ReplayFast.packedGroup 6 0x43f2883c03d0795034606891e2828f051c864cf1309c942ce2238558a13f197422d509b87561392834c44f023e109c01250538f7a412e3c580b6a06f0f5c2094897827e224e028851c91230b7c36b413982720092447c563221d221e01e909e910b158c8ea43bf89b20efa252c3a3094921fe2b0911890f3158488348718016426a436c55b209520be2b3882e90cb0da481b4861856645ea42ac56b225506b62e081ac8bcf16bc2f3416183360582428c1e320a5212e0f390688e730674859457b833a43220b9c56702e506fe0cd81be85e715842bd419f833e0bca0e1c19b038507160cd81c4844f0674113422d833a08b2117c19d045d0ece1d183b2876b0e8c1da43b787460eda274c4d709d111762b1845c89c7135c27145798ac215e22b2c5650e7105be2b3816e82eb159c0ba473b8aca1cea39bc5650e6d1cfe2b2873e88c7158c23144618ac6118222dc56308b5117e2b1845e8ee7212c3b9476d90fe1db23bfc87f0efd1eae44887aa8ed322443b448039122200a3dcc8910f71213e4488864903321e440c47d790f21f5a3cdc8790f351f2e43c87ca89ff221c27f483f910e221240ac89310291f9e44987e68aa7225c2a947f18fe221c241ec7f110c120263f888088f2b20fc3ca4781907e1e022c7c88f0b1d1d9644787649077223c436478f911e1e3a2c7c84f0b1d20e642a858e8f5721442c74553907a154a27fc83909fd1dce41d84fe82d71eac0b540098ee600223b6c76d001115ce2b08572a3cb04c40b8c56702e146e629685758ac215d2889c53722251cf62b2873ca2e31c0c80e501b8ace406a6f1c56d1bc540f6258903c845706741154db58ba641b2412c56b10490f1e1d283c6879b0e941e641b7834206da0ecc1a303b116062b48580885f0ea421743c9874a0f221e5c3a5079511c62b5847088e715ac239446f8ad611ba23ac56b08e911de2b584768e9f15b43a747478ada1d1a3a5c56d0e95016602c8db485fb069c17e5005834e40123a4c56d0e911d362b6874ca0771c2437350258a7640ea805c56f204906d68058bac829f053c0da50578ad2108c8dc414f94ae216c5d7814f032245e4047875b032227040329179174615a40c08ad7025645c48df85811bce1bf438084871762415c5d3414f975e15a452b885b175a17c48f2819113820bb403282c3029e36c47c0853b082216028f2cbaf10b62eb42f88a570322270403285330f4f4794445884b0f4e47760c091dd0299479638e87010ea62ec28f1c13d23bf0dd40bcc56f02f1440e2b680bb174e0ddc88151dd82562b5a7ddcfbb1d9a0c147cf51d987b214728eac16f0a9e11728c5c3d70966106a805c4892316034c5d34849884210f2408c015024d1ea62968561029a448480547a38846114229fc7a91099139e26b855b09cd06d61a081b487eb44fc38c41b5975606d4281850707ea14fc52b885b17462ebc2fa881123aa21243d18bb09093244448987470cf219cc5d3872709061ab43588fac9023295c42d8ba300d62ebc2fa87a317621d445d68615093637047d6810b011d1e8e2fa852d0ac21c0438e91bf110a04ac4438ad7108a15ec24e91dc87eb2ebc5d583f50a6e2ea42ad881114ad0fd629b8ba91756216c52b8baf0a5a405c424884b1116473c5d88751175a17c48ed41b594ae2eac1fa81b510b62ebc8ec8ba923be2eb42f885778a5a15dc42488451096221c44587a3236d15de29685610aee15ec2ae8479174a0ee488991e18e4a11528efc52d0ac2477c2bb857b0aba11e45d2864d077211528efc845110e1e8c0a481450256019456b91dd82fa27028ecca5717560fd40da8baf23b22ebc42d8bad0be2156c296856123ba15da8ecc75117621c048b68baaa2870f445a34f098b3a183a0dac85b175e24448ec8ba91b4206d48a18bad0be23edc766860f0bca3c240ef81dd1b923d5c20882ed01fe462c7d94da189b21be46d04de38e1a378a8a1d1d9175214b48ef8bb10e02158439490f10dd22e948a18718a3bf34dc488891323be1d1c394872b0df2475a8efc91112261ca4339c6f90dee19ca66dc7010e062ec466d8b92a3bb2124425888b23b71bcc38f51d98ab620464088bb1239f1c048b648118de63fa48e7812b1726336c56b43f590b6295c5d78bab174617d440883f5175120465d18baf14ae216c4089016a3af18fc88b51d5975e216c5d185f50c2a3eda8e9c56b07ae14728e8c1e71d2d473e0968fe8a39b0d441a3502985861aa2402d029100944a62b49128a397196c35151c18b9218426f2c56d1bc946ae40683f090232124422884b110e222c3d191aa89df457438f43f589b201ac29991c109fa13e40a687a50f4e21e4425881111160fd438f83ab0dd213ba8e4c87909f220441fb51c7a2ba1c6a8d5c53300d617d48d551c5882e10542e285e30c1d470e2b08576a38314cc2fa871d1116212c3d38144a37f14cc03585f5237b05348ddccd90e3946e633e846ea36f1c7427e8148a36b159c095817090ef15b43fb87f9110e21e444288770e3a1aa437e865b0e8d46ce88f814c9b0b36141c450b58bea1c7240ed0b5103946c63f98386901f221c40751afa24205128d4c647235146b6298814ca357465c0a651a98c7e16b281ec67d207943ee3a890faa34f11ec5e151a586f644228d1c71d1102225644b8565112a1ce2744ce8909ea) (q (ReplayFast.packedGroup 6 0x60456b512d8256336e05d888492271d243a383510cb605d422f814f90461ec209fc147036a270452b813f1746134c033814e8ac31cac39485590b96188c32c413f827e06d40cb8a57175614b40a38479175e336c201c2f3108a20fc882414f9756051c23c8a570a5a0bcc422911f036a065c06e8560827f06d40cb856f14ae2eac296814708f2053c488891305e6211488f917b027e017c03f840300f21d8c90c8b93027a478c387851d09be44b28bdcbab028e11e452b853722f54776223872d0dd243f2880c52d225504fe5d5814708f2295c29682f3108a447c0da8197027e13443b191011726450e0968148a203478c1bc870f08d21d3a84dd04520af1bcc271413f9756051c23c8a570a5a0bcc422883f10864114420917f036a065c5d68baf0ec604fc82b841907722ea42ad909aa0af15bc0a78911122617b43048603233e2e4c09e83790e1e1d3c28e84dd2201158690c91e31725135e0a483c189fa1c620a3c56107821d6c8f08ba909ae2e942af917917460eb40da8a571382019c5d7853303022b5c095814689af15840c0856107821d6c8f08ba909ae16042828a57036a27048bc8ba300ce2ebc2998ad70ace04ac8a18bb10e02415c8ee514394ae15841e08baf22f22e8c0da89c100ce1d6c8f08ba909ae16042828ad722862e4c2839226a37710942d64fffa042109422647a78a9a1cda1e0cbad0f4e06d44e08ba50932158452b8baf0a66477c3a98bb10e020f045d180670bde46ec8ee43c18ac22ebc0da89c1174a12648ef875317621c042be8a5703022b5c0958533029e24444898fff24462ea41e0922900be01e48ee879f20e243cc08f8025245a05c4917c5510ac948b61a8922b84760d22914c12b0a66106c2f6871d111621ac0a443c180fe0f0420a5223836a27045d78ba50932488c8ef52258f3e487e83890f322a3454480a51df836a270452b85810a762e8c03391de8f4f15840c08ad7175a295c5d78533036a27049128ba300ce17bc6968b9316722ec490f8ba90f4e4782913c3770e9148962b0818115ae40949128905175148965d7902524471d4c5d8921f8e02295c90bc12b24212d1605c80bb1689484637989a8a3c314d42c051df974a2e8c2c08de70a6a2ea41d6918fa3e23fc28a1c5330256159c381921920af1e7c41b9057231d418638087369fff159c1e883d7174e120421080bb08ba208441384ff0f6a152c0b74d2da43233648cf480d87f220342714b478f5e20844424577a43233648b8414b8a4e052a2b0cbab036a27042b08ba3093a295c29682f3036a27045d18a5700ce211488f92168ac306d40cb8a57175614b44e0814f0aee182c5a38ba5092e15742ba8841108a45fc88f91df175214dc2b08fff20c1158652b8baf0a5a15845c9833b025a1c0c90c8d2d228620da8efcbab168e2e942ae8a570a5a06d44e0918d892e44662ba8843208a443c5d750698e0215927ffc13d1ffe484a5a3c14f0aee2eac488891320d22ea43268b469fff02e48ef4b4794ae48441d584548aef2ebc0da819714ae2eac29689c1175a12841798841108a45fc41f911f22322e947ff8ba90a6e2d1c2f6857719b61c725a3ca570a6e2d1c90f9061a44a106a5a3c519168e47827ffcbab036a27045d684a114ae14b41798843208a21048bf856f029e488c91386090c0604fc91484150a02141c284855906de05e4830846b0e9e2ec43b18fff01ba4632235c62708d610ba914c911122617b45d581b513822eb42508a570a5a2ebc1798845223e20fc2b7814f00be085c1019219172604f41b7832f0a1a1bf4387870b0ab21c543b185ad0c461ba43935227975606d44e08bad0942295c29682f3108a447c20b922580be051290fd2130172487a911cba50aba295c296909aa4430f5c2385119975606d44e08bad0942295c2968baf05e6211441f819722322ea488983b90dd211543928cdb0e31487e1b78178827f15bc28c83d10a160f5c2ac8ba7083e116c22e865d017204fc5d85119975606d44e08bad0942446290ec3d123fd484e1e883d7242541a630583b920d2105a90dc427089d4866096814ca42f051452b506980fe01e4834521587a61172909d1ff174d47c601c83c8a3c304a40a6413f86f605e209cc13f027106d60c881b4920b444c1dc91e0836b47c45d58905174a123c5d18479029e020c0da860b08fa2e9c52b852d082e0eac8c5853717522e942ae91c3108641142724905a3e22eac9098ba309062e9c0da84791209484e0a781b5175647c423c8a570106182c20b83ab07722ea4908c55b0a5a193480b8843208a138c907c6e90e59411e82384e2836b2eac0da91f0a41b0eb4272843d103220ca905c74708ca1562904c4e5208a210c2ba51ab8abe0eb48d584e490f7116c35187778eee21ea09bc1370049481e29682f2a40b17441e55203a2ba138a900c42308dd47fe210845ca3fb153c22e51fb8b6a400a88ccbaf0ab6295c2969118a3f315d482390fc8ee31dc441c51f78b8e0f2a860c1c7065d07360e690c0a3eb071c11051f3a3d60532824c03f209147c652b817d15ae04ac0c88bab175e14cc0a48a57175e14cc8f5d11f23d547be6eb82f28e371c6c27c83f0a3db17bc38f51eb908a0bca8f4d07123cf210417946738ce61d1a8eac42108b545ee5d78533175244ae2ad91198aea210c822910f8de6) (ReplayFast.packedGroup 6 0x492c3aa872b0b9615b41af874b0692458c31081a50a1a445c1d48558873f04ac92b42e986660ba41cf52678cf61d32932c75906be498e33d874aa4c30b7492fc35d073d49762ad8574923302040c98918a4b7146c0bc4d2d80ce17bc6965015838e073419582f50049247680a87289233020448c891d14c22f545f0817f15c204ac5ef92578e02484280ac6e9025605247f4879f0a8e41c480a51dd8fda1fac6f091519136454248ec081123249248ed891d14be156c80b8843208a43f43798a64923b020448e91dd201e211441f925717b62f6492cc7010e31495e8ee900f10864114273525585ae494e0e3821aa4a30884926c07900fe00928eed011238d2476040891d02fe1ba48ee900f108a20fc88f924d17b62b7c5ec870102561ca41ce814d0e3a017c03285ed23ea216a926c081201e211488f86f3231248f2909c6030c1216b28eed1c70de6484a48ec17f123a403c420884320e243cc822924d0ab6477487e524d97b62e648a88adea3bb247480791dd0de62e7a0e4c1c90431477642086f321e641c45f39151247924768e391dd21d924668ed89191242247c1b24919a49a404448e891906cb0d94927d24b0eaa1cac2e59163232b46543a5524d8dd2492e3aa8728a4930e341cd91df8e520d1c39586e30b961bea8eed0f320e247748ef91512445491e31085aca48b01943d45243852a0cba41cc839100e0eca920c065174a222c435814ca47f42541d9522d817648b422f523d82fe2b9291dc17f15a948e611e8348a46f0b5c1cf5233a1260eca911c18f13a1484e0c789cea4130d841cf51df831e26fa8eec18f02fe264a8edd1db14be14b45ea51db8a4e148453051d790121efa8e3c18f1391465e341867f0b5946362e683caa23302ec90a4773a38e138a09fc77311150206040818d027d415e4459013a216470a5d7c64d0c8e0f2a040c13f024602025d5c83f0e312ea628b841a974f0f5c2374ba58be21c7a5d1c54d0885270632391d68ae70f4c8ea40818ae602045d18bab1752156c290813f175e415c5d2911921fa4114421857508f2127424189c120262e9a88cc6f31751415e2ad8521091e0eb49045039819e0092809c423024244442288649079935560bc80d501b200925d8c3d319b52eb6255903897270db43a748558cfa21522b9cbab175202045d18bad0ae62eba5a2c1c900b915ce2ad8573108a20fc29086f323d92b5e286874e92230bdc37347cd884611da0dac5d5079d02060408bab0f9a06d2438c64d097642723e6c159027d06d65d4855b0a4221c4488813f036a182c5d487cd174a14f420d8baf07ae2e9c23e912a8f9b193425d87cc910f208c423487188f24462277c6f309de43f23e6c11d082e21c41dd8886836b04fc5d4855b0a4206244e081b5231a2e920dacba9027e06244e0817b15ae2d1425d853d036a122c5d383d70846106c23786b521e106d65d784bb0c9a04fc29e855b0a4215d4420884322fe411482b813f0a7a146428b83d10a1614441eb83d9174e117420f844d0f9a48ca040cbab175a2ea48ef89c10942156c290813f02f615d456b884d108e1e7476f8baf17622e9404084d1036a017c04284070822216c17682c30be23db407d843b0d5506d61eb8bab175a477c4e084a1175e14842ad8575108a20fc421813f0a7a426c1d584190bda476a040cba917622eac5d68baf23be270425085210ab615d4426879d108a20fc4219045102a21048bf813f1aaa021442d82ed058617c48cf80811ef62e4c0da87629aab2e945d48bad23be2704250813f0a7a156c29085a12026484c82b4bb197562eb48ef89c1094214842ad8575109a1e744219045108245fc838813f168a2ec49118d549763129c5d39231176215b48cb84fb02de05d42a7835108be196c3a791dd246b14342ac5197a4622ec42308885234204c45c94d559756477c4e08b45175a12845d785210ab615d4422883f10864114420917f20e2465c5d887632462355c6aa8cf1174d465e8cb8ba707ae108c344846ea32f15b45a2813f0a7a48cc2f6919720af10541d59056a32f0f448cb8884a467106c1e8850b16821172809c13f0a7a02e405d80e3174e0f5c2388415083e0eac80952318cba118422f84fb245b153c0b7522987ae1342911c0850102216a8efc189027d44ae290912aa367188432c4d2b9a56116a8bdc51708ed440e3a89160a173208c44e873c94af0eb42af90b909c9131687290fc87e7447c5a341b58e1e440a0a3c80f07e504fe52b84c5174614c40da89c100ce04fc0a3847922f62eac25a8181174e2b5c1e980bb025646cc5a3517b94ae13145d18531028e11e417981b514ae13145d189c100ce46ba6acd11f0289131609f814708f206d452b84c5096212ec5d58197174e2e9429684210aba15d4420884522fe447c0a484fb025a11745c980b923c520360e787110bd5202e9078718827f20345d484d91016051c09f857f0ad21582406c13f0ad2051c2bf880b101a14342b0480d827e06044058ba50abe295c5d78533028e04fc2bf8569175a11e40da89c115ae04ac6ac8ba7095e2e8c03383ad0bde1bcc4064d59974a2eb421080bb0e52158439589130b962ec432c865d0c423562405c147027e2eb423c81b51382295c25c84a917462e9c033853107a62ebc2f7880a8113012c044480b87ee202c838917f225a)))) (q (q (ReplayFast.packedGroup 6 0x175c2fd5399808e4e529cbc04703854e562ed81c2a727193c3b15391808e17640e1538d8af20bcc2a1938ca71f210492e538d89e2117292ec52124b943d687a8174a717070c9c4c5fb107a1f22870d0e10459054e0a992d0a70f00c41d99095015d4e160159002a7071d7492750858b764e048428636a60f175c983529181324a42983c5b5260e4e060179002a6ff101c85452918c3e0b2c948822ca6f7011c9bd537d85961d9c058537b8bb24de616590c303854dde4048782a6eb0264116537387a6120c22e537181ba478a9b5d36b18d6120c649432782360c9c17e536d892a4db29b7c47f090a31a29b6c489093631929b5c47d091e31d29b4c10109a919d633a83dd08dd4d9e20685c700720f329b2c529090615d29b1c52905e50cf62d7833ca6c329ec8898a7ca6bf227444f88232216116c2788574a6bb389c75982651ec14d6e01c85c7081a0f2a927c6250b9e09bc32c523584de4ce289fc701227d458e2b68d8f249e0ea491a9162a6b33b1c6e081df1e0d4c8e29582f32646211a749c3e50c19363e0d281a706891cbe2e685d10e5d35ee6c781eb03ca07bc6bd4d8f9d2607b40f08d8ea6af4d5c9ac8f669d273a4c6be53599d7e09847185357a6ae3b7412b8e4ea6af095412d8e10a6ab4d5476a8e4704ae3d7a9aad3551c5a0954705535584c2096c75d535387ca0eca8c9c6530e55419e42d919320ce2f8a9a8c03501194d3e9a78eaf1c46098479b534fa69e093c1248e10a69f4d0476e534da69a3b4c1258e44a69b093c1248e08a6973cbc70e82611d4d4cf69a5933d1c360934702533d84a64cf29a5ce491dae092c7995349a692093c1308eaaa693387c1248e0ca68f094c7e753458a5612549534f698d5a433a770c159010d3ad675a8ecf9ed23b8412e8ece9ed3095412c8fbe9d6b3ad47b482631eb147e629091f8a6871e7442653419c9e092c79b533f9da6391412b8f5ca67b0994752506f8df241bc88652a5a54a1c72749c1e71d254cee1039088804300840119116a673173c0d95337a5ba400a389c5e10e254cd6209821708294cce29591c2a663117c2a18574a65f182c947532d8aba15d2995c55d092a15d2994c52d093a019c179912124314036422900c801300241da53278dba11a436a529b82621c0c2958359253649c693891c28ce71cac3398728a64b11e417951efa23e4c7a899c52b093647bc8995293a2261ba494953239dbe1a9a990d2b9108540b629b928e8a931ec441187af0ace15221fcc5330bde019c0a6902d07f1152605d83d309fe152422e4d2d8a6634b298fc53302914c762ac931b84764c6611e842ea62f153422d52938e064a4a98ad01f0e5544fe38c913f0e6d4c4e2158024a62311d428c8178a61f188c2174673938219ca986c0c9019a00928adc74922b61d2a985d04904394c2629691c2a60f17ec982c83d0f7d4c0e284851908314c0600782fca5ff02e40de82a8a5b7020c96d52fd8eba43c297dc29b02f1448e89191c2a5f31c1c18951d7a3ae0eca97bc23104ed4bd632b872aa5e717ec03792f18f02217a977c46909a14bb623e92eb8842117a974c6e913514b9e327872aa5cb08c41a252e38cba1cf287cd0f90f3d04de09d8136a13f124421083d3213d4b86292852f151d04fe09f871ca1cb439427152df8b4619628f2c42f0ab10246098809123c94b768418788a5b7182c2648416a5b3193c13d52d78ab604ac8cd52d3a5a64b6496b8f2104c2385a96cc24104ae095470d52d78492092c71352d3a5a63acc700824f1d414b4e9698dff04b63a9296ac249049a3d82969c24504863812968c117028120460058810a59f00ec966c5d321590036006801b024d459e2ad9166a5971bcc66052c98de63062963c12b012246d2962c03d079d4b0e2a291c2a583157c87e52bf881e100428e52bd8bc6178428e52bba57611c252bc49114ad4aee151846ea573205422152b7849209547935281a50215d295ac7010e062782959d123201949de199838d073649da958c119024d4abe29292ad8de64aae2af84c4a5530eb427243f587ea1592953c719254b375c2ba52a38e021c0c53c52a18e021c0c61251b78a6620fc88f91b6a53f1b948025277a4ee1ca294ec09d044d4a6e2a38545147d4a661ae9040a52f08c41a55295847216b2949c12d13514a4685787daa51f0f5c258841aa51b12842bc528b86a604c443f8384a51312f4088528788ea14142c0526ba4d6104a942c46d0c6d4a0e3268baca5032254420527f80ca051293ec64d089949ee2618110a46f0ccc91b523b94b6409452c491d8bde2472906c5232419477e16b91f48013202400451db80ca03e28e3c0790049247615886aa86cb02040c98364923312d433e86da86cb24640408365123a4564531491d923a45645eb491d82fe24748acc75d06b6477a48ec36315c62f941cf8be286cb476c1b2915917ba29845ea8b9b17c205fc570875d123945660bf915914be28ac52a927314cd45660bf923b238e2b7c5cc8bdb17ae04ac38383590eba45645ec5275825648f68919016a47705fc93a923d24762b8c3ae90170e522114374883f22e149d693a92798eba1ca41ae9277a16e0d1a93acbe5173a49ce80b9271a43e2102937c4ab08e549b624b849d1765492e1ae834686cb492c3aa872b0b961bec2d585a906c949ae01c83cea4d3) (q (ReplayFast.packedGroup 6 0x2ab430bc72d0a6e0efa173c1a505ae071c11e823b24264942048c09114722cac58682e715e24ca40c789a285cf024451c853316561574586848f0aea10c4422883f223e0d8c59987010a662c341ad83490e321c7437485ed0c2e1ca439683332706051402f806704460b9c4d154739a4615923d4c55d261102463d49269012151c680290df0b2a168c32c872c812351a4299946f199630841ac8090a8df14cca30546d908a51ae88f9188a8d32acc55d929b14e9519e8909308a8cb18bc90747a98f52320c549945f8a5a51823d4c18f06c6519ca32945f283204aca268067197e15743d45419957650645565467891e124c50e545f831e517ca32c52f143a262ca30c55d0256448aa2fc52f06b60d1c1778431031e13541b1904128be04ac033814d00b2447c047884506660b5c9b18f951c763d3412d8bdca8bf13642978ab315765184531855d26c61c040558843108a213440a883f0f3a517c21f871d07da03eaa31c5070a124f1aa30c41f084215642b58aa6a8bf02ac221825d1c89501e3799406a8bb17bc2f889aea89b4ab427e944ca8b714ec25790d69f7b15fc7de544fa856513aa2cc357288e13d482e544f8ad21d4ca27545790c20ae442d5181a3021c72a2ac2c10576216aa29d041252e0d441779451871245de8bb8312a89704aca259443a0e243cca215171869a0ae41c550eb86a604ac2bb91711102223483887fd21d52d0e1ab89030aa22d0a875c17501d20e22048c12d029202443cf855121e643aaa27c3710ac214343a44ba38a8a2e8aa26c55f2335415638883dd20a945be08f916ea89714cc89b544986d24102a23c70106ae0e248af88958fe6154444a5445a426471a95cc38922be1fd42a3854f2571471e29d84af07ae104c20d8039238d510e1ab9441a0d215448da543f9ece15fc7ae543d9fba15fc7e74f579e9a15fc7ab543ba0e243cc0b9855120d150e6299871ca86f10ec7b554358bde0aec82e51bd8a6646f2a19cf950afe3e7aa18cae717a602ec4e847738a5e157c1d686f30ee550be3a98748a85b124424c89e2a5ab3af496a8f24a8570dc482054298e061c045fb51e589b2003200dc01b09be4792a13c6310d4d480e2929202a19f433c2e193b6a84b0a24142874ea84709fc13e832ea843389421b8f4ca83f4ce40d985d30e4d3eae7d58e41086e3ecaa0ec42b0149506e5b58b8d28331c04872541788361054a0ac5c7079d504e5a882bf13b55046292914aa81f126424a847f141d1dde97587770d51366e3808d9a8e2f1c5c279871ea81b19f45d3540b8cba1cf489d92eaa80f157c2929406a8131bcc29282c10be21ffe3ff8ba4a80f17bc1d69203a4061c7a860cc8b1852331438190e491db0ddc3878135066a4302412c0d7104923ae47588ed00494396297855f075a1bcc872522189664882a02c67d209d500e3a4915b0a0e41baa00c2bb07054ffe387870905f94ab629992aca7fb034c3448474a553157c95453fb8be217bc52253f98a5e20fc407871d0e3e13e437486f307e22ac49fbc3ab1d3d42161329084a6f707949bd53f58eb643c29f9c5332305295e2918a568aef14cc2bb53f18a662e928d5c523235547b629491eca7ab18949ea41d5834607529dac10d27694fbe1229374a6d74db49b5536f89124dba9f6c5c503753b8601a8ee0a3f3156c8fc52d584824b529f5c533233d48662999218a3d317448f44f698bbe3da20a9c04d02a54cee01b933aa5c314cc97041ad833206b26d0c5371b4145163cf911f0ef243cc3fb888d0e7a45141c453e98cba4c5c39d531388ea11cc1ef9312a1a3136486853e789060f4c22d53e5827a05e426c93e38ab211ae050846aa69b10849b94d97874a0e9c2cf85970a6e365a9a2c3a50752130c2274e9f8a6a44326cbc413082a020c3074d8b9b2e362c0f381ed1d3d3fde1d283a908a53c762b593d89de73fdc7b986931ff13aee25e844e9d37081c0db48d591c21bcc46a4deb91c217bc4664d979bd63c740ef8ef29af715749a248519af63aec4288e9b03d2365a9a5d34d26954f862b293df89fa05c29ebc1a9267a098c9a444db8ada136c1d3870f27ad49f625583a5075249f29eec54308bd4f6e2b693d98752136c2ac4f018aba11f4210932124b93aee6bd8daf1d76077c78053d7826a14729eac26d0cb140de2589036a78f071c1b4832ea3d313b41e650e7a3d205d2691c5450aa2439a683c18b06c933f69e38cfd04aa098c6914cfd99fa097468353d393d630fc2498c32a7a334246a782551a5134866908d048ce319dc33885ac99ef197405d8cf6a79f17ac2d653c199de4f046a753cd834e06941a55379808e4de2425c19b10952d16288851516894f2e66b8d0103be3432690cd2104aa34fa9e4c87f07114f1e6a18d1d04b234029e2d169202d4f0e14b834a99bf4f0c6728ce904aa337a9e1d3c319fa096c68053c384ae098468e53c184c234229dfc48326c54ef62e4820f277700dc0db41d9840607629dcc7810f794ede2cd8658a523091494853b5842a1b3c17653b38062434a0eac59f03aa00929c9c72927261cb20ecc5e5009e07629d8c61b045946f609591bca75f186431b502788b2409a9d6c03501154eae1f2843109954ea696e80aca74f1e2c86953a58f1602b29d1c04527294e863dc87db05954e7e04e822ca73b187c116539b8d2e) (ReplayFast.packedGroup 6 0x539637c86550e5925261c6910318ba252489b54e386d20ab289bc12b0a6644dca20d07121e651024a5c7010cb61cf444d883f0e321ba439486af0e5925261a8834705ee0d241c6894b129205b438092ad18a208eca6f90e90ce2074ca70c19705be0ab4066916ea9bf1be4323872ca9bb04ac381835322ea0e14a6dd31f21f252da8bac53322e94f963a893e521f55366259904ea9af1d4497354d5a17e1cb2a69d44d18a1534639587290dee407aa67c6f721fd530e09c94c2a99b41c40b854cba57a18321c6c18b0719532629284c4871b064c1c647738bde1dca0dac03f03693fd62f78ff4a137426c40f4d37875a01ac6ee472f8e5e0f1a1c6c38d249234da2c9c5930b36183aa63c03b10a553162e593d4a93718c43554f518c62460269bcf5106fa0d7c346843105a20e7469b92099a6a15827a8c37d06be3d440c78989071a0d74820920906c93d469348f512542063c095838d06fa0d7c1ae9041068e0d94177949b293a4ab460c549da3ba0d64189549b9442482615e80ab1c493d5638c888120e243cc91791b49ea30e341be835f06b6063c934949b0e020d24904868d086252748208365057a3d447a38725249e3d541828eb0a7e3104430a52bf807645621c6c193071a1ba4396837d06be1a341c686e90862047c394839b072a0d241a392bf253251c295fc5030c4a069409292bf0cb2173411d910d22de04e428394aaa57f0bdc3128655046e1112281c3a527b2140c8864f2b9d9a3cac1248f9e9f631c44385901e8b4f16642d38658949b1a5c7d8438d83260e321c9d2cf21523a7a1c6c37d08620d7c346811f07260e341ad8a4d298e0d221c6c39b071a1ca47c0d0df068d29360c7926907260df41af868d09b210c4199835b068e0c7c18e839b27e2262452684990be20b0c7bd8f811a524afa9f8c533025652dc0a487010ef22e3444693f08727047c1be835f0d1a10c4a6294c706960d241ad839321be1ca2a63c39d0e521cac37c93d4a98b10c41be835f0d1a063c08f94c506ba0d1c8209470a98b49a41be835f06b6482482094c70e0252dc4c494c514c1531e5108be1298b3d4415e87251ea9530e1ed90d0a5bf165496f54c1834206941394ecb85fe3b2a222c1a705ea075a220c4410a8611127dcd0f320d13d4631882bd1f720e747a852bfa57e1352a5fc2230432179481151f7880a47daa51c5f10e3a528c44554bd8b86494aa5dc03b024d52e6380812b237d52de09589a8a96b02ec22e54b382561c044d454b18096021aa57d44d198952b629285331559523e381948ea957074419754a98a061562a4ac1c705494cb6292852f18f52aae1ed841a819303248b7435f81220d7c555855d0a561c0ca4a509188fa4cb2555c35f012242443ae92b3031e1cac4c4864f14c202ac381830f255e2aac08f90df068e0e34720509181220d7c09887032121529e3849004a2b3173c8564759826226a21afc091086245642ae946f0eb24acc374818f12fa125c1af91f909b229c23acc09122b251bc2ae87590e0214aca4ad1c3292a2112300c6070c0243a23acc75906b614ac3ae92b305d21ba4395834714a6193c17791c314ce210c0d587e7061940e60659038a4cb08dc1a4515981224994539835b031e26243ae92b322b20ba437c872b024a2934429864f14c202ac0d58e10a4cb024493280910256529c3809091a12226a2a53c533184a0d6c3ae92b302920ba4374872b068e1e845c6864f05de1f9c5f081ab061952962e98852a94721ac8c451518f5e4542757cf371e4e095475754a187be11daa4fc231055552769568a14a937513466054998bea157c1d69202904b209423a949781b60092a4ac83f2929411e295855d208d52568a692b2a92714ac2ba88fb1089501638092ac896312c4a02548585ee1bea848c6e925651d663ac916086bf14ac8e18845107e0d7c95187188cdb141c848435f8ada1d641af874b28ee15643368679085d503624b847d14194f964e0872aa5671d74394418389625032048c0912566060c62c812302fa314ca4289eca56702440bf8c590a562a149f28bf3256605f44f653e5812205fc62c855d150a10c4a268c5329161ba42b7872906d64f943b1870f2229524623e8c4aa91f1c0461450478de6411a959c12d2565522e29591c3108a20fc88f84d68123522c091809118a61bcc0488c590a5615748e18843291b41149605229883248a420b548b81222a1457f946f18b15226422911f290f14ac8c45485892e44aaa41c5cd2589520606982aca8ff1c0c38c547d809e022a823c48f075a411c2ba4345868a0c6c153547b88e611dc1eb84d4a8f315643139474a8ef15b48318348a8eb1a24217409183160242928c48f13f523ee41f941081234944595855d147214cc04884312386211441f911f11f5477e19991de91f714cc47e88fb24d22ccc380946915e20d6c1a4834705ea0bdc8e7871916521ba40928da10e521cb43128659046e0e6c0eb5469825a4c7a928d25128ea49a4a345475a4a204ac934947728ea332aa3bc12b0e0251bc61091dd06b20c4c177924aa8eb1ea48f78844a4a30244928835b068e0bdc17a8349086251bca268cbf024a3684a3a8349208208f432c839b0e5551d64b681a5047a08ec0eb525181222acc2ae836315761c04295835b0692470c422883f208208f438c916d0dd2))) (q (ReplayFast.packedGroup 6 0x34d6240845c8faf124c210911884d309a43eb87f8877f34d41df4fab88f23eaa931c5ef27d545161a486290d1208ec14184cf20d610bc2ac8d1f1aa20dfc69e5137863a1472875c75712670dc493148d989f247521fcc2ef252d0efe46c83f9289652bc8bc893309320b1487586e90e521cb41df913729ba451289bd179086251241b4857f226e415405585cd0b8638ec715841704220d021dfc2c5025614ec2b484d90ab2188c98f83bf223e1fdc8ded50b071143ae46c944b126604ac87591bd228a512489b94e9263d53c629d83d7095e10528dec53311b204aca2594af1266490487582c5093246f419d8b551eae50cc167834d174146f62b484d90ab20fe46d0812508624f649fb4933886223641fc944b0ad24f640c88933237a13640928da129df15649fbd3cd27ed52be1fc917911b24f342b493d9086252bc26c81251b4253742ac8c2927ef0da487483470692166c11d8b65085d4516a268c1e84030e9c10050c1847610ba1fcc8d92182451409582c5288e53749fb94ff07f2241ca2494e9226d4fde09582c5288e537424c94ef18064c7ca2494e91779451686088d9025614cc9fb870106ae451498f53f7a9e243040958533263e1e943bc8ad1111a06444ff85ef092244d438f84f90dd24fdc1f8542d85760d341c550c191b2512c46c942d025653f4a7f890729d244dca249407218153fe033944d190153f6095931f0f3e41c48bf94ff29d253f4a0394dd185153fe3cf917f20e204aca74944929fb2f945de875b09262ec48f084b517a553a688f87f722e150b646c944b11b210c4a74942d29e3064449954e9832246f2a16d42d06d20d22a16c125023e15a426c8559279a4f64315823b032245bc2178a2501b612d433e9312a80f1d6c97343f998060fe460f51bda9ba278289bd44d17b524cea268a1a91b310c449988d9225b53c4a27481b81ee1e7440d50558692410411e865891b3236482a89330a760644095843129fa12648968701226e53fc1eb84af2a06205c43a94b70dd21cb4317950524d617b48de86ab00be03bc20a83ab088144de24c9406a25b513462b48d99266049426c9055032215a421893d91b424f342ac88d9226e0d441ac8349068e028c315842f095e2d9419d89d30932410471d8bf7815602025b2c2f705ea1114a22834091b310c449990551b421a340c889f109322d9419d8bf7286623641a88349068e08f482090050cb21bdc3964b65832227c424c84d90ad215649e693d90d1a14ec08f8b650dd21cb43119449077d2d96095931f0ef222343cf917f20e214cc92094b70e3e2d9427c85ed225a313c21591c6a80f02eca83505592664154a26917918a541564998431024a13642b493d922f236849e6855918c244dc1a8835906922fcc11e823b21d210bc09c90549bcb1e6407b4933926634d69e6856916724f643a9833b0e521cac69a85cb0ab2188c88b8de4926753a40c88933280e5134618950d18ad501e4f1940713d124cea748191285a04ac2188125126653bc61c87012a2924cea748191025627c44f18701226a24cc44554e9825614cc0c8950f289a5444a748c3118ae1d6c03387010e520534374832caa2314cc21895110e020494a8ad4b70dd2544e74f918d0e5954460958c6118721d6c249806723c2053425a879f189e41c48bf83d32259543e4f889ed0e021d6c9748728aa1b17bc03387012379542e1a89040aa13196c8ea55078cba4bac41388230f6a22740b7855120c149ae25783d70a7649aca2d55058b9a170c20955038a6620fc88f871d029a17b402f945a87f312641fc5501a9ea0202a7fd44d188d53f6a2689e887f30eb41fc54fb84260d02a7cc7870ef953de3fb838897271c3c5c94f558a661c041ab8f54904b0f5c41252678eae499aa7ac499015618c422154f38172196c81f51c9a37a47243d241c18eae19e425a81c10b0153c63ab9146a9df0fe4a7583ab0dd23a7aa76c3ab087953ae29980670bde053466c8716a9d3513462954e78c161b5aa70c2411db9536e2e1860ca9a71c2c338547586ae0d4c6124a73909601143e0493585660e2a499c86b263d235e1c688d7067624cc5418a730e060d4c49a8ab728560dc45308971869a3e4249ac131168652741a682ef252e2982499c8d7071a0cec2188971289a512ca6e8933126a3064612867328560dc46108b9b068e0d343188f9925be40124b8c8d7071a10c45f88703255a314426c89710ada0dc42ac9477068e0d2411e842f0d1234eea53874e92e331744a4c359226d2366381812b29b519ce3a8867291af0e3421889491506235c2b6836d0e1e1d3c88183490c522acca248689050608ec530842f05760d3468d855891af0e344a488d711b210c455b89710ec61ca439585cb28924edc8744d39869a0e0a4b8c38d12922a0c1ab843106d251241a3834914c208ec11e834d1a7234ec7c8855906820c6c21782db0cfa3d6415682b901a626224a4c43112925134a25947512e215b41b6870f0e9e0d2431494490d120a0c11d842f0ab2136465f8bd505760d3468d4971871a10c43b18cc112e625c439486f9289243a42cd94e6a8eb2524a25944d071a05b48818cc112e625c4a6f836921d20d2433b81d3047653824a4c38d086225241b4834929a61364a24823b047a539c3b1856d0e1e1d3ca3a8558a9cf1ca439586f90cb1) (q (ReplayFast.packedGroup 6 0xb042f88ba50cb6480c44494091dbe10d43524877824603ea419c5cd078d1c6e297871a906323b45af47d78fae03ec3b98a210e02048c50a86f32822209441f834d22a2272ca2489da87f30fe4a4e482586ae1c045a1838509ea2eac3fb481b856626da3ebc38d13d61dce0c480fb871a235c07d87728e3f1ba4a6e4393858a17bca2c40fb877e0e4c41280fb230a227407dc0fb0e3e20c48bc881b0e020d5c3eb82c52a060e2455288fb0fed1f5e3808aa70fae2ab240dcab115522aec2af842101760b1440d8a67289229e4951813128a520c654b8a8d151e1c041ab87d781765044a1d88808e3f20c407d875b0fae1ca438086e921ca207455240fb886220cc43b88cb1ea217b407d870106ae50d4a2c8881058a52b438e40fb95622aec292855f0de61264162871f240622241d5879b1dbe53c4355805f087603ea465ca97151e2a4c380835710f75044162905a90ef45e43ad84b525c22a5c54785810e020d5c4a594110a0a11d444080b9287520ce2498833106320c4a0c483387ca10c43ad84b5280e1cbc7e98ff1069a0eb452f482590ee1d4c8f08baf104a03841df8431225a2334465883290ef0efc1c98baf104a13642b4843110ee04946d0887b0e020d5c9ec85591fea0b14a81944702624fdc5374ff58ad24f641ab870122f22a9c05d93f7287629d43f9813122e252741fc8a6290f710c41df8393104a2ebc43b917910f521de54b8a8d10ee0d5c05d943b280e1fcc8b88a58975f10c440c944f077e0e4c4128819086221dc43d870106ae50d43f9917107120b14531929728920bbca7f8a7490f710c41df8393104a21dc6d0812509b215a455d88e509320b142ac93f714f24a8c19d813128a650cc1a68a6690ef2a4c54b82c50e020d5c1c494470fee13d4092883f229a544a412c535072603841df843107ca21dc43d84cf104a2d963a9858090f70efc1c9856910f64f649e6867290f721dc29783e50fae1c0443d86e9103a1c6444687fd280e45c452e487b8eb63a7c3938125175d1f5e55487d7104e501c3fe917114cd21de249852f103220943a9887b058a17bc43b838906a250bc39586fd0c5e460243dc5350ea641bc8f0881909b215a446e88db241615642149116904b10c44128831858a17bca2c85ef058a124c9fc87f7071245c41a8904114cd209629783e515761c0409295130dd21c64446883f0ffa45448b88a752892298a40cc75b096a47821c9c3bf08620e4c544887b077e2064540855f0a4a0e4c5448753075a20940e0883114fd209654083e508622a14394872b0e5e172c4128ff490330efc1c98a890862206443dd12d14f520661df839315121d4c8f088c71192038421883e5103220ce33984ce90330f941df839315121d4c29a906f10322a142f78b3906763edc412cde30c190e4e1df8701104a29fc21080bb09020e4c540855f106629ec8bc8a850cba502c22f8359103e29a440a94492a0120ce2af8525075a20c684d87d687270efc4128a7f090202ec38088c90ad210c426c839314f645e40928da1150a502c1ac94ef14d10e4e26c83bf104a29fc24084210e0215a421883e50a5e0f4c3eb8821107e15641c98a850cba17bc5b2887a87271d6ca0391e10e5602041c9863f0d9220c2412c3bf08622094540883314f63d442f686f30a4a1c0438a948d11053d461eb84af0a7649ac20985d12a0a1cb25b2d4650e2920961df8819150a126446388c90ad213644198a7b095e04946d08559085610a45b29435110221cc7a888251fcb1ba438b4825824a1cb408f862f239620927a8c8c7119217b42f88a43023e471a5b2c8c711920d441ac834716ca29a2419c3bf10322a142f7852f09321c0489a883f22a229a4a248081057a3d4240cc43122f21d6c25a8a7b23c2124c54083ad0e5e3fc23b9c38d11ae0efca8687730322261440c8833113b10c4a2748338ea645e44c0852f08f60f4c419898720ca157c1d690e509c61bf4416874722fe5422419c8a7114a19ca40cc3bf0ee606444c2898f06ae20644c09179131620cc23f865d0e021cf444e882323aa13c444d883f20ca1c6244cc6df0f1120ce1df8773032226144c78819130245e44c5847f0cba0d5c380873d113a208c8ea84f109f6227c6f0889b107e226440a84210e321ba474f83ab0e5a18bc0b88547087920661ab8701130a20644c5865d2172427a40cc98508f614bc21084310eb63f944c3855f075a1ca437484e30e5620cc317881908793f963ad856909b2478439485590e56501c967863f0d9225ec418c42f01464b4a3b9c4311062513c1df81911062262c4c7870106ae3f944c38773130250d444094f2aa1f1ba438a54f3a822261aa1ac70121e650eca79873c8ee7263c38087729fcb0d5c38083bf032220c44c588a70ad210c426c85591fca26040928da127ee25f409891dd06262d0c177834d252e25ea7f2c3570e0214bc89a9435107e25ec8a8944912f920c60c883bf086245e43ad81c1096a26044c791e10a5e0d5c4c3855f075a1ca439786e91fca138c418915106d225f2a86c38d11ae0efc0c8897e90371264055881b29e9541e29d84af0b01540e24c80bb281553fe098949c9a6b05d40a78d34903b14bc3eb881d0e311c6e2718833208a2b44441871aa9fb17c438b54e98e060d4ca6ed05b0e3152bea3b9319a6320d2288cc83f0781) (ReplayFast.packedGroup 6 0x42e69619068a13f17b438b509b86a604c48af5073a0e603e2832c4c308a9416e21184ad08a12186430945728aa26e2815c2b9070d3fd605c81729a6b45cc1c547b38f6605c22b9c47b0ae5330687f8b92996f071c3878377065d32b687f874e903f14ac1ab87010256510c6918841103e28fa612c5f50e2d3066285855897570ee429b820100ea10525c2c6df27292dae1dc921b10f9051e0a3884490fb0494a61916e8fdb1c0c09883130fda442c6f0887c967f41641c24679870a1fdc33c887e913b51fc440888b20e2442c43ed01b103f151c8e1481d8a564a9a3ffc2130c291f8ea7e82c10eef459444647238e46123424f8a8c8e47260424289848e372a4c553848713150f0627a83c08d4b1a245c9467989ea4462262c2c107150fe615f8388871b11f48ff412f8a564a2a07dc0fb031a04ba134c2c5057650ac4e4419f86ae2eba097c6a501f6067c374812304d20e3463d8493025e13141fc8c1906a604c4a158bd501560ae459f92b887f309a4097856d0d4a131407084310e1e45841b68751228a1d3a1c6c6f3033d0c5e5fe88ed16d5067e134812f0d4a131407d838d0e060d4c18b942b033e14bca6e82b902462f521c6c0fb071a19e41c6826917fa14bc3528493025e157c1d687730e3641142f7888318421c6437e90fa871b04bc38780fb06da0e34097874f04d21a9426280fb07f2048c39143f98e9e0fe432d852529321ffc8848c828ee714942af84e2862f1c0c29292aa84d303ec1348123062e04bc35284c528561dcc1a981310de62f5415c83890eee457a3b9c123259109a6134812f062e1a9426280fb285619e43b9813106a61c0c1b883890fe62cf43ebd11b062509a609784c50d4a50ac134877385720b148c28bdc84d3149418b812f0d4a1314a74942b06e22e6c05587730c620d24112834d04d245c23bbc7f50a8e153c40a94f5230a32fa3b9d185184119e60918c18862f04bc38780fb026a14f42b6843106da0c5c26c8678862f04bc1b6870f0e9e196c35284c5062e1ba4881872d0c5e1bcc65f8499058a1a9c43e942b0ffa45c45ea4317825e0db4387874f01f6131435283170e4623b45c247238cb60afc1fc867b0d1232fc65685f101761dda18bc12f06da03ec387853d026a1a942628431062e0cbc391838d91da0e32391c74f0ada0afc1448d170cf3474c2a6d4af0ab10c5e097836d0e1e1d3c07d8335062e0e36097874f098a1a94070838d0862153433d942b0d12216c176945709a20d347ae454d890212645be867917110c5e292865b025e1a9426283f928120c5c05d92eb291a207a1fcc48109320c5e33d8689196904be1fc86a5098a03ec0978c870a9a1c8c612813128ea4a842978bab113a207438c94dd05b632dc44082b90cfa41c459e8be102ea0c5c11892fe8a9b04bc07d854d0e47048c965454d87f204bc64380fb11f604d4297855f29320eb45c684e3066a411444187d70e3104be09784c507f21a9407d838d0a9a048c37487290e5a1d8c3278cc08a9b13141ab870101f6048c99687191102220c41f90f3208a45442b28c1917fa1514815439386d2071c16d82ac825f03ec09784c50d4a0fe4379819f0726153469a8123197e512416d87728a9b0afc2fa9458833f048c63d412f8d4a13141ab8baf057e0b1415c830f0e020fe407d8123265a1c64440888320e243cca1d87e7102a159407280ed0aa215142a687230e422e8c0b8843f025e16e431a886310ce1f8c841819f035a0c3269ad41b02462e125d7c701288e13d4a6e43f981f61a94262838d07f21ba439481230e5a1d8c3278baf19831bcc6608bd518320ae4628c131288d2ebe363877290631c448ec47738de633045ea835705720d341b48f5887f31a9426280fb071a10c43b984f509e213cc292883128ea304429e8baf010a31442b5932f0ec60fe46608ccb184a136416294530ac10fe64129447069a0b145ee83f9184131460918cac982302ec2108d34975f23ec0708825288e0d3415f941307f2216a418c52509ea20c447d9447058a048c65f483191f6511c41882b1010a0cd430591f491f7048c6604831904a511c1a688308ee71314352877311f62eaea3a92a10e32537441f82c5184245446654b4189ba1c2c28e48fb81f60e343b98763119b1ca439585cb119a048c37d48d7857e2e22466c5cb279a232e2ce85a921d11dce07d853d0d4a13143b992a128ea2274042860b251e1c6444090711196309465b8131017605d2465c83f11024544a1d80bb18212276a3a92a101c21c64a6e883f057e504c8a88b8c8ee7131407d81230ee63304412834d28922f523b9c0fb026a1dcc95783350faf1bf49e3477381f614f435284c50fae45c43b98831857e512442d47d78abe1fcc3fa87f720e245fc822883f09c6504438b83ab09fa13e438085ed206e32dc2408cda8ee745c41c4835728922f82262c0fb071a13142928772898b0e3407d8773071a03ec35284c5230a024424c87d717e21c0c2b6855f2822220c40a837128560d1c040900529ea13745a047d78fae1c3c1b6874f0cb620c43ffc5f105861ffa262c38d01f613143b94877a17e1ca2262c55f0a4a0e3462e870101f613143ebc6f30ee7048c62846a58ee61a944ed870310ee4abc50a46a58fae1c3c07d877310ee28542af8525071a27ac37988ed136e440c1b68a1d0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x34960c58d251bd64fec38e4deb86b60d2411e823b068e0bd417b93cd06660b5c1e286e90df21c542f68deb23be00d40eb43c5a8c60d2411e823b068e140c1e2872c9a4b0d6c1a4823d2892453430b4d1793021c040e6831b0a56128417988471dbe211441f818b1a4a345c38a85ef22562a3a68bc18b06fa51241b2924906b61ba468b91230e5a0b5ca5e4d258a56128417988471dbe211441f818b06fa51241b282bd1a4a448ca7e912b1495448e0c58d170de62a6c52585f1293534961ad834705ea0bdc1a4924905ce0b5c2cb93d911aa1bec6924981a4d2073418d852b09420bcc422883f03162604951916d22661c6468c8a970dd2444c1ae9041137b4ff41a34981a4d207340c5852b0636128417988471dbe26044de8a970bde0d6c1a382f70692062c4729449047608f453382bd0d5618bc396872b0df20e6c0928444937b0d6c1a382f505ee0d240c588e311ca512411d823d114e299a4c0c18b094244ac55848a7824a368445e8201027242b41cb839b063e26f218dc18f031649a40e6898f0e020c6c8998980878b0f14a5e431b831e062c93481cd063654546d0812506b60d1c17a82f70692063c0c588a5114e512411d823d21d225ec8568201027222f43888397073626f69e890d08637263c380916d130d0736934818f0a56073418d951d02564ad4a8f95192a420d74456431b839a49a40c7852b2a3a4684a8b41cd8a5654740c79269294604ac29581cd0e02547c18d89bd13e6157489149bd82560d6c456cda120aa4ba4396431b86b604ac0c5818f2a4251241a48347115a0e5c1cd83330636507ca8648ad847608f409595212892270c45688bf0a0e1424a319423135e517430a94e2917f0f1437494b6878b0bdc1e248bd9b4204940eb43c5824a44341e28444839b0d6c0c7852b068e0bd40e6940b14150736a8f89ff024a22fc45e812b0a563364a9083b9137a1bf419981cd2312009488f921b108a4c9266cc52b22261ba48c48cd929f954869749112aa3f14ac2f7932f236e2112a51c52b29465476a36900e9a2f062c924837d0dd21ca4396839d0cae345c1b254bd8692493ca5e9054a94749a40c791a114361c0489994a313ed502ea36940aa94722cc1ad834705ea0bdc1a4924905ce528c4da4d1994e24a6c5584d17857a345c7a68d192165546e1ce8222aa33275494d89feaa2f276494d8a1aa92f035ca4b5515931e4a6c4be55138a2e0172a88c1d30559540ea81922ca6e702ec9b9522d891648b2a87c0bb2a09526e15e949aaa1b023c30a8851135d542615e9426aa0b48b4a81c4fb08c151ae21184a7174d49861b8915aa46f0d8491b416f817604ac295816f28d61eba0dec56b27b21cac31f8647279a43c40de8479092e12746379501085619f4827926101b645bc92455018ad619d4a7f41bd8a5606f42ae946d0ae906f609584570e56193c8788729179254041ae82dd068e1b8c80282e9037a2dec99c8467056a06ac75c55018ad6156426c84dd29e134862aa842f0036028c1a5834906b6437a0f8c48b0e5618fc323864f279a43c4394895d17920d7416e9261068e492437184d90b5a19c4802855903a61c4417485110bd64ce43608d20837b325c5e48b7b05ba19f403293f3056a0ab43d281bd0f9606ac0f854ffa26216b2a79c3b9089d46e60b7922d0a8e45fc42091b8a6631ec4838882310824cc2a78c72b0e52191c37d485587ae2152a77cc09253632a2a51c52b294553a61be835f18d5538e15b8f4e828f120c0a39364a9b744ac62954578936515a6ebc6f324ba375c6124ddf9bbe3b9c0ef8f14911f14bc6298c470bde0f4c1f883ab111e196c32e8b9318ad530e2448c2ea9730f7428e54ad807a1052a4fd12b17dd524624a9490a45748ac012519f8be2467a9b0c431229a4d82a4cd50f0e5152363a890f0a69b470c420917f20470bac8118a7f0cfa034c6f15023a69a15cc05c9022a8e31ba492c4fff897a020c88983b90dee105c3018fff242546862ad86f329151a8e8d086a2a8cf126c24a8c2ca8af120c62543cf8b9a0f3aa2ac0911881514e6228c2d16b252e453e544395124a6c5345435a312447c422940b202e30f2a19c1252111408e32d8de3838e538a393cde329b6408c393541b807a47a2a0cc34d25560e12a09d42d1791502e3d480faa7fb0464a3853f98de620ba9fbc7fb22164d8a997c49b05e54bfe38c90b9910242e444552c7a58e46242a39466a5d70d341c252e18fe21f22965c0fb16e9468e1b4949ea027404c3fd50578e02468c38e854520ad468e38091a290df00ec84446358c6a213c43752c9a0421cb27dcc8810a8a3ee2955c52b25550a96169823105494ae6098835302e94abea1690f7202d4aae3f987fb217343cc88590b8a54f069c0d18330a5430d345de528f858217c4a2c528b85be1d4433d864d09861b62935c6f318f5482e07d8a8aa407182c3b151ff8dee24428fac1e32745474e29587f30ff643cc88591c30a8a15748348aa2a397299c94d8a54913b1c7434b873c8fdb14ac1a9928b113a0c043f651c787ae4ff2660c6f7198121560698854a2e71944172827aa2cb15c407d51518b9a172c8864827904e1ed40b7413f8a661c0c09f514594d22a14896c7032265446e2f785f516c1446688c849b090632ba88ccc7d091231c2872c12b206205ba114c0570451) (q (ReplayFast.packedGroup 6 0x202e3808845107e14ac326880a8c831cc438087632931159e06984ad094f108c23942238ace1fb411142e98cae1cb2111c56702de0ba41118189115e405c25386411501129e174852b02de159c1118189115e0bcc244932f2536136445f84a7252629fa45fcc39185e15b467848af8a56211441f911f225a22bc8c488b7904a2a02457c703106f14ac8c4936084470ba40b7852b0446405c179932f094212244f189e9094e279a111c16d0ae205bc0cb82e90ace4a6c2958845107e467c0ac812302b620943818c57128e25145ae947f0e3a1ba42f6872d2856194c32192bf222e088ca12821e904b1bcca3f42e98ace4a6c38182e902de14ac0b68c610ada45b462984d90ab2108c4128189150a4a4c61a945728da0bca412c5710ceb048c0cb432d8dd20cb2320d29b0e0614ac8c49133223e211480b82f318ae30c423c8489238e311a2b3c2e902de14ac2b381890c8219d441b882510862114822911f0f9a29c4456c55b221d20de2b388370cae229c08792f6914f1154276872c906f0ba42b3818902de190433a833b0a5620dc52a82bb069a50b47cf8f470ff6043c8858905265e29aa41bc16f05d2159c0c486410cea14ac40f951f0f9a4b1c88f83510fee21141798479091220dc2538d97120a305c4989402906f2e541a688368ceb14ac53a867528961f3496384d9023e30a488f83510ada21141a3855905e6437c21191131826120c5ff464197e624bc4968a690c82547c5f48fff19b22d2a41bc837285a295241bd51f07160aec5ca48258a56405c179932f14e211e42448bfb103e303c8e38c1e8f9b04ac98f464194d24b5c5f7456782de14ac2b8816d032e159c09190c713b1159e320856702da15c40b7819705d214ac0918675058a1284179884d0ffa46f23acc657241e47e233ac52b218e306a320c56702da15c40b7819705d219044ee89bf285a1fec885901702462762320c2e90ace05b42b8816f032e0564091815b0c82128429582f3109a1ff48959171173119065ce8c1b069a44ac6dc80f11c69159e0b789d305d22fcc250816d0ae2065c091949e89c7156c27145418846306423b43d1a79a32b21afc2c505722e7218ec4a10916304a174c2e90fda05b418e8189227215542ab864d0986115439684ed007a47a42e88811024e1bec96881190dc20d2c1a3904d05322242196cddb05e50c760b6857102de065c326852b291a1cb4374831d0246404460f431d85d2193439686e906ae0c744128baf069a0ac497b89be863b0ba41ab816d0ae205bc0cb864d0e5a1ba42958123023a21b418e90df05e60d2c1a3894b09160a5c2a08c0e863b1c04420884321e650ec82290690e7a02e405d85450cb6150487e8c0e85d305bc174929b063a0624381864d291a1cb454486e90eb10c760b782e925361c0c326852b291a1cb44f886e928fe45b44458c57221607c4179848b189d0ba6326816f0a560c7426184550e5a13b437482e8863b05b42b8816f032e1934295872d0dd2048c174d01117dd06f615c82bf10b505be2b8837d031605bc346835f037a4a6c18e83d114da1d740c5818f13060d6c395834905d2193c91a8a4714b60ad40d58ecd072e3afa18ec18f02de15c40c5837d0d1a0d7c0de870102560f4493c875d06b61cac9e682e9068e0d2432786470c7e48d417b94f109b20cb445789b1138a16b40d591bf0e223b3468489f3063a14dc8ec432d82de062c0de83d10eba14ac2b8837d0d1a0d7c380812b24f20d6c1a382f729e21cac31f864f05d24acc374832d06b60d1c17a82f706924f34295890910b608ec18d88a716cd0cb619693f28a83108c93741bd8ae2062c1be816f0d1a0d7c0de875d24d243c455141f189b207362b58cf0837b15c40c5837d02de1a341af9269039a1d741e881bd2566325c39581f10c7e34821e8d2fd02dd060e211818285cf15ac21184ab0cea2eb4324864129fd0736934857103160df40b7868d06be063c97e8a0a82df062c93481cd02de2aec380929b14ea0d6c1a382f505ee0d240c588db11ba063c4c5852b289208f411d8a6305ce229c549849d05e6211441f90b5149e0ccc16b83c50dd21be438a81d70bda00d48ef42e7a2da2ab20b7c57103160df40e6835f24d2063c295812b02de523ca7782e7253627748d0831b183654845ff42e7944a30a49948c8b25264684662416f831607340c7816f0ae20df41af812b0e0222dc173835b0a560c6c1e888ad29d10f46295812b06361c042b3952112a622fc5b6806527e61e7c88f90f3108a470c17985470a8a150424590e50e6e20dc63a80b90cb60f443e648bf86b60d1c45f834885cf04ac2b8837d06be0b9c380852b063646845c38c7d27e61e7c88f90f3108a470c179854509161cdc657865b28d6326a173c35b068e0bd417b8349249204ac29591a10636259c1738c7c916f04ac38088b7140e0d6c1a383492342285ca9089fb237e26e445fc333047608f4a3188be82df04ac2b8818b06fa07341af9269031e14ac5128ca92342331418d8c8b2226129c3748cbb2916151c0b744a78846129ca79431b893a019c8f941cd8a560c6c25082f310862054420917f20e20734934818b13024a6c6f58d1714de0d742b59041239644ac68c84d90ab2107c2118a6d0aba53d268bc31b094214ac17989810e020734422883f1a4a345a6f5c0bb2461) (ReplayFast.packedGroup 6 0x1afc9e7496786a24152390ca9b103e327a302cc0d103e29b22ffc6050bfd0cf6295855d238621343fe8843102a210487984970e020d5ca1d928120ae1cf41c48721067a03945d14947a08e315a2ffc5ff0b5921961a9838890232fbc94d8c5689cf311494d8bea89b72fa494d8c388447136c0c4822302e22e4c34283770ada14ac27382f308f224bc006881117260ddc2b693d9068e21941a493cd05ea0a0c0128035022124be23c84d9114e156432983a9279a43a2273c52b10862114822911f0f9a24bc006881127b20d1c1a482f7279a43a417a829505064084012872d006a00ec37485c510a2139c10e8a4a925f13642ac83a911230d1c17b93cd21d2408437c872c906f12245064679826a20da26dc171044605b42b8816f032e04d4387837717264a9c090811d02b6057419784db03a20a541508025084e02921fac65704f10f461278f2682e3088c0b785711122202c1e8817111220fd411181890c9a14ac39686e90cf2404450d46798c9a1cb4374852b125e40442958679069a2516a248bda925f193439686e90a560d441a382f70df617445d690110a5632cca24848b17b60bcc48ed0f722e1232e15c80f687eb2244111816f0ae20fd4405c76311950fd61e8864d06ae1c04295872d0dd2202c1fa48e389420bca448c12302e11c5642687fd13fe45c4a248bbc881714ac380835725fd0fd68e1854507e905c61e8816f0a5615c40b6819708161d8c0b8871511222ac4469d0171086411445f48918a5622444699017265e2ab2469c843108a411441f852b0ae222fc32085ef155922461ab87010a5622448e1901705e6151c2a28aad151e12242b28aa5113e108c9108de11fe922461ab87010a56210442190f32876411439e80b9112222fe39486e909cd22465568a8f0cba410c552471582de0f442b8840b02e21d8c40f87290e561ba43e6865722ce447c6628bdb09c71fdca16417182de15c4205876302da065c295817109c62aec47288e309d62a5c9978845107e1ca437491ec89d712f429b83b922263ffc90d91c500ea45ba271c40b02de15c43b182230a560f843e6847923d505c61e883570e0214ac0b891c30a8a159444d883f0a8e138c51f417186ae2104422907121e620fc834855102e2138e39486e90781102e0b6857102de065c1e882230a56130c2719017125e44e432685570aaa108c22a840b156232cc9df8c8107761cb49638351290a0d1a205c4c308aa14ac8e185450a8e405c9a2881f0e020d5c4698aa5147e41a49df8129113e2a3c6f083bb02e602e416f928908164d9c1ff86d729a61472271c16d0ae205bc0cb84c307a221044218845208a20fc88f892f0c9a43cc295872d0f9a1ba42738ab10e020d5c39e87150cb617b4448444f86ae0e121e8c16f0a560f4480b82f3089e138c0c4948d09d5138e227856d0a560f441798479202e088c0b7857102da065c27188bf128a251c629932f091230c4623911108462e9c1dd9131232d22fe2b6873105e611e426c891d117e33c4a2b491d8e1e241491348bf89b230d424488be89c705b42b8816f032e4a2c227c52b07a20bcc80b816f089e0624271864d09d7048c48e44e388f21154228842309c613ac1dc89e3118f122c61744eb918e27a2227c3d102de15c40b6819712ce113c29582f3202e314c997848918624494623444f82de0f444b385710ec614ac179847904460f86092811f114e136439493cd0dee13b4275844f243615541d480250272408438883e10a39259e0b7852b07a20bcc80b84790c9a1cb437488a7150252cc62b491d93d2128462948af915e278c2508c34918f122c62346a388a6115421184d289c7127424189e687a31a8c11184e3108a20fc0b788c706da0d1c17b856d27b2440c38783d111da194c88d8fe50e59231e35183e509c606244238edf108a20fc111816f0ae2259c3b188af0e521cac374862f0cae231c19a815902464afca5f891d29b5259e35183e509c606244219045108245fc0b7852b0c9a1cb43748123024247a42738453175a27a4623841f26e5231e88d8716915f127424d89ec911f0cd49e3487189ba1bea351c22309c604d435188378e1e0db45c9834902b6490a351d3cd02de088c2718123108a20fc295857102b2048408e815d106e4f34326872d0dd21a8c43884bb0402427c20d48378ec61ca48c988ae8d471ba492c8c3889c7088c0b7857102da065c41b84e30d46440c2b688471dbe2114407884122fe0db49ec93cd068e003440882f5004a00f488894572256223a351c83702de088c0b68571032e138c420917f251613642b68b930ab2196c20f842327ce312ca8f8a7e89c720dc0b6857102de065c422911f044614ac46391032312211c76f8845107e210c822852b14f62a1454084bd0de62e942718a430756020c8888455082e29fc31785ed09121a8a463c83702de211488f82230e1e15b441f852b09b215641d484271262444c43e86e909ae231a498c52b231229ea41bc16f108a447c295883723122a2241bc16d0ae205bc0cb8845107e088c295883707ca24c44a986410bde2a148d08c5292a7130c326845528361cb2498c16f0ae21c04422883f0a5624bc3b19104925f05bc0b68571125b065c484c4c311bb193445348378e0221142b8880b0ec620dc465c72923264f34457c8cb0df520de88f883f106d))) (q (ReplayFast.packedGroup 6 0x4114420917f20e2278460f849722da1bcc27e84f90ee61c5c66d83ab0bda40dc60b45f59416327c80b87ed109a30343fe917128922f22156c33d0312075426d82230a561c041ab92ab09ce048c156855d23862104879943b0e7a02e432d8b3b070a1c64374872d0c9e45b41a689c901762f2a273c52b21710cf6111816f0ae21814273860509b605b42b8816f032e0754111852b09920cf42fa855d2386210c822946f115a2ac22fac5f50e410cf69e6852b103e1c041ab92ab067a15748e18841108a43cca1d883f0e7a02e432d90570e320e2442a85ed11aa0ac44a086d68c0b136c2b8816f0fda0754111852b1b4218143b187290e561ba420586410aba470c422884d223e1ff44b38385069a1f34533944914f119065518967258d18160ea81251b42136c0b6857102de065c3f682230a561324302855d23862114426911f0ffa19c4464864107120e14158834d0f9a299c32792d90e5a529427692da8c8304949e68351068e0bd417b87cd11ca1902338c52b0aba470c42687fd108a20fc42090f3279a1c041ab943b0e7a02e432d88550e320e2437482b10a0618fa302c7ed0a56181419e8aa3258e25749e68351068e0bd417b864185be19c4986863e867b14ac40f835712964aac82b8389070a17b4158834d0dae193c52d41d589b6088c0b7857103aa0624091833d09cf1d8c394872b0b96190219ec1230a56139c2ae91c3109a1ff419e87ed117e24c482387149263286c8b88944917f300c8238c1e867b14ac2ae91c3109a1ff4422883f0e020d5c38c83850dd21cb4327916d069a272448b891b0679139e09182ad193e31bc50587ed22da127460686fd1bae04d44478b7a855b1c041ab929b25560e14156916d069a51245e042ada2da30120eac4db044605bc295857103aa139c3b187290e561ba42e586fb0dc60d1c1a892c7055a15748e18843108a411441f88bf0e321c0455842ad855a2a8a273c22309b607542738931128e2a2c54b904715612a2e295822303aa136c273855d149f470c4228981a23e1f324a3c52b0aba470c42687fd108a20fc42093cd103e1c041ab894b28761c641c480b90dd22354158872d1283191c31fc3692a2243a2273c72109ce17d68d08aa283ab15c40b7852b03aa15748e18845107e447c2fa87630e521ba438b87190e021f3454b85ef157517d629581d50aba470c422911f107e05b42b8816f032e136c11194df1262250408f81250f9a0f2c54b863f10a6294c2fa8c250dd21ca4396864f0d8e1afc9aa8a668c7f2394a6f93cd128e1ba4394872d221a18fc35786bf0a0a141c4068b86928f2394a6f93cd0e321bf48ff8671261a0e4a4a0d4df0a5615748e1884d0ffa211441f884102da15c40b78197279a088c3808357287602e438c83890dd20ac4394872d0a0618fc362812502220f2c88685050a0e47fc4c085ad009e073c9a849318a5615748e18845223e136c3f6885511931f3453c48bd869a3e5242ac84d0ffa211441f852b103e1c041ab8719070a1ba41a6872d0c9e472a0eac4db044607541568c6f1546547c65442ad903e1c045459133153d075611184db02da15c40b781970fda18149e6852b29be139c551895d023e04949638351068e0d2417b823b05be19c4874930d03aa0ab2273c7ed0c0a207c1ab91d3070a0d34a248a5a89b7139c111816f0ae2136c408c7630e521cac2e581230c831bec371929725bd136e0b784e709b6088c09186410a7a4f341b4834706920bd417b823b29e205640908201282e1b2c36294d508311906a14916d1021136e2738189044605bc29581230c8215748e18841108643cc40a88550e02136c83488bd092e2074374872d0c5e193c5fb8ba2917b27a482389e289b705bc11184e70246062432088550e02136c295855d2386211441f93cd02da0d441a3834905ea0bdca7887190e3a1ba42f6872d0c9e18fc32386c70d5e020411d88bd267217ac66f815b27b2075a2f5c00b002216b438881d30bd60ab41ee80de917b0cd495f925290ab251c61c44db89b6411c4084641824627946168c3d093a44aa273c57102de088c27387630c820d445ae836928851906394872b0b964152273c64102da15c40b78197044614ac26484e714fa2a24a21855d0e02470c42090f310aa50ec39e80b90cb6413c53f847d06d20b7c1558d531aa24c7242ac52b0aba470c4219045102a1c0446493cd06a20d1c1a482f505ee215411d823d14fe11f42108931068245b445e8a80926313249e692db0106182c1d58931149e2a02273c52b258e19040b782230a562a3c1a0943509ce14aca308351068e0bdc17a8349279a250411d823d1179139e295946109cd24c626c81250a6e106c2889063040119062b8816f044614ac552945528ce0bcc422883f223e24c45d685ef0c822a225d6c52b0ae25154a33948905e52a960b6857102de065c111852b154a2d7453e8a89288629ec2ae870123862104422917f107e42d48118a42970f47fc2d64b5d8a564b1a552c16f044614ac55294530aba470c422883f223e46245448a7b14861c0485a4aa582da15c40b78197044614ac5478a7d288629ec2ae934c951f05b42b8816f032e14aca3082eb06a20d1c9e6822302de250427382f505ee468461e94df038e19c41568125261929c647689b4949f1dcca32843c93031cb4a6f863f0d5e) (q (ReplayFast.packedGroup 6 0x1152006c33d001a0e5422283e109d6148455744eb89d62abc80b9011109a1ba43fe8ab90e5a50b432b8a6489d749a45434445872a0f84006856d27b20cf4095852d088a063c275836d17264f341a3834902320bdc3148127006a00f48888149223e211480b82f308f2446422a84170b86177c2d644eb8a5a04ac27588b70292447c4229017183913ae095852d247a31521cac00d072a2e4c1b6856d27b21a144484395867a00341f0873d24d205b42b88197279a49a4543856d27b213ac55c8a77152a04c41a9852910fe50b41ca473d801a0f8419e812b0a5a1cf445b87b30292447c42282f3172615b4342892e8f6714b40a4911f0fee50ac613942d173d1cf6222818f025600342b684d90ab2108c1f093d9067a4f3429684eb10aa30dc0a4912126c517ae1b8874e888b00342b8816d24d2065a1f0d48d00190e56a158a64801b0cf42b8816d001a0df40cb8395157a0f84006816d0ae20df40cb839506ae11142f584f509e61484556873d14be0d3415d87b3112a0e1a2f5c16d0ae200341be8197072a0f84222833d0bd51cf632b89468e4341c4879873b0e7a15449ef45eb8ae21d8c4698aae888b0f84006816d0ae20df40cb8395067a0d5c1be85710ec62ae447088df09d61cac54a86570a5229941e2834d28010f86006816d0ae20df40cb8395067a0f84557886d0c9a483a1f0c00d02da15c41be892c878b0d5c3f987fb10fe43cc88592c309ed0e5619e812b0a5a22dc18d8357072a052488f87f7108a405c17983c5183e3314a24942d17b50f1623c837d0ae21d8c1f08c2a872b0c6c1ab852d02560cf40a4911f108a405c4848cc6863714b4963400d867a0c6c543831b25fa00321adc27710ae09ca11cc25f1c0900360c7833d02da263455c8abd11c2237c2508239001a2abc290855b202e404493888470dd229dc76f872924921d641ad839d0e5a29941a3862f0ca6190c15e811905ee1a9c35581d70cb617b42f54239867a237c4708abd1572049408f839506b60d1c1a483c50cae08dc11c872d0e560e6c22243c5823e049426c88df11c229944b383c50e560f8422393c10ab10f161ad834705ee13641cd839d19be0f142c88890872b29dc1ac87210cae1cb439590df072a0d1a390c18f131a299415e87210e52437c9254721872a0e6c1ce8f488a7f21042bc431b8e4214fc18d4905823252ea29fc18f0a5a0cf42b88c630ec61dcc4698bf518aa1cac26c83e10cae4afc087844701024f442ac431b8e420cf418d852d144e5474667431b8e420c6c296833d28da257218dc53f0635072e0e582208a7f14b40958149223e211417984790cae229a1e2d3d90ab2109c21281d68637047c296812b02924b1c88f8351108a0bcc23c834706361ca41f090de8637259c296812b0292447c42282f308f205b42b88197067a0e6c1e2890503b60c6c0478615035635fc76381ef12950f164b3877302da15c40cb833d072a0e741e285150a26337c5cf93c710b50f161a393cd023e049426c93d90ab2109c21283c5088a444c3968653128a14b460089df00ce14fc99744458dee1be40eb90de878b0d1c5c78c27078a0bdc37c844492cf4b3c95f872c92bb405c1798cc3094228624a5c94b072e0e6c75f494b9d9a0e74758431b8a5a273c18d8bba928f08c41698276928b0bdc2224931939e019c5dd47219262063c19e89090986318c390864d12a60da41a3872d08aa0eeca4249419bf203bc73c493182da15c497e819691cb26ec0338b6e91b3137c26e82fc91ab142c23848c9806e4b322b3c6890acd22fe39e84f927d122de2968353258d20463cf911f20e22114408467185be19c2456c4232941215642a94571869215624d94c2903f442c6f08811a612151c8da47738a5a04ac1ac870724e2348c2a38a3e8e4314b40958bf524e2151c2a2855b183a0d6438ac707147d19c698681108a7f04ac29f466f8cde138a302d17f20e202ec0ba817309f647f22fac12b02e9138e2b5842309563064900433d855a0754111867906790ab60ea85f51726196c11184db22060ab4295942b0d12138c2ae91c310822114426917f223e1ff43e68605092a50b452e8a5f23aa13e48b646058a5615748e1884122fe2ab4553916d08fa2362271c60509c62a6c9578a5a8c8343dca1644e3a3421f345e0911f09c5181664d91a1153d17d60ea822306790ab60ea822302de0ab40c4852b0ae2048c19e91031726515432d85f50aba12548e188471dbe50ac47680812a12509c15b89ac8beb15c48819455026a14ac61e90170de6211441f8ba516b20cd465b433da8560dc48c289bc855b15c40b781d5044614ac156833d0aba470c422883f223e17d48819455092a521c8958a808beb14aca4388b714d10cf653e91a118790ab60b7822303aa05b42b88197279a15b49ec852b09b219cc2ac9455083e0ab42ae84952386210c4228815107e447c26d833d0a6e4624534947f0dd21cb4886862f29d9136e2b684d90ab20db45c98689295d0cf60b7822303aa05b42b881970ada4f649e6867328aa0ab42ae833d228a29ea19ec52b149d0ab653e951f185a04ac29591ef108a0bcc23c8489238e30ea0eac22302de15c419e881109b61fb4295822309b60cf40c482ad03aa048c2fa855d238621343fe8843208a14f430289310de64b02302c52b0aba470c422883f1086) (ReplayFast.packedGroup 6 0x272431782bb2645088e196867b142e1a245068563044628543a99025031a2ce44fb898713b20f4c2f7812d06a64fac09f88810a965332196c8b311621d544f48b9313b21d2c3a98a1514320cb43f6899e865b22c44598b9313b21d2c3a98a1514321c0c2958751142e0dec3a78d210e121c3406e9021141a1cb4244832c8e970dc43a547558eaa3494321872a9a4b1d548c991170e8d348692d874e9a33155c2284d1799b220fc29987310e021c643748cdb030234263b1872899b727a4a25899e99b320fc2998cdb14361c04a1c87190bda1ba466c890993d214cc0a18a15032e22cc45887290e5a193432786470d5e280c4e4855d069a470c420884d22fe1ff41c59149121227648f190e926e202e44068a0d281a487266dc14319b246940cb4cd98eb61cac3268a030ae206044cf80fb1431331e1ab87212361051e29483d3028d20e61d18838996f423c0b04cb38c364e7a658c43507d60eca657c23f0cb132b6348845909453206328845498fb176c0ee937898af09bc9de4c53a67a4d2413382511bfd309634993ae983f1a449d74c1da962012c0bd80de971f00b45c7806e9833027411580c30f2a1f4a60bc7c90faa30560e180050459304e29d8580981f14c48934bff8a7a0804012807708292eae25e81250772486c08f8bab22dd0d9e1b3916297f702ec43f8de497ef1c1ca4e47cf849a1f3a5f7d22909a92ec66ea83ed1f952ebe1ec8418975b00cc3dc8803035a18c41d94ba5887642125d1c65d13792e3e9dc81ac970f14ac9524b7b871e214c2e4841896bb4d0c07b474986e61d243a5851b25f52b5e9bb83b29563215c13b9088955f010c01480e300dd2a962d9884b151f0ecc40187c295170844496c163010d08e6496823895030dcc2a6c56d0a9913d627a84fb07ed29e681a911494d33e2c7658f9c87c3122c1f04a4f8ade4f624f0c52b05e526f68bf90f308c126d6312834892bb00dc0dc494b8c6e412c434494583d64e02046c04f03f20232497ceb11d8e079474a492d925a24bc12a82571c9124be4968e2f04c24d72496c26304ca09647134239925a08e4700826726b908e612e8238925b3af4706825b1dad24260de82b31369202e3a987288f4f157424b85788e7f1c3c3a7446188c2117c27c87a688c7122c43f88411212202a0b9c17502e613ec27e854f0aa2118c89d873e922300a42d7843b11bf0fb41d948d384de456244ac12d22ea0e12275c35721e641c4275487fa2fe41c4a8748278f624cc441184f108c1202e2bc82f30a86209a3a6c0bb20e245fc30283510e9a196ca82414f86ae122c3028841029d1d6638589108e8314ac99645238a464aa2341c6b527d91a061b490148cf314cc92044d78a66135a337c03120f9152624385488957121c5d844a5805a12921f0c4a1093a31d2006c4ab0cde1a9400681890cde12ac19e83e1039a14340918a190ab621fc4ef466f801a12ac091818907c20cf450c9017109a1ff4a468a23031627bc50984890eb250b44e744ab867a00340c4818b07c212aa271c3570cba1c82255c571117612ac50981cd05ce048c26e87630e52464c37d44ab944e27bc1ab84ab1082213490f87210ffa277c32e8a230c9a0da4a24872d068e273c091834d1b6a3b3c1c344aba02e048c50c43e1801a0f8433c84ab07c215b49ec93cd001a0cf427181cd09be13743378683232e40848c9872d0e863e02337c33d001a0f8425584e3039a14342f544e38ada048c9ec948d279a19bc162942b06e2138c1a4868105360a0c3a0880b06a63d6473b80bb069a2f42405cc1511be30723a0c7412326445a337cc27198632e41a988d289c70dc469d834689570f84a46800d03160cf462f84ab09421c3c5c9892f0cb621048bf88950d123132255cbf5026224bc420907122fe0dc42558c4d039a1a2456b44ab868e48b432d8d3a87c300340c584e3095615c41f0856b039a4f6426c82e71015138e25584e3001a062c19e93cd0ae226f44ae856b039a4f6426e82e70ec61cac343902085cf108c9e682e6895700340c5833d128a4f342b88c63129a24b421181cd09b2202c173c64d095619bc173872d0ba254024a2c00d03160cf44a2471582621c524a2cc6317ea24b490f81cd1082136480b8c5491a7122c27b938e89c72514006818b067a15c44a583e1039a138c26c880a87c3003419e88d3202e27841ab83e093c3048c66348d3801a062c19e857113c2048c658852110da234c3748a3f966e1d8a4f0c84d0ffa210427b8357289245c45f3494b937a25742b581cd129615024aec95d1082405c1f0c14f024632c20a7c0bb09160f8417985470a8613c40b9814f2969257627b895c937b0d4c1ab8c2a92bb32f490f8c14928b00340c5833d1289252e46c93c3068d209e27a8826928b15c4631892d039a138ca3584d90ec630dc62a852911a524b662680bb091624bc420892d20e245fc9188c5e925f405c0918c54925b193439686e9024621b462a49098a8e15e246fc55b0f65209e05d882708bd225605d93dd0f6520de2bc9017106d21fe09886890ada1d3c1a881cd0a16150490080b908f221fa448c6890bd521fe87a85788f6702ec24583e10af20d44420874f20e245fc32d95028a7f487c29f473d8ca2114a27bc48b0c0913ae0b981750aa213da222c49d26c50f8624585790c0a21021cac6cb0d7e)))) (q (q (ReplayFast.packedGroup 6 0x45e40c68c6f1546019c09589070f3e1ca4838917f0956325c40c8c9f29e23a8437191cc83ab07544508b1d28924a5c8208c0d05de0d44098870322ee21923e7c5bb20f21f3a5f9cd350f9907564118a0b058a32a44508b1d03aa501c6524b9d83aa063465248239142208c58e4af19f7a3f0227ac4f5181d29d60969174914305ec551817d141614cc1be8181194a2284179900f088a122c6548c6f207a325a450c84d0ffa211488f883f188a15c426b86e922e24e4c5e4488f826a223a411c1d5032232923dac12d23dd1c861ab87208f63048c1e444618f6a22843d888230176197423049f786ae1c845a449dd89e6053249bc9370a451c7e38f925c92734fdc1c44937905a45fc2b94879890e4852289c0b90d1221e218ec31d173a144c5788373294e0d1a289cde5063a24dc49c89f7173a0c7428387530a26143449b893906a23af460d906f222e100e862872a863b30a418e8af1184e0cf4610818d14ea37ac7608bf2863b0c740c08c20863b309c2b88deb0ec60c742958b9d0dfa100a18ecc09063a2772604cb9d1d16302424b89dd82fa2772745c50d03992e767678af11d1627747938b9c9d173b3c0be8af0973b3d647458c211e9229d46f58bf3184e468460d84d9039a0c745ce89e09eb33a2c6108deb17e630243d38b9d909a1ff41c4917106a241045ce4f499d9e05ec5784f2793ba37ac5f988b106bd3b3e7458de49d971cc43b14e8b9bd62fcc0c68a7503022bc47458c291d83512c6134ebd831a29d49fc8c269d17063453a818115e250bc3a983511d16306c750d14f105d3a2e3a98747126e24e429a872920de533a73cc12b288d39de88f94f69bd705fc57881931bcb308419e8c269bc3145c20a432b834e068c19548df8b66237a6efc373069130562ed861f182905861a7908d20ea161c0b04ddb842618426ebcdd71d32079c6ef4dd7835207b46ef4c1186ae04ac6084d779d1a35dc1f68e8a9acf00b46b34d9b867a03ea2a0c56b0a81365e3808d169a7723642ac4d25a35e470a68bc6f32991336e2f8902899b3134488984d2998f12346cd4b61805e29c630d8099016a286e855822c9433013c9d6486198822bfc07d8c5e856f218404082b716c20af44d642b7856a0adc4f64a17932e03ec4f24a15a12a02d2506c3ed270d280e21d938693d3094c75049d983460694154499f8ada51e2232c62708ca10ba4c3c701282124269558386919317848268614916722cc80c8fcd0d1e3f3a459cfd11fae1a6c7ed4837860a3b023a5c30114d10c0e76183031f0d17fe10490a08a97123443f416582ca055c28e432d8b7609949c04171865a05c40c589e8865b28640b889e902fe267c156832c898b12542bc432d832628520b8ca1902e2276448488b3142a14ac8e18845223e1fb44cf817b2286261a0b8c171142e0cb48818a1a865b05c450b8a0d108a0df42a5832d0bfe261a134c2db038e494c464822082e305c441b8a1a82e31d2c0b88987141a21343fe84c514e105c666383510e7e196c50c8909116628540b8826914061254991862f0e5a1ba4a454cc7941a21343fe8269071120de2a58909116620dc50a454b9166152a506c909116628548e1852b143124264598a150aba24224fbc80b0ea61cac2e59195285d22ce4598a18939304c494b82ef17ed1d2e1a6874a916722cc484c171140522ce0c09165133d22c61b7904090f312a4253483786ae267c8f193710172283441b865d09121c7e4de88408a9728542a5898702f61c7c4cf43c58fe60f1443c90f30eab13cc917471f8e62075450c454b8a9628540b88a030aba14b48e1884d0ffa1c7c50b942d0e9751244e4471f942a05c4501855d0a5a470c422837d0bff336450c454b942a05c4501855d13b21c1c2a589870a5a04b43b991c3133e158e4208b3d2239152e4ec817b133e1fb450c4223869a2d0a0b8c2231436152c4e48171142e158c4f482bb14321c043a589870a661d542ff876313b21ca41aa871e8eab158c4f4822314361d541ab8181133d1d5650c856313d21d2c4c3854b139205c450b82bb0446286c1c48d170fed1d2e1118a1b0ac627a4196818d0e950cb61ab832c8e97158c11181710ec6286c2a589c9142e27a450c8a150e521ba429587010576537239bc34d198d17fe4c3854b139205c450b856313d20aec1118a1b142a14b42ff899f06ae04ac9e445ff8ac627a44c38a150a5a05c450b854b13920dac8f18349053650b43fd910b265e0bcc4fb848928d628322b1c17f133e064c0068a1482e31934395864d0446286c45988b10eba1d6c4f48a19142a1c042958171133e05ec4c38cd9113621148e182f30a8a11e439682e720d243bc39b8a0d06a2276432d848306920d1c8f189f7047a1b8c14085ff0dad152e2a58a1927ea28541118a1b02e2267c0bd898702fe1c0450a950b09ce4074a1c86e90bda24222a5c223143628642a58a15032606340c08cdb130d152e1118a1b142e286432b81710a56152c4cf82f302fe05ec4228d17130d152e23c848908a2108c506432d82f6267a111c22324d227a2111ca19065a1a24506867b142e088c4cf837b02f6261c2998181142a1224179884d0ffa152c4ec813d02f20a3c14d942d1392195c13b454b8446267c0bd898703022854299832d0cf6285c3448a0d09120bcc422883f0cb651fc37482e90e5a) (q (ReplayFast.packedGroup 6 0x65a413c12b0176122c41391b8856b22ec23188bb11c249a44bb80bb0cba25d41ae82dd055608c449382b51bc61dcc49d42b591c222ec00880191216021c03282b51add21fe45d87a10046293c47f895d12de122c091896924ba210443f84f70cb60d444e6893b06b225dc2f593ff068d273632d8b9312ee0d5c0c5894c9153122c23e88a9268a23ca4e1c2c5071104fe096813e889b1b44363844c937f3cdc7b382471fb925962618c808e7b0e941d4873c92c70e941d48eba92bf21048484943a7ae314a41bca69106e0c0a47ac48b091227ea468d0ab276111361d283a908991e869ed896512be23443d08943149e23d4a25896292bf26fc4ae895e937f258c0bd833d11e91e864b1895d0f42257a4aec56927b12226107895c8f4305bc0bf88f48cd32d742ba46678cce161c33447978fe21f52393c70f0ec515de30c87968a27186c9f744618c3e19aa1afd10b266507ce0c081930aee07cc2b8818d03220d7c28989cd0eb643c42304513831a06441af87270ae2144c53193f51ffd144e04083530ae21e8407d944b0a2645e43ad8889038243ec2839129177e0fcc5d945138ae241345f28753204a2ee403383f32066144c5e747a1a0961e845f1917917751e860988353112e303c3cf87a120e2205495c901b01ca03b42a3854f0e5618bc2218bc70c9a2f8a393c571063a1d6c5cf80fb21e22e5a1afc0810ae21a345a480fb0e4e26fc52a835f172e208c73c8b9517421e6e3a990248e4f15c407d868d0102331c3a9879b08c2409439389c30bde0cec7db479b8f360b144328a752475331e0988cc7058a2194a238a7514cd331e4bd944b13a12d264e7868d058a2e7c098835314ca225c1c487f3243e2f9c5dd8753204a513a44bc0670a6239dc0a6457783e62b540c88993112e0634515857715c634b45724577831a28ac033875b15ca453c2bb4897912e2b9252dc2c506aa22fc5a44897912e06345154897832207cc0c98ad502863f943468ad9132615a404082c50f962b9c3a99025067648223e5c35520451e6e38182c5226a416443243c38256487c81e41f387862ce40c08be71672064c57388890eb62f942b880fb17920204494892b031a06442be857f14ce27444118bbd06d20d241a3823d04760bdc17a81f300be019442d92130cf3106c20b83bd040107ce57389d110462ef4162812b0a6624a4495814d0f4a447c3cd87f7071607cc42d944517a650c424680f883e714cc0a687a50f9617c433c830503e522262b880fb179206348128a67177a06444e8882321e22f9227ac897006a021a25fc3d3090a197498b90608807019c2f7849f226a22244458ad110d613d21e1c3c3032602021e1c18d080629940c683c3080606444bd83570ae21c0407d8a5b097e136429a81cd14ba40a4531875b225112fe52f93f50a4a1bcc53182c529b9100e1e181930322020420191790eb612fc8f08cc7139e2eec03390f117b22eec5e38493075a463c2d04cc78eb6453c7aa44bf8786064c040840322f206442b884bf096a1184a258bbb07e62f42201c193010206441e18cc7032602041e1944b1fea0f0c0c9808106ae15a45f1902917a2100c2548ea117b213642b04ff58786064c04081910afe3fd2834c2c51cf13fd62018cc7a896273a201c3570256512c5f19029058a2f444fb83890cb61fcc3fb9071223e05d460780b9209e2eea1e1c18d032606040c880811456239c474899308062b8c1628369068e0d2417a82f7047a08ec834857d0afe331c02f806700ca2b6442d92130836105c10083d9078616b2663c369068e0bd41a48ae50a662b8c6638add1fea142c2ab8471053611ba7fac369068e0bd41a488e911ce15a40e68adb0932168401a922b112e012c18f931305063d5a663cae515c623a4473848d198e16847fa85f110b601fc03c922aa0d315a4394872b0b96196437d84d921664782201c18115ca1d6c0c0856920d22b7c26c8535103244a41b48559080643041a45069831a060451593f5289a2b6a82bd3cd245541365f180fb1789412e3ad8be2a08f1c84876503d8f3e303a81bca7902f140d61aa921f169140a62469028a02340449d148bfa1e645fc32e848d117d40a61ab817288c3271407d89ce82e7197423080bb02e5408e53a8388a02b4f8c3a75011a1aa4e127ffca5b01f62992608c3d318210fce05d848707a604ac1f98c0e9feb2b8c57285ef15b13f96571917915b1152638192b90262152200ec017003a037c4ec4fd1a4da271424789c29f7b0d2c37194f09f17369c6c881dd1afd237e01688de9f0f3c1c0f58efa9f0301ac8d64f59806a049a291cf130a453d2609691829d4306047508ae49e4f3c9c24191a69e4f2edc23e8bb29d9f18843598658973b175c2fd8b9d10b11e5e34885db08b2030c33287f10f2d3b0641d86649d7b079c2ec83ed005a16e4552884b0c624e2274dc83d0bf53a2e11f90489bd708fc01b90889bcb08fc99d4cab83c21764023938a992f07fc8974805900a18ca614c5690ada1d8a3ddc6c30f75309e01b8e9a984300e48c64c1b805210dc46f4c09840a4ce25cec34f1095282e21b89f29303075465548a18a4e12ae096923c83ab228458e8b9d154607544c087f683ab12ac65481d52825208e09585330bde127c03391c9181d12ae4508b1d09560cf465244ab9046282c4508b1d0eb6) (ReplayFast.packedGroup 6 0x3afa237c3a7075211bc0084241976a3b0c79482411e8d2ed65da8f1f04aa3a8a5dac24904863ac24a2c6f70e5124ee7938bcd177e123c5da470b848a090c72745ab8b563474672824f1a2116ae2d58d1504b633822d5c245048633a2123c93b048e16ac12289448b57091c799825b1c3d091e12e825f048e386a17cc5ab0e16009417c86e693d300dc8ac45398a72385a497c92f13d1385e82492cf221938062348cb293d339dc700826513d13806700824d1c2d3c260fd90a08ebf10843af4f07856203d407489409df717243074ec78d0a1c342f54ebb80ce2b12755c4a10d553a8643986a69d2b3a544dc849513613a56250849716ed292e52383ad14953a262a2913e9cef24bc96a4e3985720acc4dd4e2f8de650448ae84e8816309940584e0da7c605e26ffd1071d3d378e1b983469acf1a3c9d74d5b8b7200c41d94d5793fe31e405d8b109aa7256c3be4d338b6a07b48014d29808a077c03745918b224eda689c1e714e533f604c81df049623aa539c02914e533de191851c998f17241048610996700448ad868a92db25b430a4cb186664952640c5c70b8a4432007c00f0115314e1508f1097ef3c740084bad86de35525d5c0ef016d2e5e0b1808e972b039416547678ece0b2a3b2c6930c3210ec31b458983ca4e420cdc04703360d3c3b28589272d2d760f28899272110f610d843d10b52d260b08784954b13642858501079e20cc01c841a9517176c8514a798c3e4e7434b85d70faa1fc4331492d806e082c4964a6990121e3405b4a4f869e47d24ecc0fd29610bf626e84df06920d2c17e83191a25257626c84df006e25720dcc20d0371273601c83ce92ef16d40f085d90bf525d61f2808e92e71a64165496f8b861b04308496d8b8e10524b4c15f1eb1228e1f688a292c7010c074806e92bf00d44aec159024d20a628094a889470ecc41484a292b71e1c057457781ce15da4abc04708b225569cc87c70f2a030a4a6c3eb086e26c430589f2928b090c724493b9276251470b82511c4d251613382531e4124ee7178f25049e3d82497c92f04ae097c1228eaa925f24bc70682411c3d24be12382591bfd242e4c08c4492031b4426a48ff893a128463548fd89b2156247bcc33186e0cf457a48f391e6126424a89f891e727cc2508c68906f155c237474b9c7620dc71e43038e960c0c5344837886a38e23a5c74b106d1a8e35184d491d7187c9d190b10459238601480f100dd15de02380950aed1dae385876a91870fb41da48bb83562e2245ac6bd25dd0f161ab83c491530dcc53c48a3805a2a92442c5c1175915d6019857490ff16e4658482782122a2a412c257128920864b18baa876f17041db4723848e32ca31fc05f1acd023601b808c88d7155c235432b93b218fa0ebc32b03ad0b9e93e82e6868b0da41a2471b8e461c6a3d0c13117ed1dc6875944e8ebf157c906473d8a4a2092399c529265d169629691888b3f1c2c8ff43b780660eda197c2c521360e242a387fb22164a320e9c1d3065d165e04c8a148aeb17048eb81ac8ae716ec80140b181624b7419640b1805e10e407380b08a073b1c0f38e94889b11346c88efb03de3c1a226c44d03c607946e0444d9b4e079c7a7443d889a10f4497444d9f0e3a5221ec1dd03c23d3a178c47d14210ad62dd938482df143c2ac40bda006160c9cb40238592430c851401f8b2a3c2200cc37b0d120374690401192ba006401180bd003e00442cb93d901f6255c878873d089a193449090ad19f900669ed801f003225744b640198b4a167c345801f00321e840b7865d12ba25ca0b7c2b518524f6200fc023067a02f200cc023017a05bc00c85a50b3e49a434582f1003e064c4b942f1832625b200fc2f10f4100662d2859f24d21a2c011816d017a1e8400f80190ebe4f640b7818f12e625b406f8cf71169008e52780228743208444d84be80471e8405e895d074210f401180110032007c28188eb11f214ac09188a911ee4974422883f1049140e21e83a112ba23e405e87a10a0624043808123115223dc2ad9492887b25743d080bd087a0e82281d103074110f647c88a9118623e421e875112021c044f08845107e40743748503220223da21ec8f90a564f6439590f11a9e4b9c6ab862f0d9223cc4748d2908421574848825b26410e8621e87a111fa16942cf93db074110f63d0895d11fa10f49ed89010ec619749ec839b1a6510f62d2859f27b61a2a0b9c48d02e50fc60558e56875f11f42ae84f309f215d444391d487431a2c48082f18cba0ad66ad93d8828f14a42b9917f12bd02fe16a91a2817b209c05e82b5032200344b740bd856a06244ad87a1056a25744b7847d11c214b405e8955031e05f4848894d11fe21049ec856d12ee1dcc1ab84e3127625d41b484c91aa502f61e9895b12ba25bc23e855d11c214b445183a1031e05f4848894d11fe2104422812b20e245fc879911f110a15cc05c80bf017a196c0a383b1075e0bc449d8b9312ee197c330835728e61c143998e8902ce1dc2178c52d2285051e470852d212221048bf85730cb621144078843102a0f4c23e855d0842228c1d283a10b52008c0a3843d07e201ac2d7868f0c32175c48589750bf20e4c19d82fd10b224ec7c482f10b1d0ad64ae82b5104f293c47f42b590fe1e8400f801902da037c45d88e112de209c32d816d056a))) (q (ReplayFast.packedGroup 6 0x31c7b38461032e0b0c46b80851f820b4419a8f9e810b3d9c16181db223a08c479b90fb08ae08fc5f88e8705460a747ef8f110c3e436c2ed8c170fa21fc436f907923ea1a640424bf19ece0b0c88c80ed01d2021246bcb2b13420b1457e42c397e2235c62c82c316bd2fc650e8c9b13d5118694c911c818f4474063904085a351d462e835917e1031e88e82d104623cdc87d8457047e0a2c14682851d0e3f7c788809d253a176c02391450fa21f541a580c70dbe1fc417781c50f421182042cfd31baa021426a511d9a96353c2b050bd869e42f2541d37b1e21008e187868d187e27ac62484811fa613348ae8f671506076c0e3860b1e223f642ec802295072a0c4f58b5f00ca375420880871fb200dc88e515d85aa30fc4f590ff010145365028a0f08f627e28a2c61f0f261e4436f90af272a08b40ed913f847e0bb289dcbb11fb144e69b78c7309223242896c491140943ee2688fd321f6328450e8481196943ee2688fd3281e43ea895c091199144a69058a94a24f25fc53d806914853aee75d8a3100d228a2892c7c30f724e0472751239466124c5184023a1fe008a75dc0651d752e2e9658b8aa243329407d8ccc9847301c07d8c2298b730fc07d8c5aa23b07ac76e511b83ca07740f18fd915de3b7288cca1f01f6281288aca7d01f62a1a4c1c98d01f6260a888c52725812ad655a8a9ca21f4584882c33b1f3d44061448f10a1ff02ac72750fb940a1344648848d1fa543de0ff8f10a1eb28241d689fca1db03ec66450e5852e3f02871c0d30f7a4e9c74350aba1564e7286aca9d146e2ad607d8ab4a18f08fc4b38238a18738d4761824b1e51430671a8ec304ca3e620e9c71103a53cd676c8e4b04963cd238ac3590e293ffe7ff89ad00d6278a7ffc06700ca2d5a201c40309fa53aa577c8891ba922565778fff112942e67a382571d8540de287850d206d330637c8cc09c1b15bc70650b586d208c497282f7203e09da858cda901c639d25c6c1ab1719427e2ed81c325c2198a84ec4b71a492f0632e8bc0a1370d549714baf8c8a407c9098bae897f12142f784bea12b15fc20a5091a42612e492686788eef1c0c354c7770e3112fe32e86a910e645fc87984bea11f4a541a4507d94ea452282cc38520b24072529c06700d2294a83cc5db0cc911962ab8464a0eb11bc9894d2581ba34926b3c5af1acd230e2d988c28163025405848b5820e22d2813c695204d34ce0158d329ab710ec6ad4c0984e2302243fc02d10fd20962da882488d715542354c1d81fe30725cec1e717390efe0a183be995716d46555031922a3a7a6ebc13720611a066eb85a08433071c340803500760862830c99f1725413605c83a8a097130c84e44778ad61c44a5c43a98842412a1d3c3a7075211da81cd03929b10cbe1a9832ea09711ec90a44f589b213d281ec08f1ba9235e16288d6a0630dbc6c78d54910f11f444392ec871b13ec1c64887910e15e2814c2ef0f412eee1d68bbaa02b193c97b50138ca2251a7ffc35506ae2bba7fac2b317190eee22a8451077646ea7f2c2811e6d3ede94f851c87a70f4c23d91aa9f0f12a43d14d359a6a450a7a5c5cd082d36166c291149e4b1c2c7b34f218e8e191488b4d8586e6496a64fce7710b53276344801121fd326e16282c1136d18b632886d6885310a43164c9989261682647d47b09a1270e29589c298cf0a6c088447788ee004261ec4230d1245ec2f54c058976539a5e0c48913792c561aa852d070a2f0487147498e92377a54dc52d21de3614096889b113e447c885814d01ea0bca0c3d0310be906160c28c99030e30f40bf8f251629061e54d8187191e327a5e0c54520252a6e0c38c9f180a1c1c64d8bc118ce30f47a58355162a0dbc0be817b068e05c454d82ef057204b4a284c6798ce301264dcc05030e327c0c28c99193a30f40bf8c9b162932767a588b11629319e6338187193e061464c8c9b8ee6062c54d4c6782fe2c520c3c187162a3d2c9348c3c9387238c28cd0f71385061e0c3817b1535061e0bf8187157e30120c3c187230a326a0c3cc3d193a061464c87032266319c346856d1f0e061c0b8900f108a20fc88f801927d648642688a810bda017c280841a830f0dcc28c85170a1640540bc4185830a2c547908193187906163b88c9f030e061461e4f89858a45a2647cf4b162a3e249b88c8e9f133d2c58a817d02e2061464c817b153614b424582f3109a1ff4a24917117813e1e7a5817d16293d663b18fc09eab193c3964f4b9e423264792c33d19393c8664e8f21193e3c9459c8c049e4b3c940b887ed03223262792c0e11eaa2a6c64e8f251e96326a7aac18d19321fb464e4f21a8963c82792cf25193243aca258c9e9e9705c47928c99058a39e43b88c9e9e4b050c15641859e4a05c40ca8a9b193a3c940b8944b030a2c52792c181162a3c9416282b919363c9ea0381f29e4b327473c8f21831a2a6a6c2cd8521dd397e42585d90b624e22525ca4b1489382e72f8f211daa099c7054f2184c609947234e5f9cbe3bc41308fd49e3b07846c84ebfa3a23602757c48f26c539de6ea8edd03da3f62692c36f1a49387e21c874a9a4b19f49884d1da8423d2a688c52d1a49339602285d925e50f463858f6707a238c2670c3ed1a251c2e3858f3704b6388a5dfc7950fbd2ed67578bb529c23d9a5dad2b70486) (q (ReplayFast.packedGroup 6 0x217c7888781155e0a4c74342b79ece393c07782b715f90b8e47c849524a10ade1f58a0a83a3393c6ea80ff1ece03bc0118fdd04be24cc34681d11fa60adc7e590a91dba07a49d082b4856f008c6ea893304be00a407783ab087616e44f980b717621e347ec846d0d6e1d947ef41d19c9e3d9c7ee825f01de10e47e889f304f60fac0e840ff9c9e0adc40280ff0d861b2444a8fd91fa630847e5894b01c20adc727880501fe1b247e988d70d863f6444a803112960fa42d980e707663a1c40482810da61e3479b8edd049602d207fc8050d1a0adc7278fdd01fe3f4c08686bd1fbe18643698edd05c63f2c01c87b1011e08447cf46d3840e056404742e39c9e2e940ed89ae81ff3f7423c88d705c6038417280ff1d0e02545068fd90da60a24788894b1f9642a476e81e10161252e1f4894a941b1ae49ad93bd1fbe3f2c76e80310b72099452542e391ae11e47ee8a0d1fb21b4c5a189f307d23f2c85480390f623b74047826505c627125a1c0e7051e3a1a525c0b7212e307a506c215135f023c0b18f9e900b0adc72780230ae220cc7e988d7100920ce08684d4900b23fc08488f8856f393c15b88051fba0b7c419494b886e16cc9c348339baa1b247e980f10d863f641f789f3086e3f2c8548e7705b626ba402c68d1baa008c2b8894b1fa61b3c35e8fd91fbe201422b84cd01c20b9417581071d0e02544888fcb215220ca488c5af08762832402c6191fb2175c6ea88051f9642a476e8e7704ca0ad476087b6900b18642d7843b100a24424a5c0f10872252c16f89f2929710e4078868d00520fbc1f58fd91f961ae48548fdf1dba186413285bb12950ade0118571056e3f4c08784d4856f393c3958895056e3f646ea8a4b086e2bf67e58ab58b9a441a525c3ef01e200a463580af0d2a1e247ef90832126306c7e590a90b9a3b748d9823f1a65225604c809511290ade6ea8029004615c42e193d5192e3cdc7888099008a0adc7e984d50996041c07084571d0e030c3c88787018e08fc1258591198e3b7215bc5c327aa3cdc6ea802301e2292c24a848f086e27ec7e590a91dba0adc1258b6d05c22ee2525cdd501e2170c64b8f11008a4f5479b80990052008c05787890f0a424c3bf88f914963f2c8548edd056e092c0b081031d0d292e6ea83eb076601bc2de82b71fc209c496749338ae213547e980f1087223e6503849b13e5235e21c84371fba30847e540c981921e1244acfe51d0d20ce76e8265193d206e21c843b1fa6192e2038fca8c030a1c7884461850e3f7c67e8f10856f375476e8e7703be170c64b8f10844f0a6c74340c7812a038c056402380460644011818d018e0adc8a3808f1baa089c3008f670c9611840c6808f1baa3d9c325885b257e4d5a325c1e910de3b72230cfdd1ece118442d4601a1d606348a3808f1baa0ac416e872b0d921b0c8f08fd303023f6441983ef1f96180473b83e30e5118065258b6f158a2dc473c8b56844f06348a3808f1baa0b541188f671e6e09dc325822703d2531c76e4227847e1a3411387d9059614e60778e4e844f0d3c846929d044e401c74380050b0e187c0e18c531fbd0ade29c819305da0adc7b34539846214e439483e304e515ee2f291c08a7308c479b823f031a14e41388e4f1dba026401782270fa21f4c841878b015a15ec6ea808f1dc214ec02785811e2210442038fd91f9607840d6457b9c9e038c743828b208114e679b823f031a3f742bd87d10fa6420c849878b0a720f9413c8e4f1ab60e3c7e54539847e023c6ea85391dba0ad430a8e768a7308fc8548e4f1f960264014843b0169118612f8e4e818f008c063940705b611841a482db1f3e352c6a78539041a246498e453985b64d5c0f944619a96353c1b484610a721ca485d834a8a732ed40f94461852e0a6498e84b5250d07468548fca818f447482083690e5242dc94b4085a25228c2011c08502fa031c04281d102f6478c0bf937101b2008c29c84608bbb06f440d89ca8a734dc4187868d03b60b6c0e38f671e2222c429c83e50c163f642ec90a30f9220f44bb85fb1dba16cc8248fca8a7313347e9893b05724532230c3411f3d07460e8808486b30f9426641d182f605fc88240c7810a22c488e4085810a074406342a58a4e4622064d08d0e7101262ee80490385031e06382df12660d641b48fc11b1e3e7c23088f9162e2cb40c48a370682071ca268b2701922b840668b0b0c023f64152904926ad0a967e58bb107d2042c7e940cd81064b6c305930a81930a9406680c886b30d64499853922420b0c6114539818e24cc5978b2d0312225451b435998b62bf20e8c085031e031e49981d1018e0d641b4853886b3031c0e889331846316c89082c382621c1c5a140c783a2031c7b389a115fa0ae49738ae083a324cc0638f6706ba3f040c582c306b248dc55a91191716446c0328f111baa0744770435998460d6489042c393422c5c1ae904121fe2b82063c93305ba031c16185399f82118662d835722410b0e346828b051a09fc1428e871fbe3cdc788809d0c3e176c11787d50fe2199422c8fd3053b1b2439540c785ba065c16d82d512660ac457e8b2f159a2cb4570870107161fdc41f81ab28223b7429c8b26810b447411f808501c2393c0638f6704623cdc04c87390fa61e2c056803110ee3f2a063c08505a64472042d11d2856) (ReplayFast.packedGroup 6 0x21a42dc8433183e026404a82279fbe089c79b416181fe393c018809707ca008c2b88edd0b820fdc7ee81611ece4d5c2948fd308223f6441281eb0f7a1efc3c5883d21a64e6c7438fdf0202158635892ee8a5300c40798437247e02da0b0ce4f012e03fc1fb8fdd1dba352c6a7889502c208fc1258f370c4a0a043dd8e871fb2154c7e986c90a51154e073894a82c3393c04b80ff07ee3f7444a8edd0b820f9401185711a96353c21984371fa61b242088fd90a523cdc0b08fdf0bae154c2b081e10c01158630f90e10359154e7ef861f0b820664727803107463a1c11587d1212641fc1da86ef10d9058645a82891d0e3c440f081610f6e06b2294c26d0ac110ce0188a1507650fde76e803107ca206c6ad8265100e2024434878d016e02d404c80951e6e3a1c0e88fd301e60a047b341d188220a6c7ec8d671fbd03fe1d5809707ca393c6ea80ff1ece03bc0e883e71fba10cc792924f0d1a282c1fb84168867393c04b83e501fe3d9c6ea80ef006210cc7ec81ef0b6613343c490d3015a3a1c002809900de3cdc3c1829b107a4e6c7ef44cd83de21743bf939b00de258c7ef8461808a314c74344339c9e025c07f8f6707ca37540e8843308f203bc1f38fdd0062008c360924f1e6e026405687890f0a424c84693750b0a0ecc1da855d0a4249744219045229e43f2219c3e51baa03bc1f38fdd00620eac7e98417086e02dc3c48785212642341d9858526ea3cdc92783f78c1648d21f3c03104be10ec5348d5a83a3393c7b380ef00623b749ab81e9035a2e3c3de8005274903fe07f81d118123e7a0e8c0ff1baa393c018809707ca3f742dc843b1ab6201c404885f0f1a1e0c0e8823f04a63cdc13e8f110bfe3f640f385d9155e17ec743868f05363f7a0e8c0c7016a3a1c04c8fe481ff37547278031012e0f9476e85c101fe3f7444a81d11fa61b241ea824b1e6e0a049ea827d1d0e170c78880e31fb239dc53943d5912a008c2b883d51fb234cc3db87bd211a1e2c0638e87116a0a047ef939d1e6d0f563648895004615c42e193d51e6e0f54056878921064e140ef83991e210f5607080e309a23a1c234846083a303c421b938681ff3b746ea80310876356c13285751012077c3c68f11018e02a61438e86812f393c07f8f6703a2025c7e590a923e200e49ad8edd26ae048c7ec802f104a1ef43c590d30b163a1c7e981010111025e0e880ff1ece393c1ea83f7012e00dc054816b847e4562054c0370d1a02a47e986b11fbe05ac3c2878b211a1f7c1f384331d0e012c26684ff8202022a266c1db059510ce2e7822b1e6e0b2c13781db036d0f9e07080e51d0e012c4968f9e82d700dc01890d31d0e012c080808b022b082c7cf40a98062235c2c587890f0a424c84680a91fb216cc1f483b281531ab462b8fdf01373cdc04c939c812f0fdc34683d51c9e00c40e880ff1ece008c2b88edd26ae17043b287b70f7a1efc3dc9083211a20ec3c58807107a1f6c869858b1d0e3f4c08086c10d6213347ec8fdf08ae07ac2eb939b0bf20f9c16585290062434c7438d491a9a11144208845067a025c2ae843301524e7479b82971f82199c380873509fe154c08a816a812f00c46a48d4d016a0edc04b809b0ab6154c30e86648ecb3b740d6882503b607747ec8f110b86179430943f787aa393c0e880ff1ece008c2b883f7249e3cdc385876512663f4a3b2c099006203cc2c5894b0f0a3f6484682b7273a3f7a1fbce4f00623d9c01185711dba4d5c1fb87bd0f16434c743858b26d23f4a2c5c0f311ae02da1fbc1ad104a076c0ee8fd91e22170c89743d59c9e00c40e880ff1ece3f7412f85b908761ec47e9893b0d1a0f541fb80e1016e162c3c643f79fba16e47b3825f0062008c2b884cd07ee3a1c869878d08da1d9433e8fde87ef00dc0259327041e022a1eac93b0f623f4c72780ff03a2017c011827b02163f7421d8f6704be2ecc294868d1fa616e42b889c5099a039422284571d0e21142349327101e3f7c2f686190eca0fdc43183d51d8124ee3d88fd303a2008c2b889338216135215bc5df056d1ec67278fdd087616e407f8f6704be00c40e880230ae203cc34f8a4b016e3f7c3c490931ab60fa47ec85df0f6222247278f671fba097c13d867d12751ec65e2827b056f083c8e041d18f623f2c55a8dd501fe3d9c3d88fcb21523b740f49357056e3f4c0e88e4f00523f7415a87bd0f16434c0828e868f630adc7e98dd501fe3d9c72787b11fba24cc3468a0b8d821ac47ec86bd1fbd24ce72780ff1ece375415b87b11fba3f4c0e8802901de008c2b884cb08ae24cc9278f370e1602640568785211a1e3c9ce8fdf08d23a1c02180c29267393c6ea80291ece3b749ab81e90b82438c80148059c9e00a47b380ef1dba4d5c0f485c1266e02da3d8cfd3005203bc011857104be16e421d80b70f121e143c690930f1e11b446f87651fb23f7c35b84cb08ae11a47438043012a030a15bc1d11c9e375407f8f67004611e4088817d03120adc3d88fcb21523b740f48ab5100923e600288e0900b3b7434684791c9e3f7436c8439210a0a6c30d8f368f630fac21b8b05055a31b215bc0d326d5074607f8f671c9e375407780230ae2074415b8fd309aa1b04358868d1fb23f7c0f786bd1f9642a476e93570da74e8441246bd83de03bc9488f3700520fb42d9939b19ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c72780ef08963f2c01684cd1fb21b047848f11008a078c8fa87c70f0201bc1f28f9f041a185204dc19b03d237547b38023086203047e980f51c9e00a405b87890f0a1b7c3bf908d01360b1c7ec81ef07de23840808460858f008c0f4819b1ece37540608e4f005210c47e980f5016e1e2436f8785211a026c1638f3726ea161c2948f11008a078c0e145298d5a177c31085cf03420a840fd90cb07cf410c14f8cb2858f066c01181e91ece37540608e4f005210c47e980f5016e1e2436f8785211a026c3c7826f05363a1c08882950086025478881f303c6272c08084830185026e7278dd51ece3f7c8fa8f1101363f7c7b38dd51fa603d413782931d0e04442538459138d0306011843108963f2c727802d01de02dc3c487850f161b7c849877f211a1f7c46f8fd9058e3c4402281e323ea3f7c0608f3726ea161c0e142c79c9e112c7e584310bca07ec4b783e5076616149ba92351e6d066e0f48dd51ece3f74727825f0052008c21880ef016e1e3423687850f121b7c3bf878b0fbe42342898f370862097c1f38fdf01831e3c077802905363a1c0218095052a3c440f181bf033601b416380c1025a059c1a9890287cf30948fa8d670b7216dc7888fd91f963f840fd803f294907a66ea8f67004610c476e802b03d214a47279357100a03bc7e580b708961e243c2878b1fa6420c36f908d0fbe4e142c185850ac23f7c1f3829b052a3a1c9cb8f108ac303bc4b945299baa3d9c76e81e90056008c2188fdd04b215cc3de878b1756393a266c6970d790fde2dc8a0287ab101485442b78d6e0ada1dac6b123650e9601685b312c64bc49cd42f18d9e104441942e385c60ad624b88fe82c30bc450340ff85263c42058c0e9059501560ef8054812f22143e1405584fa3c42011ce4f012e0f9407f8fcb00aa1734058840700724d6c7e98fd90046234c79b80990aea3d9c07986a107aa3c9416587dd0fb22174846822d0b0a161c2fd402381fe3f2c058935b1fb2025c2038fd300aa17341f28e4f1dba008c11f935704963b3c79b8fdf05021a54743827d19563c42011c0ff1f9602c49ad8fd91c9e025c2038fd30072008c0b08f6701e607ac35086d282c316d4727802f112a05843c49083200607847cf8f11009e209a0b0c0ad092e02d2058c0ff1f960154058803f02c23d9c469870b1c9e025c02a80ff1f9602c401f88d31e6e02646ea81611ece03bc01483e5056a3f4c2028fd9015a1e2426685b107490ad602a8dd5016203fc7e5803f02c23d9c1ea8e4f01de025c01483e500460ad43ef83b50f121dfc4708857008a3e7c0fb8f1087ab076c42b43b5816e1254165416181fe3f2c058805504e24122058ce4f1baa00a407f8fcb00aa025c1f28edd01623d9c9ab80ef03d2058476e90030b7e0e9685f8fe0856b00a43c5878111f202b2080c029018e53e44b140b19dba393c6ea80290b9a0f9408080b101e23f4c1ea84050b6a3f62080cedd1baa08fc1258ecf1e6e3f7c312828127aa1eec743868d1fb239dc2da85d7155e4bc42fd40b19c9e225476e8029015a1e243c290830efe42346998fd901623a1c1438d291e2102c636193d51e6e3b747278aaf0456077c080405581fe3f2c04b83e51c9e3f7402a840726b6206c7e98fd90d3602c40ce8f670dba03cc5038083071d0676103838e81633f647ee8fd30d36393c76e8265033a3c44058827b0dba2f12058c0b1015106760f08977260a0cb2058c265005e16bc07380b114960784080d1011fbd01567ee80ff1f960e9404b83e51c9e37540148101034206d40ce8f6701de097c15a8e87076a3f4c2028fd903de1a742d78ce51e2201548b7809f04ee41221dacdd51c9e025c07f8fcb1fba04040ce8f6704be0ad474380ef0baa00fc0da81a100520e941f28439016e1e243bf88532092076c13b88e1013e01048b7419d812e03fc7e58e4f02023a2c07f8fcb1c9e025c0808dd507ca008c2b8819d1fa610147ec85af056a3a1c45a8fdf0d1e2e7478881f5071d0ad607f8fcb0baa00fc7278029012e0f9406387890efe2abc0ed8852833b03fc7e58e4f012e04042ea803f1baa00a41f280f1087202dc3c4877f10a6076c0fa88e1008a3c42080cdd500520f9476e826502023d9c07781e9056a05863de878b0f0202b4002806e82033b741328dd500520f94011857102023f4c2028fd91cee34cc3de878b018e3a1c45a8fdf0d1e4c1a080cedd04ca16ec6ea802901e210e452580b71fbe1e24841900303b639dc2e386b9037503fe04b8e4f01fe058401b83f71ece07447ee816b012e03fc1f2816107ee393c7b381d11fba14a42088fd90b6611e401883a3004615c42fc8f37033a0264219855d0c023a1c08085611fbe1a5c30f85d7273a29e43e8885d212641fc2fb83b50e0a1bac40e46018062434c3c2908d253917e601b88d28a533d9c7278fd301e614a411f8f25277a493c7ec86db12960a6c04a8e868a5310dc07980310a5202dc2c285b30f0a3f648468c5707cf4dd479b41d187ca206c2dc8d5b04be0f9c4038529086603944348fd301323a1c0e88f3687ef058407f83f71fba162e2e7857584e2309a1fbc16101fe025c1f28e4f10360fdc7e984111fb237946ad880710d216e401185710866359c04a8fdf116a3a1a1fbc3f7047e094c9de8f371fb20a047438553812a154a1fbcd5b100e) (q (ReplayFast.packedGroup 6 0x2d63c5805b1c9d015602480931dba3f7c011843105023a1c02a827d1e22011c7cf8e4f112a00bc05a87890f0a1e3c0af8fcb08963f4c22c80e70185057e849819907460edc3b684e1022625a202acedd020201241408e871fbe37540158e4f018e1e2436f805510b64e6487b410181263f7c0248023086208fc13680c59c9e3cdc44a861f0137286c02d40938092024c04d823f26763f740628edc8137024c11f8fdf1fba040404d8f3704a6393a09fc3ef1739026e6ea8049004610c413e8f11027e3f640f38e4f0052026c74380e3012a045209fc5ff0091040676e809301ff3f74062c2651c9d026e140804881273f7c7ee86190092008c218809b1fb2175c3478d6710c6423441d80c501fe3754103803702023cdc115939d0cca3a1c049845718390406103826b10dd03fe7ef80230862359c434878b10c60d3c07f884b1e2103fe0248023086209f479b8e4f013200a405a40c59fbe008c2188d6710c642341a780491dba031479b822b1d0e0a1c78881e11829016e017805a818b008c2188d6710ce420c76e808b1e2207841968e4e81373f7404d8aef0092393c011843100520314104826b2141026e7ee802308623b74727802f013603165388f368183234405a409b804601247ef8fdd0136375476e85bb0c3210c4140827d1d0e3c442ed80bd1fa61a4460f84591d82218a05ec2150d9e4fc204dcedd0b763f7c0248023017a3cdc04d8431050e3a1c3e7822a817b16ec045809b9e22077c808408b84fa0126024808b017a00dc2e7809b047e03fa04dcf6701363f4c0628fd90d4202f4060808b0092008c2188e4f01e6040479b8099019202ca080c5cf006e09bc14d81b71d0e07e454140c5844e02f69ab8edd1ece02f47ec809b1fa6008c218815e817b3b749ab8f670046012404580c1018a3c440ee809b1fa610c405e8f371c9e00bc07980b70f121e14841908d200616149f740c58d5a177c2e186210346080c86582a107cd02f6060809b1fa63d9c01184311c9e00bc07980b70f12420c36f829b1d0e0a5478881dd017903060458049018208fc4f493568183026c7e98f671fbe008c21880c50182022c2fc8048818b3cdc30f8e4f26ea03cc04c81010fa5030604d8fd31ece008c2188edd03363b7404d8fd31ece3f7c34c80c11d0e03b40628c7d1e21031676e80c10092076406282ab06423e7a062cfdf1ece3a1c04d8fd308b203b434c802308620a447e08e4f012a02cc3c2878b0f1e20ec3ef80c50cce0d5c16640c181363f4c7b38fdf0d32008c21880c11e220774727802f01e61d9c05b40c19fbe008c21882931e6e393c01780c0822b4e6444c80ae8137012404d808b006e05ac04580231c9e112c7e580311ece10c408a8f370132032405a41158092026c08a8fdf037e3f6404585cf006e008c727844b1f9600c47b3826f053606dc74381f921a62d7478841158116026c2e78049006e008c727844b1f9600c421880c11e6e09bc07fc115036d030604c90ab0169026e04580231c9e112c7e580311ece10c476e93570b82026c3c4908321264d4c3b2409b81363f7c045802326ae393c2258fcb00623d9c21890d3016a3a1c04c80c08137022c01193571dba393c2258fcb00623d9c218809b1fb207ac41285d70f6e1ef41a7878b21a602d4743800501323cdc0e180fe8137022c01193571dba393c2258fcb006201247b3843108221d943db87bd069e1e2c86980b51d0e001404c8f3705263c440ee939481173d9c01184311fba09647ec869d0b5e022c7e98e4f04be03cc0e88fdf01363c440f285d926f604fa0e8c5af1ace292c434800302031e2c05940c185363cda04dcfdd1ece0a8474382951e6e26fc060408b9fba09647ec85af1ece1a7404d8049004610c4727825f03a207a47ef808b1e2207942ec81011e6e0a6c74382b781ca4dea045c037009e07e404584c320ce0a5413b41e99fba008c024809b04b2393c0e88f6704be3f6434e84310c32175c6b3886310d211b41a7908d10761e2c3f081e91e2207942c48c151516198c1648e871e6e0d5487241e9806e008c218804f03f207a40458e8701c2025405941d180923d9c0e8864a84b3026c113c889009107a602584fe837f104415b419b9fb2057e72780f3005e414c412413f9d0e0a6c79b81018c364a1460b409b9fba3d9c04d8fd30d3e3b7412c85bb004610c472780f3005e02dc52587890f1a3f7c841846d065a18dc0ee861b02023c42060c61b20f61c8a04dcfdd1ece3b7401184311c9e0304788809b1fb21a740f590850c32186c7ef8101852a3cda060c02f1ece09642dd8023086207742b987b70f7a1efc846878b08da144c060409b80921044027820301363e7a060d0d3184a089a04dc15f26a101267b38023086237540f4819b013603047e980f51c9e1c2c0248fd903de0fbc0368e87052629cc788406d805202546a98aae809337540118f6703d2066c04d823f01823f4c72780290e1603d42188d491a9a17b47848f11008a078c0808fdf0d5a0a6c7438111012a02bc3c487850dbe1dfc3c78049037e238403680c3027e1214511410183c6011472791f50f8e1e0447083eb1f96421c1068f9e818308fc2e781a1004610c42258fcb1c9e1c2c01680ef0c4a03047ef86b105363a1c0218095015e1e243c290930f1e237c7ec85df0186115c14c8cb28183) (ReplayFast.packedGroup 6 0xad62a2871483bb0ad40ee48d1a0e617d20eec1dd1906124c65048cb892e127458248c380f22aaa45ad265004a0d1c17d908e915b3c4c60748998aba207244ac55d0ab60612449d2251e911c2e3858abc910f2e2c566488581222a7a434c99501f6275a431c12d28d243e44d4468b8c421a2a42fcb9f24e22f9a007c015001d21762458c4a90771a3c7bb48338736546a413cd8f24ca04da40dc373206d19a624b86688f1b12043c643a58ea20e92036c0e300d9033617580cc8aeb0d5454d45298a5215d20eec0e103b9031e01480c6809307bc024480f85aa4052232c55508c90eee7fb83ba874f03c44a6432b874e0caa404c1e719c9201e2928e2e8b2f094c2cb45a98aba221a17cc5a905f10e1e1ab8386900b14b469a47e5a6e2279a1e2c35707891f3e581833d18c51f162458c3a870f0e1c1e2c7f3078a41c487985470a8a4f82334c55d015619a23d8c49d092e30b23cbc37922d5148e29390fc8297019c095852302951e3e7bd8f71086e38c23c6c0bb0c0a1e6405588ca8edb0afc8cc47698a62157c1d690c92311152629780bb0a911d9e1ab8b3f130d1d9632e87228e6b08cca0e47238a661c0468b86f31d111c2e51e80fb1545192e3258c628e0b285c4f746eb85060a046c246e7817230f236ec49f00ce36fa369d44d02e11ac63588ab88d7b123430242c385860c7235cc48d17450c961928cf68d6328e407d8a9e87e3126431883f08ccf03b40798d5c8cc703c46f9464b960603ec622463da22a28ba31cc0e71ae118de31b806500d22a5231bc9fd00d6263230ec98312f1184e4728a508c0318046fe80f11d21180607580e31cb104fe2d7813e8bf317e470e80eb1be117e607180f11ce117de1f286128ae743142d641d183a215ca2dfc161143916c6737824b1cc9144e2898d648b1700b446145838902125c6244575a6d6320c650847b196915ce7e68dcd07da3f0a2b0c6e7203d14a69b691388a27367c1258d8089ff384c7238d651146390a266cf3104963b52233c03710a51186233931a87cf33fc68d825719cd0ede71380f11eb90e964e08746865b19547904321892e2d62166c49919490b260fd8411006e51f2163c797204d044e31c85850c7902a605481128557186484f42898a36544a12ccf2f268e3912126c3e509a9089e0268892816b011405a420389a622b426a41eb8b921f120f4cd9f1ba2094c6b241dd893e23ca0ecc9b116ce019c52341d183a23f141f78dca83a30fa41f58dce8337066c7ea41bf8a0e37820d1ce851bee0994732419b9daa0934798415f9f9e3b4c1328e44822b02540718910822742c4713410d8b9206ea080c15b032d031609b8178816f03d40778e448167025406240038166000c05b40c181be024c3f240b5805201ba054c0a91aca03946b940a981d203bc6fb409380a6037a045c33d1375016e8468c1480ab0f941e5404987da0e92011c04900aa024c02d858b04e237542ff8fd90046079c880402380920154049805b04e217fc7ec858b1baa008c2188e4f112a00a41448f11008a022c2258fd301e20fbc05794f900dd022e011843100920154049805b04e2162c6ea85ff1fb20a240608f1080b7015402480931dba016c0ed82891e2207847b48fd880b73b7404980550092008c218808b1baa02a479b8e4f005e092c02d87892106400c0d685b51f963f6410a840d2195022e76e80550092024c35980230862022c788804502023f4c0548f371c9e092c02d80b50f123f643bf85c30bbe23841f28ddb1f3d040676e8093004610c42258fcb1c9e17040548f370496016c96e93848127008c080809303b604341c78454821b015402481131baa024c0ed80231fba393c218810d051e0a0c7438f37012a094c9d887d30f16422c018864b135d024e02480551fba024c7ec8e4f05123c442ec82891e220a3c74382831e6e186c1298cb68227024c7ec808b1e22008c72780290862044c743809501c602bc3c486df1095044e024828f00a903064518fca81273f7402a804900461ae42ef8e4f0202331c049804900aa0a0c79b82530132008c2188029018104060118e4f1fba10c476e826501522d8479b40a980920a0c02a40939baa06fc206845481170154144804880ab012401184311fbe024c02a858b1baa022c7ec80a91e22079c72788950052228c9d18fcb0f86112c3c38fd301e202ba062c02901c60452054c08b1fb2012404980550b1637541388023086207d48438e4f1f962ec444a85b3270e038c054408b8092024c02a82710bfd01560248edd00aa022c74382812681022e76e80c51fb2022c78881e10332024c7ef8049004610c402393990f861e1c4018e4f112a00bc08080af01ce3f4c2258fcb07460edc3b484e10226257a045cedd00aa022c9a041019fb2008c2188dd51cee038c03683ef1762112c7e940c580aa3b7406293408067170401981df008a0fac5479394818b008c02480931dba04041cc8f111fbe10c41408e87008e393c44a802f018a02bc3c487850dbe1e3c9cc80c31f3e077c22c8dd51fa60e5c9da40c58d86038c0738dd51fa608549f8409b808603ac06140559dba015479b8fdf0c3e01240118431013502d601184311a6602d43de40559dba01547ec85b51fbe01241408e8701163c440f091252731015676e8fdf0092008c21880550189026e72788950135))) (q (ReplayFast.packedGroup 6 0x8645738ae311d2239c00881f32a3e330430b8ad881d303a407a90e6802315240f98571089e050c0cb866109ee113c0f9852d028600641bd80111bbe363c11d843d115205e409d916f095606f221ec37b1b1e48e47638ddf1bc60064008851b0a1a1c2488b817915024b2414082932176171419d843c8cc307cc48684f70cc22e7c6ef890f047646841c681bc8cc315240f9844f0286197e2b881968a9315240f9817d15aa0cf45cf454983e614b4255817d0cbe06f42a481f30a5a2b6c2ae91c3108a1ed4572465f83e6113c45b80808a9313dc227808103e614b48a181f30f3e447c83888452386151ca46901b02fa07cc4738ae310421ccc56c44f7889e08645d08be7010207cc27b91a1037913de10c81f309ee27440be87ed15cd13de10c81f326522ef494987b5201a0752227d26906ca08640bf8ae686cb49a410c81f306c30cf45f3431b86ae0c6a199c3c5089d08662a484f706ca06f40f9821913260ccc515852d15ca0d8456c865f0dd24964445910b0f4e403c4f08adb15c6122c1dc928315b9197e1b281bd043213dc0f9854913260ccc5158ae506c22b6429b8e170e0215c40cb911315b6157424b8b871a2217b402f806510b620cc394436180ce46bc222433386ca0b5e09181bc8433152427b8365037a07cc2b8867503e60cf449389250a92273c1b281bd0e62062c0068a65178e14b4095855d092e217c922836110b6071c16b833324720d24336823b1c2e08646588c810ed515262a481f3067a0d940de812314ca063c040854906ae197a2a4c18f09ee0d940de8123145607cc29688e711d2047c09287310ae21984422883f223e051402f85490e5a1ca43b186c50ce1198627b88e706ca06f40f982f32386157456d81f110422b742418ad88cbf0c6c0f9454989ee1ba426b8ae489ef4f345fb8365037a0dbc1a4823b071b049408f8dd686cb152404081f30a42156c8e18841108641141c6818906ca0d5c82384eb0cb602e427b84e486cb0e340bd83648bbb1c048a5457586d2074c87444f783e60cf4290855b238621044e7851909ee00345f18bd1178e2cec5dd45198a42156c28c91c2871b07cc290855b2386211441f838d0aea295439e8a648aeb0e340f988a1239e2e7a1c6c57502fa4dc40f985210ab6470c422883f071a17740f985210ab6470c422911f239e24c40a2438d83e61ae41c691cf17a10e361f291e3017207cc1c6848b239e273a1c6c1f30e3e198432f85210ab6470c422911f10864114420917f239e47e42728149028a248c37786f5005a0e3441c46b983e614842ad91c3108a20fc2eec98714c915d60f98365067a29940f985638a4249d22a4c4e106fa341a1b2cae50e0245b40f9c1f306c9116e146907486cb15242b18ae108b602041b2818f1395158e1b2817d139515261b2818913950d961b28a6103162f7c040836514c215245f0856317361c3c5c9865b11da440c448812310b62f745e681bd091a50222b1c54917c2158c570808106ca29841a9870306e244240918bdd10f606f22a4c7010102158c570835701f62f0c0708575173604c48ee944706260ac416285dd05de2f741a5834705ce193414c8bcd180a15245db45758e0202042b18ae106ae0d945308369024605640ad81bd1b7638dc29286f301de53722b1c36502f629821b2c0e102860d94040845b0ac62f7a1b2c36524d22f821b2c14301c22f7c1b2808108b6158e2b18ae086cb2f7c380814306fa05fc1b28ae101f604ac5e19521176e0fcc0f88bcc8ac7158c5cd8703025a272c0bf808106de0d1c46c9211037a15d41628d2d0f962edc5f0858fa5260064540457597361c0c5ee918517c20d54431907c8ac72afc5ef8be102fa272c9b8813d06ea05e406c80d501722f340bd8a61123e24841a48281053645bc0de89870ac6222c42d886b24fd158e38089870eca345c956888117ba150c5e1917f10f219346028bb688b7116c5cd835314c22f7c3818a7510c60e1222dcbdf01f62f0c53085631726196c1b6812b02da0df448f892106920d1c31482f70d0a4b2481085ad0df217440de82a5233648440cb879f0a8613e482d917f08aa116c5e6456394c22f84a258bde88b711e422d43a9824a080486841bd837a07cc5ea41bd929a2b7c2b18b99037a2afc5ed41bd929a2b7c2b18b9923c602e40bd8a5f0a5a05f40b889690102245c48d93711796122c1798841108a21348bf86b9137a20fc3ce8bd70cbe19840de81db17b24964380871d0dd21bc4376872d0b1e193442c8185075217ea2b1c94d15be05ec52f852d02fa05c44b48081025a25bc5ed870706aa15d42a28563238525be4a68adf02f6297c296817d02e246145eb88e3108a447c8a14969929a05fc56f41bd90b606f48ed495f8fe61fec8bf910b2719253619e8bd891ff0ac447f890092971d4c395894520de491c3a3493b891a121c61a493386920c641a549118d2a1a4477889039e36077c6f4483b90763dcc7be86911efd20ee41d869b0d2a3e0a41dc83b1ee9240677986990d3e400247fc6970d423ff247cc8f901ca03b471d48f99cfa03cc6fa48f3821e15fc48048e595ee0cf462148e191c237bc1338e6891c3098c1308dfa91af14ac2448bc123cd18b6261862c910b08dc1a5446f910a2ae2171d039002212cc23741dd83ba0b8c4fc912d14391c566d982ff1afd) (q (ReplayFast.packedGroup 6 0xc545958c59069a0dd4559823f171222ec49a87f7223e0a9465f943306823b0a1bac18905db0dd462c83151656287415c834d02ea08fc0908123197e0e2c17688bb21123aca1c5c8ed19961d9c6644375832e0c560ba8375157e31640688a1d057204f40bc834905020d343b18f6682eb31641a6817484471fa41aa92f882eb31640ba8b2b06de05ec559817d143a0ae418e812d07161fcc59e82231bc60bbc664812d07161fdc88f8c0f107e1fcc59e87030a661ddc9f593f3120e397c18a422398b2332c1aa87070fad05d618e817518b22acc09888e719961c1c11148e798b20d4c1b8834705de4bac09883530fe61fdc59e911f062613cc0a44175863a31640ba8cb5121a23a447387f320e2487c95c86e7199524368768ca091d3316415c8189143905d618e813118b20d4c0c48a1d057202ec0ba90710fe634e2473cc5906a634e2462c369118a1bc21fac3f5002123161b494aa916b21343fe942b22e20042450c18d0ec521f65498c8b186a322473c8b0c90f7098412d8eb090b34a642c6885890f3179477d486390c6096c1278f1e90c738941218e1890bf37546d2824f1ad9216e31b861290b34a6499c872c80b70d3c02d438d97ee0e322bacbf70ae921565fb8dd6908f2fdca68483997ee4c52419cbf7292d209e5fb92c88ac32fdc2b043a597ee0e92062cbf7018920365fb8cc08f3b2fdc85a476b97ee2eba3aecbf721210cb65fb832c8eab2fdc6aa473f97ee2eb2399cbf722b51c7e5fb91a88ce72fdc339413797ee04da37acbf724c11bc65fb90568ddf2fdc5ff46ed97ee2daa35ccbf710f919d65fb93e48cbf2fdc7d8465997ee45ba09ccbf7027118465fb92128b5b2fdc8cb459f97ee43622cacbf721d1146e5fb911683af2fdc0eb451597ee4082232cbf7203d0b8e5fb85ac804b2fdc01242cf859e3bc41248f3c859f098c1288ea882bf057c32f826304ce3822120cf7d1ebe099c716403380663c0a118c23100210136026872c846f098c1338e0282a704ec1418238809b2fdc18190050232054409385150a1e14248868915059e46349e6859f11fa168c2ce851b128a0904026826d069205dc96881530026252c3a1842f05c6065a026c303200a054428a8119024e23f42878509221a24548c693cd0b3e2514120827317ee0c0c0a88119024e401428a88fd279a167c2878509221a24548c682cf128a09042ce85950a360d0c11b88b5104e01340a9894b0e9e065c2328110848340142d185950022196436386af16764c6c12042cf8b46165494c86590eba25120e4c3e50c21054e0a993cd060604648028509221a00f42cf872d128a168c28a850f0246156496889150026463421781c90ec61afc81641c9a8b645e481f8f6925be0b3c0e4459f97ee1454287805320be00922b9cbf709b2167c2b9448590aa30cc624848518b119c680591e321bd19b607992908cc33ab41308e2081ff03fc76e8e1104ce3bda07fc0ff04c60984730465f9dd2098472b45bf9a0634142ac41618cbe05842df8481091632822dfc5bf0cbf503c32f8489091a281232fd40f1402193e2508c9082c332d40b08497192518a601a94ac8a93193c00844f79f12238a231c6c90275113e167801086db06940d094c125a6004213ac275125e00421b2cee91dda1c9477742e985d200421b1d04100210d863fb911f0fe643cc83891b50eaa462216bd33903e50b4e1ab83c5071109e6169801084ef0a6c0f94247a6e2065a10cd42b002107ce12381bd84ee004209dc27912860042040cf89201d00460f98011010206f44bd817d027628aa0dec08103e605ec0c48993067a273a09dc33d14c9020616b8081027615bc00881f304324f6c0bd88c506c206f426c867314ca298c29582c511c6211c76f83630e5a18bc8628eab0c2e17bc52c436383e6004409d821902f60d840de8a650a5623149ed867314c6238c422883f0dd251fc55f8a5486c307cc008813b02f644f453242198276004410c817b14cd0b5e0bf813b827649a4040836502760b5c5c9865b0e1e15b400881f322060d8c515836115c6211c25082c51dbe1a9c317872d02461ba443681bc86c70b5c09d910306ca2e4c32d870f002207cc231889114ba0d8c5e7436582760b5c5c9865b0e1e07cc572846311222f4216bc13b03e60b5c1b28b9f24d202048c2832f17c50d9616b833d03e50b5e0088a2b05ae2b521b0c1f3202e1e9c22289e1037a11e41b042d783e62b94381916d05ad0d8e0f9852b0942238c4e1884706a23b7c39f865b11da336c42d436191ce23a456d8b6b15b104ee10c81f306c22b9a008c363108a447c1b1813b06ca038400881430cbe07ca1b1c363027607cc296821905e6403c3d3848b17ca2f241738bd28023211441f801106d604f42b7813b06c60db40de84d9043224a4495814500ce2ef429b883117ce135c374859f11fa4b241a4937126350db610c81f323422f9a1b2c21906c605fc1b28ae686c700441b18011028604ec07081f30ae212aa09dc13b139e04ec10c8be70022034409d8ae500220db40a1844f23ca51da227c1f3001a00445c9852d133e136493a81bc8277004410c81f3089e0cf40688ae703e6113c19e801106da2e4c1a4817d0c5246840de91030275113e2278011028608640f9857113a212ae55f8196889f08649118363002110f6301880c8277) (ReplayFast.packedGroup 6 0x451c0c88181031a267c4ce8357025613cc4d98b690572225a279c12b06ae0acc1c4915f0fe61fdc2a890f3223e15947c084f3230627d24cec99d069a09ea4cfc75b031a451c0c8808f03024fd42b882d5133e168c5648b8101f62dca4cfca13133a1eb44d9499385aa1b2407f427b9d7640f211cc23904f5262e25a867d250d168e15f80651b61166e617806714fd0eee0d2859b0b4618941dd4983a5a61b1c09d496592ca36aa4bdc03b02d6115248fc1f311ff23b4969405d80ba009247cc927214a247a028c4170826014477048398ece20e422a46639ffe449a07ac8f91c4a39cc0738f4c801f413c0079074800f03d400388ff0cc635ba0d7c1af04f525a607d898092ab269c1df8a268ccf01a464c461381ea168433186671add0ea625a867d12aa1d6c94340f5875203d20eccebb03b203ec3094955850225544b4497396e22b145b78e79148925be5ab849316b1255625a829712aa1afc2e191e1068e25ae836872892d31d6c48c496784aa3b924b2c2551b05257e12a8ee292ab19f4140894d896a1d6c36c42f58b9e0bd24a0c59508a9242602287c123e924061f5806c91ff199c78380068ccf3c1c33348db808e2552251c3e9006216cc21b84a2910b03bc056485d867a27ba331c0ed01ce35821d4c0eb075103d64a080f50cc520ee247847d160d20269d490028cdf4234337479d8546380238dc105032d0cc638783308deb1ac442e89ec8bd7146c2f546ed8dda128424e8b0c8ddb266424d89a28d631ac4624848d13d51ac6250848913cd15ce0ba94911881111633e948087533c1c4a080e31c550d9e84b863a86bf20ec47f869d12010bd62e486d6858716cc1f68808825f0bd40978a39030205d41618abb025e28e41b38a8506be05f400c898b154e2ae415c848b0a5645a4179435f85ea04bc51c82c315760d9c1a68a8485eb0b0c10c8aba825f0b0c55d812f24d22a12097c2c31576236c0978175055b1d4c405872b0b961bd2097c2ad063a2ae41618abb025e0d3410c42ad95720b0c55d82ad167205d2161c3a9150a0bd451c82c3069a0d7c18a831c85870bd451c83a9150a0d7c161401b854a239c00d90de85eb0bd40c0817485eb05f41b7836307522a1417a813d063a0d544c5834d07522a1415c890915710bd61b7898b02f202e406e8aa70916257c22282f5202e211441f85210bba2ae2222c36f13160c741b183a9150a0d5423743a982fe28e41d4835f06390ea60bf8a3905da4a6c55c435f95720bd43798731075211141be8ab90ec615c4152835f071513862ca8f86888b111455c43a995720ea4222ca85067a0bb21d4cab90e620ea419e838a87532ae40b682ad0d621ca449186e906bf0ae40cf42f58e620244556835f0e62024417a83a9031628e21d4c35f0e62024417a80d113150d7e0ba81810e620bb40ba8091150a236c1c580e10ad2136451c86b106ae0a941b4834d068e2bc40e68f9108f21c6c18f86ec85eb1cc404882f506be28e217ac731012215c40bf836b068e0bd41a491e3013e04f42b788db15721d8c29587290e561ba437c857324b21c4444583a922161114549435f8e620244152835f150a0f141ab846f869a40aa1afc7310ae202441be800d08dd062e0c5835f067a317a1afc35f067a333a1afc3c506ae0e7c1c2418b831e0cf451140918316063404842d788ca1cb2048c763031a008c0ba82d701221ca4270817b06be0cf4599435f8a5605ec374840b24b22c64445855d06bd1386394872b02f6172c16b8ccf194e2cc42708123198513861a683c506ae15749e684e10a421bec93883890b3a0c74158879c812331040488c5e85af248c1a6817b001a2bfa11fc23f05ad004644280108e6b1cd4008494ba9ca0042423c847002118b63168010928f4a6400845618ac200424a1c23f277524d611f902e819b08fc06643b5847e0ed23cec79d00211dae3b5801092633d54008480f901e004205fc0bf002124be97380109257404c008432d865a00422c8c23f0b2121be11f886e925308fc850492792ca00423ddc23f0f75249611f91b292474bd40084921a9ae00422ffc23f0bfd163611f858c84d308fc134435b86b6004248fd1730021246e11f8966922f251c0084617847e185a487c23f27f924368d18010920f08fc95048ed847e4afa474c23f25bd169e11f85a68cbf197c00848e7a52e004245dc23f219d22c611f93bc907308fc99c47e9847e4b3a3ebc23f20111d9e11f908688cb119400846458c8a0042138c271002106be0d780108caf08fc856426f84de0042135c26b002109b61368010846b08d40084233846600420d9c23f036506de11f81b685cb0b9400842d585aa0042328c651002109ee13d80108cab195400841b183620042139c27300210b8617080108b2b195c00843f3907200421cfc34d05490e2e1c582ed13da28945118175030206344d1944b13150e2e0c8817485db064c0bac2ed194205d41be912a85db05d40c78a1d24d2332c0bf8b2b03160bb45598cc903e204ac3808cb507e6548464142ed997e05d49348ccb02fe2cac0c58ab3073e33220bac2ed199605d410c42ed82ea00441c58b2b05da272418e438b82ea0dd64588010862b272400842ed82ea0a96a24801082eb0bb415282d9062a2cac62c8375156605d44b58cc9289603ec6658ca11d8e165432990c6854b)))) (q (q (ReplayFast.packedGroup 6 0x25e442482d512ba1b1c4bc86c90d660b7c16e82db12de0d347278edd1fbe3f4c74380e7035611644d9496fa79a25ba4bcc281269d25be2398475032e10ac1ef859e92bb0b5409d828105be0b74424819702b608da424d1e3109124be77782611cb9247e76282611c75243616a85eb93064d3a11ec1a5047a17aa481c371247217aa424c2dd05b60ce442448c7868e09fc1a541a99ac6093c6ce419b84c6066c13e890303da07846cc419b84c609240d4819b03da368a190c2810275060e16f82dd05b62d7c4d6848b093a0c845ad818316ad03fe07f82d4914b25bc4d6450f8a1e430a0b7c16f02f121ee145834890930b5416d884910de08da424c2d50d8e1ca447690b71e5609fc1a347cf811e198c2d047af8f624f4a3a8c49d118d0c861908b5e8e6f3afc0f681e11b251c3674e8ef103ce3622384c7cf18b91876141813a822b36a47138f611ebe39d408a8f5a89c33d6c6d48f5f11463bf21bdc0d5025604b44ca417f8f5e0f9c12d826119f50356270817f131e18743a98197121a13844bf817f131e18743a8812f057626343a989890a56229400c898509120bcc422883f01aa1ba4a3f8abf12f9035600c837b0ada1cb431793230cb61d3c690850d0e121c3406a8559104e4c3a30ec4e112fe05fc4c7890d069a443a270c17f24d2263a0bfc17f12f2138419e898c89c313844bf8193131113860bf8979131a0cf40bf890d1312187403584e10e6e04ba0bfc36f069208ec0bf897f10f622944c6870110920d544be91e301b219648b68170909305fc4bf887b121a4aac273884912fa0d348a4484990f614ac1b78349047622948f180d90cb22122486c90d054a25f2486c219131e243443d831512f124364c68219131e4a6c1ba897891c321b40b847379312229439b898f112f1d4c39591930c86146c1b8942e8e6f0aec4c2887b0cba1cdc4bc44e19312090e2b48423095213842ac850b2402414414d828f048521ee0c0898890bf44f40b8485981b21962424c5dd02e1206640c88ed04e120663b6872d089e0f8a3b6c7e90e590bf63b684d905fa1754438476d85fa3a2c26c82e903691dae227838e8b2f00c421d85971ab5195e360924e814b02940124501846607ca17ec1a109ba136428585010076257420c8b7b0b92195c37d876b0e59090e17e876d19ce090c671476d849e091468d450f8a1e093c3b647ad928e0d7440c839d1092493c1cb87ac90930b7440cc35d103221249c1925e909320643d289468f5f1ebc1f34819a4ee21644a3839b26ad0d761ae83488f5f338c12a8cdc8f5b3e7c72082611d991e963d2887b21711e967128e3504aa380a3c6cf5d04c23ae2397c2551c0d198679a8661049e092470742a983f20aa22a0c54128f5143e3978e3489bf3a540ba8b75093226da176c57105d90176287850b09be01723afce57049e3cea2d8c5b10ebd08de11b90c08edb3a8c70c82611e511da6267906b02bd1d7e6f88def049237da167c6230e52172c657419b859e066a231c463057d08de11b8e3d04c23b223aec2511cc11cbe70c82491c05068e47081a2847f08fc15f47079a760d1a36ac47d109119b61aa83890fe61fec879910b258643ba31bc55926360d22316d31b261e09d22d1c625195d159613c890c8aa31c1c84d44c58aba131228fc12b06ae0e248af87f30fee1544879911f13ba1592279c20510b112d655882be88f71a6433642c3805a0b0a222c2df08890fe623d875e87a30b9431640d781ae1cd215fd2d304e50a761b48d8f068e48e417b82e2834f069c37182e284f714ec3ae41d986ae1e32076c37f1ef501ae0ec806b01da1d6c9fa8569125e0ae439586c91a4e4c741e841d980d6061e3ad85810a0247849fa85690ab24c6c0c3406b80d61d6c1d488191e4e1ca41a58db505b62ed20c3cfbd0e5103b63ad9147032206049fa857101da26644f980fb13f903b63ad819101da05c49fa91e1103213642b48f270e561564364931b123d03b60c880ed27ea061ca2587691411061e9fa80ed032206044cd9405134903b60c88181031a4fd42b8861c80d706440c0818d27ea15c4035861d01da01ac0c693f50ae2061c52380fb14a1061e035875b228e06040c693f50ae2061c0348084830f0afc076835700d61d6c0c691470322023c9fa8dd91b620a2c6bc80bb13162a64546829d0ccd03b6035875b031a451c0c8808f03024fd44bc8a29224628c475d876d053a379a035c75b031a451c0c8818101da01ac13d834d125d01ae0c691470322023c0c0837d1332264403583411b9103b607684f303224fd42b8818703b226c407d89ba83b30d5c0ec8361071107663ad8191228e0d5c3d681d90bea04ac15882b313fa14c40358f810f3e1e943908ad10cb611648c885ed0a921b520ecc12b0f5e447c7c089fc830f0d5c07684f3017617d483887f307f203b4279875b228e06440c0818d27ea15c405d835703b240cc5b78c1116f103b63ad818d228e0644047818127ea15c425a91e10b02147c42f8357025618dc2d181d91bce1cbc07681868e5f1cc473c897309262de22d1c3570eb601942d18dd90516262a31bc08f02e2225c4dd90f50e5e18dc6ee48978f5a366c4d8485f8eb612d48f0818d228e0644047818127ea217c4cd899902e226443978d3690bf1d6c1d4818d228e064404781811d76217c79344f38eb6) (q (ReplayFast.packedGroup 6 0x42c7e741af85d63c3401588891ba100b69be82cb000a2e143ee402b8056078c0f38f61056e3f52015c0b50efe00ac0d783e5005a3f1c854885d1faa0fbc7e78fdd124f1b4411c485d8efe42a4175cfdd0d9a08e2016c68d01c20b0c1f58fd511f23f3a015c02d00560baa0d7c045016a1a34070806f0f0620f40d78fd5058625dc175cfc7071e3b5a0d7c1af056f1b347ee41af81c23d84484897c816b0bac11c868d01c206bc15b8dd1016a3f5442e81f712fe3c3205ac2b71ba20bac0f98e491ec2076c3bf80e10c1607ec8548f0d1f8e23e47e7811107d60a6c05a8fdb149e1dea47cc6cb1fb9217615b8dd105d607cc7b0877f0bda08841498e85022213247ee90a910ba23e215bce490efe020c10790a91faa3f1c07e810b1d0a154c7e741af85d639247b0868d035e37440fc820f1e1a3f5415b81b181fa3a120d7ce4903620bac0d7877f01c23e6410681f71faa3c344938d1292ff3f541618e8b1f8d25f67ed86b51fb9249e1f283ed07963f1a47ccfc700923f6a3bfc08f034225f4493803f0baa214c825877f010601cc32c88f88eff10c4070897d1c920b9400187890efe249c01f85d510a6076c0f984c31f9e374493d896f05263f5478683ef016925f6745906492f3078c4aa496f841a3e624aec29503e525561498f0c928708e449dc6bf26ad199e333933e925f35f41308d608fd31fa43929356921b2c8473c8cba8ccf199c12a825b1c111d769e682e28cff0b547b0408f811e08e2127c023049e3cfc1338e22849f093c3ae44298cfe10a2281d3590a063c746bf450383da140a472cdc31b7a10ec6b1481d8932125c0ba471181321c4223ec3e5220d0ebe23e83af10390b1e163822a88cf082c2334809805e20220b7c56f02dd23760b1833a8ebf00ec0dc42598a0e2ea2128c2590ebe099c1288e1c8ec3082c4a142ed8ec20bb237cc6f70df20b8a455c6cb09a522967b08fd50d2e3f6a442c39d128e0e6c3d24879806e05aa438c2330cb1217635d8c6690930a4c088480d8e9610dc70f8fa68b07160c61f47cf9cae39543478e588deb14b48aa46b18dea1ac40ba450183121402089c7cf02251ffe10887048a7f14fc34d86951de914fe774868f1dd50ad629f854705691f9626c88708f9f425c001478d8d9a084c89f42f9a1aa2a8419e8a3280af028402b82f889ab134c0e684d48eab00c42dc843b21311c7e0fd88788e2300a4442442d873a53ea1bbc6cd0ffd0cc6158823885bf08344944183885a23f20aac2df02aa0814227815b067645845c9872502a5055616f8341067205543878b9306ee5094141818306610b7e9e6871f0e4a1c440ad833b101a08e41bb93cd0fd200ec6da82df06611c4638882388e6f0a5c14d874e8e3f4584840471183ee0f8a382c2d5227d1b2615e82bb02511ae60d081a504e91ace98c85588ccf1e3471546379276312c24f8c2e8bd7113c15343a98e5a1ca438f87628253140409442db87524fd416d4129825217ac0b8412985b603fc4f589ef01aa04a44f286370aba274c99986638f6a2112094c2db13de198c07f89eb01aa14cc4f88701166e1ba438c89ef13e204a427343a189b233c2094c2db13de049408f8129108a4ccc4f0855d08f223744f2412991560d444f7911f263e04a43aa42db87420b6c4f243a98ae2199a16dc9ef07520b6c0c08378874327b44f889ef0e020ea42f580d506f205c40c08997025654841d089e28c6f140433187e50bd605c426c856f08ae0dac31b466783021c121d0c9f10bde14bc380871d107e0e840f889e686f327b406a853313d60de44e9812d0e0645b40b89133263e278c88f9293108a4cac4f243798cce27c42b689eb13da1c3c1bc80d5115646840b8951f13c61ae421388fc86f3199c4f889eb13da03544f284c5108a447c8d0817109b2521c4cb8379172604f4706466793da1cc43b189eb0e561ca40cb8667216e454a333c56f0b961c0439888ab06d6478c2f58347069226d404f81712266069c4f187110d71198e07f81968bd727c44f7870101aa17ac90b89968bd727bc06a8181234227aa280c9ef075305ec0c68997067a27aa18cc7530e550b7e280813885b7265c6cd89ee85ab0b6c16a886f011d0b76419907483370dc41a4418386320d2207fc18127ea15c40c1408f81fe243413f808f24ce1d5c28389930b01023e07f818d01fe0b7c0c093f50ae20b74047818381aa1c1403589551301023e07f890d07520a0416f818127ea0b5416e82db030601ac4c080ab011e120465e8b25077e2aa2047c6670bd6451c6ab808f14a635b20c1c0ff121a0ea414082df03024fd416a82dd05b6060c33391470f9e023c33186c9034606ac055819b1c9d199e36886c702bd17ae0d186c91bf1060e07f890d07520a0416f818127ea15c416a82dd05b6060c8a386c70c7a068c0d5848115f20efc62641ab987602ec57b418388f2023c45281830cce121c61d4183985a120461740ff85aa17ac35980ff0d92060c0d582d504c60b7416f828305021b244b7864d0e1a160c4f5885d132d1c364728c3e84c724bc7e940ff830603fa0cdcd6b04c6357a0c1c27d05020a0c35981ab05be0b5416e86d10d8e1b340af896f032e068c7058183046e058c39b8d8b0336116438689e704ce03ac6af46b385aa1acc4c1828110911ace16a8979109106ae16a895d0d8e) (ReplayFast.packedGroup 6 0x1c1205ec0af1e6602f4063c2051f3102f60d7861f00561c147248099045a1f443e986df0f1602f46e880c70ede06bc0158fdd017a374430f87051c92026411687d50fe215fc36882f109a23f5422b85d71d9619aa063c0410056000401893951f8e3c342038a1880ef01dc05740bd8c3e00ac3828e49013208b43e9878b016a3c3414380c71d0902d602088eb0132392203bc0ad000600c4218937f1f8d010605a8e8503b600ac05e81af0e0a02bc724826b1e6601dc7e782d5008101de11587d30f16025422c80e7015a000460c404183b600ac05e818f035e1c1405a8e85015e09ac799822b0fa21b7c32d8ee10082013c78685db038a0c3c03b83371f3101de0c680770405063e05e80af031e078c1358f3283c702f405a8e85031e3744724822b0fa61e2c063418f83b600ac0d840bd9f3202bc05e8dd108ce02bc05a8e851ec2392407280bd1ba2063c32d802b0b923f54452937b1e1a013c496418f83b637aa05ecf61015e07bc7cc875f1fa902d60c78dd1016a3d844bc81f2816b02bc0c781db016a3e6405e85c905aa183a05ec02b015e13cc3828dd1050e3c3402280bd1c921674140828b1e663efc30f8099045a1f4436f81c5061e0c447c69301037102d60c78dd11faa079c05a418f815e076c01580372962058c7cc40bd8bb602d61438f0c815f0cc47b08321015d02ce22c809a815f3a1476b8e49047204ec05780b5017a3744367804301c600bc04a802b04fa3c340ef88db2732115c3e3878100de0f942678431016502f611c80bd016b04ec11c8ed71faa063c0f080b4831f063c7e38fd51c9204ec11c81e31ba20fb4557877b069e4e6405a41e3827608e413e8ed71faa3924017823900563c349cc87c30f7247ec0d787ff1f31063e7ea823900563e640c78dd1080e08445cb418f9dae08e401581ed031e1dec3be834f0f724e646998f0d03fa06c638281af873a3f720c7ced703da39240718043005e01bc1f2802b012a063c786939911b61f0c22b87b90f0e34cc04781af0ed1063e09d827d047102be0d28e851c92196c7e780e708b2063c6e880af1faa22cc2518fc703623e62007c00f136506c601c802b0422003c16a8a10815f063c6e88e851c923f3c0738459005e025413e8f0d008e030c7cc87910f0e06c47e38437015d06c620683771fb9063e7428fcf1c92039c04a8fcf031e077c05a418f9d0a255c05ac27d1e1902361f5843715ae2aba015c02b036202d4742818f027600ac13e8f0d05063f6c76b8e49012a03840ef89570119063e015808d03c637440c78e49005602d4742827905b21d9c7e384371201078e084802a836304246e8418f83b600ac4378278811b043c7e7402b84723d840468f0d0056078c0f28dd111123f52015c0b51d0a011c7b081b11fb64e643e187c70f0e1e043ca818f0d323f3c0858dd11f9e02d4742802b01c2392404a8029155e50f406183e508ae06bc265418f816a3a140d88fdb27321f1c3ca80470bb63d8407093791c92025406184591f9e063c15b810b1ba10ade7b080b51d0a06c47ed80e10bb625fc9bc418f816a3a140d88fdb008e4e643e3879501c2392404a80c308b23f3c22b8781005622c46e88aaf016650f49d5408d816a3a147b0802b01c2392404a818f056e0b7c0f58b6d0af63f542088dd103120232208c02907da3f1c854876708624df216fc18f056e07ac05a81b129b23a147ed802b16fe11647e784bd098e2ddc0ba855d0af221140be8189223e2b3c2d2812e856f392405a8e851ec206c47ed802b0d3222947e781fb0af60f942088dd112521624557418f836200ac0c7871f1149063e0ed8f610056063c2bd8fd503de37447cc81630119063e0d88f61016a00aca6c818f021637440f7871f1fa9063e0f981b11fb63d8405a8e8500563f3c22c818f18960acc11841eb83ee3e620d8c1b112ba3c320d8c2b7047206c416f8f98836306c4724810b1ba200a47b081e3016a3a1411c82b7005616244b183e512de07aa2c4c77d0f0e031a0d8c2b7016a06c408845538b8a069a175c97f05950ade7ea82b71ba23d8405a8e850b120d3c3ec81e501c2042c7e78e4904721a8416585531f8e17543b08f98856f3d8405a8e850b121f1c3c087c30f0e07940708e49047200a404a8aaf19c20f947e390a9035f10c405740b5820a03f46e88e490052040c0f98fcf1ec2038405a8fc707d60ada05ac0fd1ba23924014810303e63d8407080b507ca0bac7ed81af12a90bae0818276816b040c0f980b5020607cc11c90a90862392407e8dd11f9e3d8407089550d3200a40f18e8b00590ade149829b1e1a3f6c0d7c1e3121102d614d8fda805719fc15880b5035e0bac01540b5816a3f1c0d78dd111f23f747ea86d10d763d847ed8049020a3a12150d0a9036a096486840b5835e00ac15080b51faa0adc175c84903e50a863bf84c91fba42a449340b58bda00ac05a82eb1d0a0a8436b82e50ece0a4c09d42eb835e37447e783ef1c9200a401580b50d1a038405c804302220b943b38ed7027607b42da829500de3f6c3c185d71d3506be16a810b035e1b5c0d8c889047106be4ae802b8efe3c340158dd1035e3f1c9ad82d51faa3d840f285d9016a1a3407082390ece4de40d841af9e1a00ac6e881af02123f540158dd11ec206c40f285b30bb200ac6e8868d0b121f2441e85fb07d2))) (q (ReplayFast.packedGroup 6 0x4fd463a82c5288e225c63c42cb8556060463942c98556064463942ab85922c1c0be816318ee30bc2958571129e27d41658c7109b20aac3398c7509a613dc4e1834d06a215342ca88a68557058c16882cb18e2136463b8c2f0a560b24583856f0ae231e43368bf90ab20aac98d82db0dd228fc39442db82c630bc63b852b05a219b45fc8701073e1aa2168c16313ea30bc1648b0705720dd2165c2cb151a468463b42cb859205ec58342c9867a31da15bd42d04310aae1b58348826304c429693c8854f15fc6ea42538d7e1b040f342419b9610ec6b242038a723d9a0f7c2ff1f1d07ae11982be83cf3f2c6ea83eb1fa5079614a822083c7393ca1f80ef1ba9075e0b18583092e1f120e0c1d7135607040be8ac0838307045a8833d16a5075e0f1831d03ca24842a481d702c62d545a981c116a22d2c907840a83cb058c5a580e105721c140b18b4b06720d347a341e382c607045a88b4b16a614ac471884d0ffa50b40e08b5116a60cf40ebc375158107060e08181158107060e08b4f0ae203ec5a941c196a6058c0c08ac116964fd418e819113560b140c68a411cf2208c5aa879b169906de0b18336822b042c0828114828f058c0eb835706a60d440f18c2b036e0a94070800d0382242c15982bb0aba2e4466781c7088a033465e8c8d028e4d9432d8841072645fc82641e3867a075a0dbc16303ae0d5c1a98c2b144e0a940db890b123a1e9a0ebc357199a03ec65281d7144206dc0d841d782c60d5c66680fb194a0b440708189156e04ac98f911f0fee0a94a1681c11fea05d40e380cd12a507060b1834d0382003419e890b144e075c0c48abc83af45a43d441c1999a28840c48bf3156d06de0b182b901c20d441a382ef06ae05b40068197199a0b448b887f50fce23ec1a685250de61aa437e888f171a0c220d8c35106c506be0d081a50161064e7d28faf08761d2a0c7c28b08e1058e0b188850326058c0c741938e561eb40b189470e52194c32180b10fd20e441a38119216e1b8c37d81250476075a0c7c947072e4d5a0b1c9470eda23b44a34155800218c407f869d09c103fe723825f0481039e04a88da818f0dbc1a440bd993a01da058c0b1269e0fd2058c35d016204ec326819b114224cc19d40b58ade15a40cb40b18a1e0fd2057c5590692142c95d408b9b16244434040778a361d3a020c5b503c217f200ec193031a00743ab80fe803b1cac00e812900d64fd40c08571013500760c081c10cf60e9416a801c805b011c155402b86e60312007ce1304a63be2000c02d000201dc016804106fa0634000800f005603fa020c0010d1a00b4007802b00820b6c1768fdc80830104000c0011fb6022c14c828d03e5026e5138969134d022e0168319005a15c400780011fb600ac1c5818f06920d8c14186c91ec101de3ab8fdc8083000433d8fda805b063c0168077001e00047ed802b008226841b7872d068e0d2414d8670808300047ed8d411a86189c02086b91fba1d8c00780011fb600ac33b872d0dd21be44704077805605b40808f98808300047ed828d05060d22016c72d02aa3e62007c00f00023f6c13b800f1ec23a140728e48801f06bc0008fdb005a39240718dd10082081c0078f988083000430e8fda805b0a3c7424029831a04ba007c1630681000601580af0002003c0148041005900a60078001015e00ac014804183ea06c2014c04100523d82020c00f000201dc7e78041015e196c01586d70db222c40fd8dd10ece39241ca83a71f8d00a603b8fcf0d32003c02080af005607ac4dc400f800201dc7e780af1e1a003c7b08699005200b40458dd11f3208344bf408b9e1a00a40f180ae805b3d8403b802d1f9d00a60078f6100ee3f3c014802d81e63922014c0af00021d9c7e380771f9e003c7b086990082196c01589b90dae0bd445881b71ba2009c1f58908801f000401581b1000202bc014800f1ba201dc7e78209203225fa014c00f1ba201dc7e780f11c91003e00080af0056031a000c0771f9e02bc0158e49001e00040788dd1009624b47cc4001801e00040458f0c800302bc0148dd1006e003c72480771f9e0104015800104d6081c79994b100b61e1400182d5031a10c426f40019c9201dc7e780411ec21a6416587dd0fb61b7c3c393950002001405640299c9201dc7e78041015e00a404d8f0d01623d8434c8909005a0f941f5843121523f1a058c0af04d602d4799409b801e022e04582871ec1022e00782b103c9003e72480771f9e0104057865b00563a1404a845901ce236c786800f1ba2010c60c8f3304d63d8434c80b1177e026a007c1a1006e07e40074077817a3d8403b8dd103ce3e6403b8dd1017a3d8402080af0cb6022c10681f7114a3c348fa834f0fb20baa045c479287a0104015818f135a02f423c80af0cb626dc045819701aa14b4179884d0ffa0e141a8833f23c607bc15382310b1a1cb20f7c2930689022e020802b02f6022c4c841e781de39220f2c29303e5063e7ee839b1f3101de05e81f3017a3d8402080af031e39240f28f0d0bb63e640f38e85272e039404a87c30f0e01da0f3c02b009624b20f2c0af1c9200dc05e8f610082196c01581f928fa0b241f284071faa22947e385b3273620f43f08b9505263a120c7c0af031e078e1058f98831f37ac05740c7840e06c205ec0af017a09ac01581af018e) (q (ReplayFast.packedGroup 6 0x66c0c481c7032e2c3a0e3c19b067a27f40e3812318fd071e387819b0ab61ecc0e3426794620cf454a41c78d4a0aaa0cbc123227a2c220c7c3510711053e0b1819681d30d541ba836f12e1031e1218f2701d102fe074824280d7058c12180bf018e063403587310302071c0c882c910fa099c4fb814f0cba0aaa0a7c163048602fc063806b0e6206340c081c703220b2443e857106ae39e4a2c89f7010a1a540c740bf838e090c05f806b030206346448b0f152a0d5c1b0942c817f090c0a78243038e02fc644819b02fa05ec4fe8a950c82403a173c7fd285902fe1218731017d071e1ba824305d6031c03581c7161a512c17341c784860bac063818d03220dd41338243038e0b14a2580d4838f090c947873118a239e44fb8973038e29aa175c37504862c3c175819b00d606440c68c8913fa2a5416290350a3e27dc600885b038f196c1188369038e17aa175c375048615c40a742e780d600a2133c569048601ac0c88181031a26645188b0d058a099c1a6942d161e1fdc38087cb0a6620fc57486a90bba0da43748b0924721cb474f853511fa45442248cae84cf090c15288e715d20bbc111418f839a108c254850b1aa2063c68f424382c6090c0cd826705ce30e40bd817d14f6278c29682eb186a238c422883f05e21ba492c8c3685e3058c12182eb05ce3422175c1630486066c17382eb1862099c0bd8a7b0ade05f44f182f3240e211441f82f1186e14b461c92590dd21cb436285490d8e23b433342f382c61d441d087b085e3058c121819b05ce30dc133817b14f614b40be89e318721ca437492591116442c4f090f10f610bae0b18c37048644f40cd42e782c630dc0b182e704ce05f412182eb09a60aac0cd88af02f629ec903884122fe15bc49e82f117d21e5c5c980b90cb616a422f8c2d083e156426e8d190d0a1452178c1630486066c133817b14f6198c90342eb8032099a173d1a504cf058c47b824382c6090c616818115ea063453d83bf186d090e121816303022bd40c889e327ea30d449e82ab0c6e099c61c82e7057a0c643a9862f0ca6190c28d87470e9a196c75042e782c6099c61c82d38ea6248a133c1630322278c0c08af505564fd461a8267036205ca133c16303022bd49fa8c350322278c15586370cba0af45fd854b10e605cc35383510c5e099c13283490eda50fc1418ed8829f03a4063814f161d031e169818902c60b9c39880c70d1a1d8c0cd833d0a5626644718845107e51c439440c785a61cc4063809085cf05ec169c16305a6065c0b182d30e62066c173868d0ec60bac8f180b926e2235c15542eb8a560bac06a8a6b058a19b2175c52b05d619b415d837485d71c044ea900f108a20fc8ab42d383360cf40be81630e02066c2958731018e0b4c3b187290dd249646bd888d160a1ff4a16892285cf05b4169c1630e62031c3b18b0d018e066c295872902fa1ba44fd92591116139c885835513c20c749b883e0829f058c39887630e521ba40cd814f081632220a7c1630e62066c3b187290e56172c0a782df001a31b424a82b518020da482a414f8dd2102c16982c513f903a60639185017d03662b788fd23c602849e68858818f066c8c2814f01d2031c1ba91710ff6442c4f084790916349415540c793fe4f34063823b05ce0d544ea91e301b2473c32c817085cf50641ba414f82c6053c07480bf03360b9c4cc819705aa0bac39489310e5a2cdc09182b90d8a232c58486f31ef10bae29586e924b2222c885901702462c22173c0bf05670cf40cd414f817e053c0cd40e9817e066c074909d029e066c05f80e9213a12dc380833d12a62c142ae818914624ccc422883f203a1ba4394872d0d5e23bc8b68b09024a047c16e40e9817e05f40cd80e9029f0cf458840e983361c0419e8953160a20ec44c86e905aa1ca4498872d0d8a246c33340bf833632341738b0f01d202fc0a6c18913f902fe1ab83c5029e0aac0a6884109d61c8490f80b90cb6300423780be829b405c3d38c7f03e231b2074cb0f152a0d5c0cd8d23103e227c39d865b0ee63004408812b0a5a0b4c0a680e913fa054c63687a9108213ac05c856507260acc5b742e7991a066c165817b152a14b458a8c0101a2478c4fe80b906ea45c415c87fb0cd2442c63682f305ce122c15542cb869a0dd20cdc16318660b2c585819b190a03ec6348153032d0b2e1758abf02c60bac619819b230a05f410c80190556134c16582ed867622f2175c16305d62ff461980d113f20dac8f18c85190e1c040cd8a910a6625441a4809f06ea03641a682b90cb249ac35442eb990e058c619819b15220dd48a9817d05de27e415c82228337058c6428c3302f62c2c0cd918502ea06244fc8123058a31ec3a082190de60d343bb87e3062d088e1aa812d0445066e64382eb03362a42175cc8706ae32140918c7b0e8217747dc8d9682a70bb40a982ea85db00340ba82df19090bae00681891522321c0cdd44b1909054e00684c312560b541b8819b0cf608f40a982f50c923ad216fc33d031203ec5488c6902a61f343cf911f28821fdc6438389057608620a9c35706a6321c5fe82191d8e2e4c14e891b0ca6054a16dc35706a6322c168d16106390b2e47a8175091a27e2076c0ed1fd50b2615c82bb13f50aae63b8163055631cc0c68a8d05962c1c0958c2f059227d44a780fb18ca) (ReplayFast.packedGroup 6 0xbde18a89de84d3074c15241c783a6071c4908a22848f0dd40e9c1c7144622e41ae82471c7219d41c389df06d20d1c17b830701aa0cd409a857503a6181c13483a8860f0d74123838713be0da41a382ef038e0d3445c8a230cea289c50f8333134a4dc406c8a1302e2405c86688430dd21f9c3968b37060e18bc50482571e010e1e45c81c714460d7433a8a27143e0e1c06a834d16290e1e45c81c7144619d45138a1f02f6269490f88410951091e25580d5048e071c5118a1f06ba46145138387162a26944ef93c5096f03640b844ab848e071c5118a1f06ba461451383870955091e1a6835c838f0d74261834d096e071c06a835d13be130c15d8805143d071e25b868d038e091a261c4c306ea2692261c4c3054a277a261c4b701aa0d7445b8a1e896f1a341238219143e12a442687fd285a0d72254d0170951091e12380d50952287c513824701aa05ec4d282ed0ab6148493888cd13bd12ae0bd89a48953048c0b84247944e0bb450f8a2306ba050c2558247142612242549207017221048f184e31349091e0a182ed048e12aa254c489178212a2255c9df0956053c1ae84b70e92289a25bc35504863e8a255c36f029d12a6420920689470a6c14782be8193032438844978a76104a0c9c80d032509de10b81b682c709dc36b410182c60402245c1630f5d02d60b180b4890b058c46e446f82c6480a231c1630a01117e0b1878c8753058c1d441ab82c606aa094c16302510de60b18378888b058c386424782c6091a20fc1630e1110460b188608817058c2cd43f982c61c6a1fac1630ae50f860b186b087a7058c24243c582c6192a1e0c1630c790efe0b190a6874f058c48543a582c61c9a1d0c16318510e7e0b183be873b058c382439b82c631121cbc16318750e560b18af68727058c621439182c62faa1c0c16318810df60b18c3e86ef058c49f435d82c627ba1a2c16318990d060b18c46867f058c625433b82c6313a19cc16314fd0cde0b18b5a8663058c57c432f82c62fb2190c16318910c5e0b18c548623058c561430982c62d8a17fc16314f90bf60b18a8685eb058c54442f382c6290a178c16306810bb60b1876285d7058c58042df82c62bfa16dc16315f50b260b18bf4856f058c62f42b382c63182133c67d05aa253413386bf0d861524155c7e90e51099e3ad82d51231090e0b1833a83e33a2c11c419b8c9a3a2c047415389b20bf4852414d88c64d2a098c3f9126e1a3c1e940d1882e01aa063c5950f4502fe40583190ea6172c3994085974e01aa040d13b0d8a0742035c0c7017e020464481630102090c0358c8b018e066c0428131055605340688b0d02fa2afc47a84d502f60bb20a6c06b0102322c063819b10360cf45864131810201ac64580d100322c32068c2b3018f058c040806b018e322c0c68181025e3224586819101a20aac1df8c6b039a143444840d18486031c040818d025e02140c08b0d13f60b2405d80d11b2a17d2068c0c70102090c0358c8b03022c343a982da818f058c9fa806b21d631bc0c68a97191a0efc0358152810b0864040806b018e322a040c081279a0864042824301a205ec0c48999069a05ec0c6819b010a048c584852109ee090a068c0850102034451882ad033604c40428b0f0102053426289e1160a12242b382aa829b19041214131826204b40428267133103460b1824305760204068868d030205f40cd8ddf1036135400c82ab09120cec3758f4c826303440428ae902fa04c40cd824301a227540428ae9010205ec53588b5201d04c6068808503022ba2042c0d1010a04c44ea81f101a204c419e8c008263021412182b70fda04c40a68a948263090c15b835302620aec10c8080856f0b7c0cd408582da020412182c505d60adc1a982f10336063443280850fe641c435e92b90dce0aaa178c243065e0ade175824301020344535818d0336128460089e1109a1ff415b42eb8256099c16fc081032f4f34156408180d602040cb89fe810302040f8c1910335065e121806b0102066c0c68a97032e03446018353058a0e2453a8c8c832f01ac040819b02a70604588408180d6054c4ff824301020344601832f06ea2c420a9c2430ae201ac0be81971621020603580d11806090c0408b1102a6066c3f68c8c82a7090c035890700d606444ff824301022c440688c0306a60aec1c087f30fea41c440a92b9203602e42a3854f1aae53d463790510a160732040c06b04860aec0688c030102066c0c68a97191a04b4299919d00d6241c121408180d6090c483806b048605f40bd89ff01022a5a068c1f1032201ac0a981f101a22c440cb824284cf1bd40cd41f18486054c0358c8d13fe07c4588868d06d20d8c48391710fee447c133818d0f9a2a5a133c163028e3d620f8c16300d6054c4ff868d030205ec0cd8a97201e211441f911f191a1d8c8a784d6832f0b7c64641539672066c55f8153032e07c44fe8b0f02561bd20f8cb3903360cf40f841979672065a0f8cb930cb62ce40cd852b02a62afc121868d13321bb416288e326462114317883f0e5a1ba41e086f5032d054e59c8abf033615b45c9865b02a614ac19e81891462468458484db03e223f4155841f09122784420884522fe447c695415396722afc121819b161e054c26d8c7f0ac6062454a4197957e066c0cb8266838f058c2554197957e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc03684d90b9a3a2c0588115058501de03680b70b9a01240d282810c4a4f542258449077201ac073801902c609fc1418077012202d447e40e780da173402480b727aa1124225828109b2038413e828305b21d9c2ac8ce901d233d49e58d4501ce3432036c5cd00da00f41e64163893e373407f849f1d01055677c824b1c2501b6036844b290504a6647857f269d04566748d150496340207fc0eb01c63912036d483016e012474584491052008c21883e50162069414083a1122a142c26e8cd519fe339c679841b0a2a01b42f2812881d334fc6a2845919e902de16a80488153106403540818afe0bb2024c081009202dc0cd80d8809302dc040800102c602a4074819b000203fc0f980e1020a045412f81b31c8637dc7098049052a392a074c0b7010208e40f9800103ca24a4074829502a9079605b80810472079410681f702a90796040800103e6066c0f280e8833708e42e487d6816f07c4040c8ff0c4a02dc040819b01b2173465784490406054c1f3419b9236066c1f38cdf2165066e04080230afe493c1f382ed06e208ec1a39061121d020605b80a9033608d4264825300d64d5c8548080846b044414d86da833702dc05486c501b204440cd8293019902de2e18625015202dc035823502220a6c11e824500460bb40c880a8848b02dc03580a90c4a08d408880d3048a250c3058838848b04d498d8d4b040508d62e186c1097a32ba05bc5c301520f9405b81110d82008c11a8ec70c1908d631286c10b8632bc26082ec83cf112410140b7816e02a41f285c3053608f40c8823503361afc8549356816f02a40c880b70b860a6c11e808105da079a05bc1050153006405b80a9218e111c12282bb0407156448d8cde8153431c00c8245057602a405b8203057e337c15642038032091410182bb9a3603bc67342038032173c15d85ab04060b0e8628cae8407091410180b68577006405b8245249e080e3628202848b02a405b8da919aa335c6b28163048a00046cf90b3055b11842ac425388961b0436284bb227601aa123c68f1ba63c3c75e8fc881d303a47b1869d1fad07462d78632838f42f49ca41b39c860b0c72341639b52097c6b240cd8222058c2e68aa501a64c6c88380cd0366337c2ac417183360f443288c6703e502de0b880b7076d05c66d48dcd01e63592047c1b5079e023a0adc51b0e6d051e2be9094826b1afc2e185a28253077c685408184a60202074c6930d1e3d7a06cc41703a201aa06ac4c900d503067e484371c95006600c81c6813703041408cde803b0fb403540198032063406a853301b20074491859505d215fc22a88a70dd20eac0b884e9106a41143bc888309ad007606c8019031a03549e682ad025214cc2b8801d0716060404d870101d20d8c15288e706a20dec43482ef06262cf43f5888111362272074ce790f960a944ca40d98032063406a93cd055a15c400e818101b201ac0748135222605c40a392b506f648420a3c0190ae200749e682ad0302063406a80d900d603a409a87290afe14ec1c58129057615a43ac882707b2444c0b8872d069a1bcc6a38f651f3a245499a839c826b0e2c09482bb013639e43e5899b132a0da491c86170da503a63748019279a0ab42b8801d071604a415d818d01aa14cc074834d0d5103a69e68019055a15c400e838b01d204a2096c4d92061036600c93cd055a15c400e838b02520364074c4fd0576063406a8533048d03669e68019055a15c400e838b025244d4173888c80334f3409a856f02f6035400c812901b201ac0748243256a04b40b888fd02b60d347cf82ed028e0d441a480a30719051e82c83850dd21fec53a8b372216051a0adc3750269051e4ed8eaf13ad03a600c80d506d60d1c17780e9096d0516394893105d903a609486f3234228844c388830fce0b2c18540d98032035407491e306d602e41a382ef01b205c4379944d2342281451087010e46495c4c38d97100e196c27d88811106222c2a1946b22fe1f9c4358a0f061a05143b2845d0b821292074c019025203542998243256a04b40b8812501d2051c0ad883f203a1ba4394872d05da1524363816b0f49056e26c856f279a21148e1855d13ae461c1c641478a664a4c3da889b108a470c2a2855d21de0e9a074c129144203a44ed412da342484409689da803303542b783731bbe006455f8707014618ac0ad81712342051a0add3cd1b42049428d88a90055051e6f188d913b61c0c09692110b1e05c200cd18506f20354035801902ea051c55f89da828f498c44687fd285a0dd200cc06b230a0de406a91a102e21364a8f84d501b2090c00c837514220d342418f94826b053c23183351342048c0b886f3026a276c381873d110241c480d8547299104d60a78335024605c423189a1026a048408e815b06ba1bcc2928a21028e365c7dc925886bb1c3c4624335829e048c42f43338b2a08e218cd45b00d50c1e03c806a85ef0f5c035423585da008a0dec235037909a629d806a83a70c64317880b0dd21d4ca6e83890dfa1fdc3fc8747107e3b7c32d87170d4e17bc23c8c1300d5071e0e381d3144e22e415641d383a6071c1ae8357030226920e9c1c70302074a123c34d2339074e1ae81c7003a288c0e982bb069a063406a838306c226920e9c1d3134a06040e341d3854a0bda0e3c1c7144e091c4d281d304d2) (q (ReplayFast.packedGroup 6 0x1ac6bb83ef07d235d2019cceb04c216fa011c023006623b486340338b2a245a011c10f004300840118940805b3dac1f68f72804725ec010c0231d160084172802d28360f8c3058170805b00b43964021832200b4228842500663a2c011838f031200fc2ea82e1022207cc396941b09da049c14d829700820e94370825900421c4a020c74f05d900ce395802d8b2a00fc0b54023806e0684085802311a61154228838f084e020c03986592149008e08481f311da1652007c00f00da01dc31f80b7005a010402180331da23994011804501b24d2c2e180c30cc210dc04a80e302c602ca022c03300ee010403680431cca038c09f801880470104036804300ee00cc73280e300320124087802d008201b402180770066399404a800f1da218fc0248ed307d610dc14180231db21c940598edb0f2616f49194033805a01b40078049008a1894037807104fa0a0c08780d90f7610c47ca8f9300663e6a038c06f00860104036801901c639ea037c04500860104036800f009201bc00c839d03a2038c055821303fa39ac4518e8280df0124087800f009203640c4842d00450116020802d00ee01b4024804503da077c266839902a90116020806d008601dc2d880e30032092c0078f2d0b8218fc024808d021e4d2a021c04100da003c03b804905020a1c25186610086041c00c839d0156011412581551e5a228c26682130a1d01160ed80a71d4a3a5c30f93a30f8642bc117404380ee00b40248281008202dc036800f01b24d2c078801905b202c445d40418092010c6fb82870092010c6fb82811c36003c72180771c0a17040cc83a300da18fc709804503be01bc72383ed0bb20a3c72593a309fe187c3e187c70f92200c3d58781107a162c03880410dfe4ab2037c06d00ee381470981df008a01240218df7001e390c31f84a31c96176c0e187c70f0201bc05c839c80df0384083806f07d63912021c00f1c8601b4024804301c20e7404b806b07da02e472340c38162249204bc049008603841ce83e5012e02e61098e34812f012402180e1073a01b4723809710020d3c4258e1303fa38d204bc02d009201b40078077016e390c702804301c20e7472380971c9a172c07f80b911be10c4a628caf076a188c094409783b638d40fe8e1327221f0c3e48803107a162c37980408087012400c810f001e036400c8e4f009206242168e34805b01b400780770c7e0124000813b018600b40af83eb012e0a040cd8042812f000409d809701e221fc849882b07d610d46568114805b01dc0368049005a043c09d801901c6025e14081a2805b06cc00780770002030c05b806d0c7e01240f2802303e20f9401680e1020e010e0d180431c0a04ec000827d0506384c07481df0f824e8a016ce05027600041ce81db03fe0a0c1408e1301d2068c0168097274507c605b81e5001e04fc35141e5836602dc02481e5098e0b6430a41e580ee04ec00081f1009106ce00780770002030c09d806d0092382c1f6806b0366079426381f183ee00620f2c00f00ee382c036800101860fb409d80b703ca01220d9c0771c1601b4007800101860fb4035813b016e01240d984c703cb008c13e81e4836709f40d940c39c8609947684077801e0124061804900ee0e741028e3480ef0124036807703e217fc007804901b207d41ce82051e063e5c00c80ab11463e4a0fac0e1020e39fc7418ce11cd507c6036800f0092038c061801883d30b6491a41e583ca390c7858fc503a2038468941e5821e0e7414182810366392c6fb8e471c261a3c01641b3850200640d980e31d7a39aa0e8c01901c60a0473f41b38032038c1408e82803f007c1768593017901de02481f5073a043c024800f0bfe0362036c07700da144c0078049018717fc0d9407780da144c024839d040a36e2036c04900da01dc1ce82131b7101de0248077050235cc036862504fa364c02382831ba61eec2188d65012a003c6e5803101c204fc6e684590186058e4ad8790827f043c024406d8092003c06c813f00920b640ed800f1b96373c2d98077009235940188019015609f46c9806d0f86200c1d983e51baa012400780d919ae335485988f280ef359400780490002090413e8d9300ee373c0b181db050601b41238dd30f86186442781d08367043c06c41638092003c6b2800100ee036409fc10f073901de02482651b0209f46c98209073a0a0c1408dd31ae615dc0878dcc80db0a049c88d72801f0124036800100ee00641ce813f001e35940f482651b0207d4141828103660a9c0b1400f827e012403b806d03ca08d400781f11c8908d60f2813f009201dc00c806d000207de13e8283050206cc0b181f18afe393a0f2c077003203c407181e5027e012403b80190502058c2bf8e8683cb01dc00c80f100da04fc128857f049d04fe03681e51d1604ea007c001073a04ec0fa800f0412006423c819b01e20a3c7238e4b116604fa0f2c04905aa012403b839d003201b4000802304fa0a0c14081e503e2038c7258e13005a1a3c7238209042608da016c1db005a1cc417641f180da3a2c0d141e580da00046b282651d1636020d9c19b1aca374c6c985771ae5066e07580f11bed058e6e680ff1d01045614180e99c96099476c4077807a012403b80e783124ac4463407780da012403b810f114e4814396407780da0ee4a6a406d816e) (ReplayFast.packedGroup 6 0x10c0519357014f183c76382ec8147007c0ca82f10f49008e019805d0b8618940118cae8087007c02e80430146085c3d240a38066007c021817f19be01740c89357057e04d4859862506da170c088815b05d9010e019805d003e22c41068023001e493c431402d882e01ac02180a3005a36b2051c3e907de36aa021c417008601aa010c41700d6003c0518021014e0fac6d782551b0d029e4b38f6c8147105c035800f0146029c1f7895f0059029e4b2800e81470fa41f685a080bb00cc00f891b057e4d54312805d00d64d5c051810b0d8a003c05b807107da029c49740b78b9a112c65740a38066007c48d82bf02fe064402e806b26aa199c1f480710146044414980d303ce033429440a7801e095412d8d5e8147007c48d935500ba01ac33383e900e200cc0bf81e7184101c605180710e5e38a2051ce431da2095c7ad404f806a0a44027834702321bc202ec91b003e05fc15f8cdf00ba12f411d84b30c5a156202ec05d003e246c15f803302fe08ec20b811101a6079c316820280bb007c48d82bf0066337c0bf823b01fa01f403a8559014606441b682bf0476009402e935681471934258862c80bb04648a082ec80873dcc6d783eb1ed900ce00f90c680433b9c12a8f72803f007c010891b029a04ec05888e906920d2c1b49004803f246c13f834705060b54010801f0e561cb40af90b70afe2e4c176401f806609fc1a38119050209f414182d50c56028c2aa8557034a008405387250086017400f810f09aa42cc1ce86170f76520c10f930302f2040200fc34702320174007801f1c120c1472d405d821202ba00fc34702320b5406c801905b2042400785a104c23a6405b803d1dc6338402e85c3003d02de05b802481b30384057800f01d21682057c159006a21540a74043814e00cc13f834702320a0414182d50c56028c2aa8557034a00840c8857f003202bc35987bb20aa0b7402e85cd006a010c2d080e3003902be01980a70afe0634392827f068e04642aa8021025a02bc06c812681d309840718e6681b300d4121891f001d02be0198557039a06441ce8019034a09fc05f857f031a0d1c08c82d50c56028c01082b10eb2049c13d803500d6003c2d08067025e0d3405740a780660b5401082cf088e098a019c91b0502045407f827f02de053c0ac811501fe029c312828104fe05bc13e828305aa040c0d280d90e5203a40198101043e15048988611115503a616a83a081b3029c140811500321c9406c80e919f2038c67740e981d2029e08a810301fe0084395872d0eda057c053827d04fe0a04229816f029e0404a0d8159080a087a08ac2d9020700841ce8103021e042400781e9006633b41308d0482070e74010872d021e16340af40ff8ad203fc2bf8819006503fe2b4872b0e5203a62e587e50ab100ce0108559006634f205bc289008102be20582f5097e0bf2055cffb07da3fc202ecfcd1dce098472a4021815602dc2b484790042108c0578283050211ca010c05d00d6008400c849f015602dc9fa818d025e019c0d78487056232e419f80e904fe02fc0c0890c81d302ac010839d0162081410380e78352003a05bc05d00d6008400c849f093a0b540ba40ab80ba008405582d503b902ae23c8181015602ce13381868157063402e806b00420064249849f05620e04653812f163239e43b88ca880430424007802105aa01740358191015605d4247834d070102ae248849b069a0df2010c2d500ba11e4084800f03220084058828101560d341e940ab839a108c46a405d816e11e402e8e8b0155017605b839d016611e405881a5050209fc02e921b068e046407380e9018a1bbc378814f00f2051c81240e98c520484284853b02f2053a073c4790166017405880b7073a039c13f834702320eec90d86530502069400c850507b208040d3807f0e5219e422f80e91bea03ac6b140e9801e03c41308d7e80bb02dc0598479073a039c0588281077a112413e827f034a08ec46381190de201e402e8b450ab1039e05883bb08aa1cb42e88283118e42dc0d383d9087902de0598479004202c40d28821016e115401e80e681b3003c6b682611b1902de059865308f2008405881a5104209fc1a3896b016611e401080b10506194c0d2890303220b5417640b38166006423c8109016e17fc7458416816f02cc00c810908f2040c074813b01b202dc98d40d981660064084810305aa0362074c0b300320b5423c80e90c460362074ccaf0f763d2a06cc00f0322488406c834d07ea122423f837c81b30d341fa8397092a0c82047d17908f2003c20b803d011e40b41a681d68167038423c82b105aa02cc0b08571031a14ec5b281810186104406c8b31194e333c0ec8cb881b303840b08571031a030c208812f01b2120458c8e79074d036664980fb1641030e24c848d192a2a641d38b131cf20e5a059c479018611e405b80b2818702dc16a887b0173169c2c888e907ae413c49289350d1217342e58497075102ce07080b3027502de1408283209d02ce1eb856b073a02ac10382090542142486b40ab873a081c1048416814f1b442688281050651ea00ece531ad2395420b801c812f12bc035408d8a6222b42724077910e2b1c19e8b7880e3096c1308eb680df36dc7a280ef1c6501b629e806a80933c7c7398f4f1ea60b1c7a640458bc6177c23a4043882e))) (q (ReplayFast.packedGroup 6 0xada026c01b003a003c3cf8b3d056e013415980910e0204bc09582a511ce0d8c18e82ef06a20c4a026c053223e2114070812f0036003c026857105a61042026c00f02ea1ea4903838108f2031c1f0401b803a003c00d8091025e0134040831d06a608c445b8ccf01f629d40ea83890b2a0ac40f94081801e0a92026c01d001e023c00783148037006c3a9800d80a605d400e833d001a04bca2f8ca6805303840a7401b8e5200740148091025e006c02680e1067a333c3b9818b0639013600d8571005202440a7401b8052007400781750716248c048812f0dd2003c026801b00d6020466283c3011d0206007894511ce0a94802401b8ad2541c007872b0c8a006a026c12b105e3fa41ab855f1951006e007801a8053003c49186e9003a013401480810a5622548e18845107e51fc1684081a79a003c4918175017e0d440ba818d01f604bc4178184805301349e686e9003a02040ba80bf19860d44417802881030134374886d198501369e6800f108e1a1403c401d809e0b7c048812f1666003c59885330e0202040ba80890bba1c6438e8b290dd217b44a5804d1d3e1cb41748dff003a0084a2d931b069609cc17782b10446023a044c091025e003c044808f854a0c72044c88b10d651a2040c08101c202442b8814e810302440978b31001e00641c5819105da051449186e916321574a454079801e0cb439540718156379a037c00f0c75017600782e880af12e40354053801e0864048404f801e0862015c00f05ad008e0078230804300ac0278243036a00fc1c78205037242a40a980390042535401183fb217e003c1378549048608140d080530aaa0132029c00f0cbe4344191813d07f25252011c00f0c8a14dc0d090dd0836001c23286f90a22015c2ac40218ad200ac0da803f071e08140dc90a90a6e054c0d080390042230c0118006804315fc2b481b5215214dc015800f009e090c0a983fb004211e40c88019007200fc1c782050342211c4188139217e08cc0f1806f06023e146f68f410192398a015c1b500a642a4015838f0baa068400786030dee0b8c232805d0379014e01583d500ba42a40da81a10072003c1c7860b0c06211c1d0872d000e23f40078645014210bc06d80a10cb100ae0da81a1001e00ac423805d0072072c1c7402ba17e175485480390056096439681a1001e19142a4851b010100ae0da803f2152017401c800f0e5a15241d080530afe00e401f81b521520174396800f0a920e840158053801e14dc0d090dd083615841ed8119004a23f40508007800e014608880188057003c2a481b5007e068485483fb21a2045c015805300a20092015c1b521520fec868800f04de152401f81a1009e01c401c81b5215214dc8c5805d009e068400788fd071e4c3c110801300560ca40e7856080e333640a7941d026d017601f85d510a6003c227405181420132027c1230369013639483a111f900e60ac801d29a900ce29f81e11e2e1a3c78c4021863e44da00ecc2107fe00e44e6801d217e0084019808305e100ce9e6800f0486197c29b80b509ea434410881eb0271008629b84d9004200cc05a8043860601347db403380ea003c9e684d90a9219647dd81090742418c139402b82fa4b42010c0211f764f340078075010613642a483a10cb2042483184b480434f34007865f0a6e136405a84f521a204e4831844f057d007601c800f0baa054c0da90a926fe0074138826f00420d6c2338079001e152401585690ad60584697402b8032003c13880f50342008e82f86588043003c00e826f04e242a401c8083096900760ce801c803f1a1c171401d83e642a40da81a1001e0e3c03c8870801f00cc0078879003a007c0bf8cdf057e4d5431280210cce00ac0218023195e17342e580711d3e0fa40358f512639008e00f80430042199c15f801d26aa05fc00780230ca6080c155804f0afa112403883e900d6014424b821b07b20a7424240438056007c0108667057e08ec312836d001e008c021935722a60dbc02e865305da02f417d80ae80bb008c0ee816101ba02e2015c01f00420afc11d8cdf02fe1934059804306de34943594021803e008436293568043007c15f823b06da003c011802100561344021836f01ba00d40624043801e008c0ac814e8057007c15f8625004232bc2e5857f0e51008600f8042803b007c00788b11276007c00788b1057e189401a81590b8632bc0bf836d00460aac11d81cd003a0a6c8be87530056053a00ec01f001e22c415f823b004608f400e808913b2012c06f818108dd007600f800f11620cac13b87a4801f246c0078023003e08e415f862500ba32bc2e185cd004200745f784d126ae141c44882ec803b007c48d8239057e1894007805d195e170c2e680210afe007202ec01f123608e402e8043888e010a02ec01f123608e432982bf001e008c00c8613053608f402e82ed0039017600f891b047201742248021057e008c00c8613013e023c3298cdf02fe003c15581810afa024c04d81bf2995023e211805d9236007c021c17f040500b62e9872c803b007c155872a801f00cc007875b003e0aaa007c01f0046193402193570d8a1afc3238019001e199c01e808f0795003e0078019082e00b415c825b09160072021c6470fad008e00f803300ba008c35f82aa8047007c021823f0066007c011805d0b86) (q (ReplayFast.packedGroup 6 0xaf434b8d9d1b8a37246b1817d01ca02642bf8dbd1ae216cc23480dd028a10c4219402f800a370401780311b4e076c6e1869d001a36e412e8dc90d76371401f85e710ce424c1c78dbd1ab6358a01fcdc31b4e1a740068dc90d76371430c85d7000616bc6dc825d00ba038422b86350cc900c62bf8dc8805f37046d38dc30d3a00342d78db904ba372435d8dc50c321dd46d380031b720dfc6dd8d6303e6039414b8d70800b370411c8da7000a0034013c6c51b9100160018d6301ca35c434b84a31b89000e0018d9d001e00146e1826f1afe070c6dc4005805e369c0028027001900be017810f1b7d00be0018d9d001e09b46e18005001a1a4434d8dc5034e3702013c6930d3a371404a8dc0800b358c00780031b3a1a34002826f1b86044c0018d9d001e00141378dc31ac610c421c88e51b7e175401f805501a900160028027024d001616a82391afe369c3468d63001e36447c58dc90d7e1abc6e08dc50b6a071c0028808804f000c6ce82d5047218946b18d7f005e369c00780270f7a1e2c86982931ae1009e6b18db9104a0c146e08dc70bca154a001c00f044a000c013829f0691009e112802703e6358c0018095057e37046d3844d1b223724357800d0d4236fc0be81051b7a35c45a493b2804f000c09a81071b82009c0838dc10062370c09a82d50006089409d85df0c3617246b181c901321d546de80b901cd041e0188dc30c360b540068135044a1a6c6df81071ae2358c09d809d0eaa0e3c6de4031826a000c6dc862104e2358c6bf8099005e02b43c49083060a371c2e580271b8247ec28185e90279009e3418dc8800737140018dbf004e0b5400686910d2a370c6e08271035d009e0018dbf1b8a08946d38d6308f602640ed939d0fa61e2c05680270969000e6e281a31b4e08946b182bf03e602642e7939d0fa61e2c0568003004e00c42188dbd07aa01546e080d50335068e6e2822505aa041c0068d710346358c04e87d30f1602b4001802f006210c46bf8dbd04e20f546e1868f1b8106be6dc8d7f049204fc1128da704ea1a6400686bf1b9106662ef8198834f0a0c04a41999afe36e418281270aa6371a09ecd7f1b720c14093875d0dc6371a04acda71ac604f46e181f3047202540d38dbe812b17246dc825b0bbe1adc14d8d7101ca025414c8dbb06fe06640de83d50f1636f43ef83f720ee076c0e4419981ca10c400c800303921e2c0ed87df20ed04f66d38db91ac6096c0d781b5027a35c414d81991b3a0afc22580991b7a19bc0dc413d836a06bc35686210b86369c6dc8d6304b6177c07280030f161f7c0e58019027a07248be81db1b9241dc3a1837f1b75072e6d38db91ac6096c0da80e500061e14846878921261b7c04a81af0d5a170c2ef81cb1b3a0afc1ea822d1b7a16142c38031076607240ed81fb272e36420e5c1cb1b7106d60d78db9086206646b881b50397195c6bf81c3860a371c0dfc7251b9106d66d38d63086206f43c2908d036906662e186ad035e18846b1836d0bbe11a414d917d057e1e743a981b903321f4c3c58da71b72358c12d81bd1ae20a6c6ce82bf01320f5405680311b7906f66dc825b2766434c6de802723ed06be6d38d631b7e03cc0d780508373369c6dc825b04de06d639c8d9c835f0a8c6dd829b02f1069e34f81a70019039e6df81b31b8e36fc0d78dc30b6e0a0c6b180e71b3a10e430d8367000506ce6b1828f0c7106be6dc800f04e206a61828d7e834f1ad46e441a58d9637220d1cd711b3a08ac6e2415182a200a20ced03b05d906660cc81450b41066e34b800c8333003440e848d0c9d0656309805081b309a429a80d883233a44746868f1d1d0176007823100b9062e026809f01510176058805d07c603a4007844f03e5037635d846901b9062608188e706d242da0c3c04d00d505fe007826e82fb112c010417986a20d220bac35f0dae00320b8c0b305ee276404384710aae089a063c0c7007201aa0b7cf4f0d323eb20b5d18506a2074c006416385ee02bc23a416181ae00920afcd590fed056e007813e8013110c21f85b9074600220aac2f708e9054e0698050829f01aca0a80bc801b0404006414d85ee11c2070c0e106b1051e070824c81bb038406e408781c2021a0a2c0e109a102ce0708974803302cc00c40af815e006203ec07d0031035606a80188107020c00c407580ea006209fc279003104f62568018820b041400c410f821e0062083c107003101ee03d801881a7034c00c41378322006209ac2e1003101ce0398018819f033c00c40cb8196006207ec0fd003104be0be8018825b15741d74129801e0512093c7151b71045e0078560822b157436a4111801e0cca085c00f101d042600788e68207003c1b14101801e0dd207fc00f1e4d0046007801081eb003c32240e9801e165206fc00f0ca903761f284d281b70f941e340d987ca0f32066c3e5079103261f2861480d7106c03540c7882601aa05ec41500d502e6202806a816f101c03540b5877201aa059c4bd00d502be259806a81571024035407d80fa01aa051c3fd00d5020e041806a80ff01fc035409f8c0601aa04dc60900d5024e207806a81231004035408f881a01aa03ac07500d5022629b806a80a70f6c035404d87b201aa00ec00f07e5006e0c48018801b006c00c81910019006e029801b009a0074097812b263e) (ReplayFast.packedGroup 6 0x3204fc5ef0019025602e82fe81170174519408581160032024c6ab0019010602e80410102302a020c04103020104040800d00ba0b145758e79032e0e9a020c1430081000e007821900ba003424f8499019e06040c683a7013e0bdc0018377119e23c48348958800701740068479093e033c13480c7009202142c080030e4a01ba042c479019e0124042844f0c250216006849f08f2033c02b80210302063404f80950946021204ac00d00ba127c23c80cf00ae11ac017404980ba003423c849f04d2031c0c0818d013e15a40248057012a028a024c035001a11e40b880490b8a170c396409f80ba00342468499072e0b140614003819e01740068479093e09a4063818d030215a4001802b013e177c17880d50aae34c404286990185035695e8109064e040a001c18d0b3a13743ac824300061b940844003801a1cb424f8269031a06042b481170a3a046c0a082270452000c07880eb1be9033e006805d094212641be82cd058a022c02e837d0e521ba4651819f02022c5a064c05d074d0316184839f062102ee06786588147028c01740b98d1a1a2a024c68d009102de346819c816b1a340a340b18d1a0512055c68d1d250036085800c814f1a343f740a38d1a06ea04ec68d077d0256346896c811f1a3420e408b8d1a0bb2037c20f042a08e202bc269017901262f0860e807f00ec1548856806700cc01f804880ab3fcc7b786a11fdd00fe3508a4c806705bc7da402f805e00cc1458362806700bc09f8033007e01540ac8028807f00bc09f844f007a015401f817b010d00fe017803d00aa004c00b80c504fe00fc010813a80ab00840138033005e0b54006813f00320084136805700de00bc13682af00aa0b54227813f003200842d086010bf2011c049806903be02ac0518d051a063b14192808e80ab00cc037802f05aa04fc00c802100aa09b404585a10d0218042fc8047012723ac04e80991bf1022e0068057893e126424684a102aa02c46484055806601bc01782d5001a113c09f80190042022c02a8057091a12845be4057805e006416a800d027e16840c880e30f9d015601e801908ea055425380d707be0152019c03d003200cc23a847302aa129c1ef842b00ab033402a85990cb100ce0c0806f006608c415740479cda038c70a4033812601bc01782d5001a113c09f82b1003200841a8827f00ae00cc19b8311031a029c179403380ae00bc13f80930ad201bc16a800d089e04fc00c802100663bac7338e991d4e176c023822b0fa21b7c0e2830f011e3b9c2f882eb01760d12047cd030b8e183c4648ec502ae06da02bc02f04fe024c037844f0032008404a80331dd6399c74c8ea70bb6011c11587d10dbe071418780571d8900ce049856900de00f401782d5089e006401985c70c1e032405180d90bc2023c2d081df1a1e3c141928165036d00ce0108019005e01bc049827f05aa003434080b5007e00ca05ac06f0032024c017844f1ff23c547468fad1e72176c023822b0fa21b7c0e2830f00ad0256017813f089e063413f8351012601bc16a800d056200640108095016a28a435e80bb0f3203dc7368e671d2239c467e80f8816b00bc09f844f04fe0d44049806f05aa003415880190042029c0c787f3117e086456940a78d7a02ec3cc80f71cda399c7488e7119fa234204ac18d159229245c08e7906e22e0a049c06f005e0b54006844f027e0ac400c849f093212340aa818d04620abc1a8818106e20da4049809515922e0c81a81c0812b0e243f987f7223e49fc51a8aa9243e29ba049c331066e0e5c19c833b065e02d44498527068101be01782850205015e0c681b6807f03a401c402f820600bc01c8021022100be01082bf00320a5c0ca4019803215fc017801900ae21da00cc231004201bc09d8019020200fca414091851a0d2203bc28b020501be225813a80830404014403f824600a200cc021021e08e401780d5003200fc2e6862f015e0afc07a836d017202dc1d582ed001a146c020812f00dd010614a8291008101be428821d00ee221c2628843102a0454564833d170100fe017801910ed00be01785cd089611f2017c021004f08c409d4005813e061a001c00f000a000c6b182711b8609ac6ce861b01321d543b58dbc800736e400181a91b8d000e0df800f000a370c001826b1ac6367404c861b0eaa36f4010c05d0041000e09d8dc31b920014001802f0da2009c018c05d217d00be0018dc1000a003434782831b89000e00780050b8a00bc6e486cd0e4a370c01f8d7f0b76024c6df80911b7a00c43db87bf211a11b400181a711ca371430c806e8007024c6df800f000a37243668dc3007e0bb40018d9d01620514214819921b63712049c0051b921b346e1800d0d2237141df81a702f236ea048c00f0172113c064403f801a00141358209021a358c6ce80c91b8a165c3488dbd017236fa018cd7f000a3724366800f035a076c053402f9b9215fc07f800d000a000c6df849f04d216043928dc30d2206cc6e240059b4e001404a8dc5005e36fc0188dc30d2606940064031805e36fc6e4857f000a02540178dbf0d82372400185c319a633449e682ed01ea03a428d81470e9e024c048851d02ee0542017cda7005e000a002cda7000600146df802f81e6358a013cdbf1b8236f41f480d0800b37046d38003000a00bc013800d02fe)))) (q (q (ReplayFast.packedGroup 6 0x15ac01d906308ea145c012811907ba045a01fc041000a036411c862f057e1ba439283651fa603b41a181ee807308e41b6872501be02d42d68084805f1e3c020402d857e003c01c802f00a100060108000804f010400280d90282028c7b9401d808a17da000c0010b9e00b2000c0050082001c09b8027008e036401f805f01ca0384000837f003a10dc7d0809d1f51007671b809d1c7d00060208007026e000400e80c080bf010401380d9007e347402040478082036439585cf007e3eac020403f8ebe119c06840278032173c0138fb30ebe119c0384027800e00640bf802701a600fc028403b8a1620da013c007026e006400ec17f013a0d2200cc019000a010400e81f306fe011c0c9875f053205d2003c005008205140678027000e008400c8041004e001c0c8826b069200ec0d0828b0696046422d404780823f8c7f3843b1ca1006600c8e2a800f009c003803b02fe06841a581191065001e0028041019e003c138814500423d740b6800702b200a47bd87251ef23a7c18089051e8500be14d802e804f009c0238041000a033c0a28eb91eba3dec39280f6808f08e4013c041019e003c03b802704da017c2d085f906920a3414281550c02011c034809280bf003c227802704da0244024c15502b202ca00ec01d0001009e0078026803b0104722843b1f85006602094371ee9001600c8181003215c40028197031d00660808005009e107a002c005020200642b8818d03090066398800f01290016007800503121ca2002c731000a0212006c06b003202a2002c0410302001405f801d0082060400280bf0a4e04dc6cd800d0612224c04082c8801b01040c08005017e366c09b800f001a01240a180e70172026c02f807f2562239a02fc2f704d2055c05e404982960102006c0410302001405f800d003b5134175400d8082060400280bf0abe04dc6cd812b01ce025c1d6808c800b01040078137030214d49e6808900be019403380050afe00644a2801d03160312002c041026e0224033806500be4f3429a80cf0ad203a46cd8309000a030c1d580310e5a00ac47e862f01ea003418c85ed01d6204c439844101de0122075d21f0eb20b22006c731001a0d12074c08900be14d409b806700ca0604188800505d61c0439893cd0ad2030c1d580310e5a23f431780f501d217b405c8331001b003409d813f01421802074c0410a66033c8db816f102e03bc22040c3823e049405e80c300a6060c0124089808214d409b80cf0112168401c80e922190226007813700320224074c00f0311039e00782eb068a06c40b940bf80820c5c1cf82da812b06240944041808202fc04a812f033d02fe09b809582020104007810b01d604340748041017e049c0828095021604ac00780f30e020a941b1810901e20d4417791dd062502fe3a9804101ce01e4344804101ce02fc03c874510161ba41a88105012a03ac086810b000604ac0d181130c0a244c41685430a4503ae020810701e614d408280950216003c0878b65024e2524075410f8082041404a810701e614cc08580030256003c00c80890dd252dc0b8814909f2025c88f81a3168e044a083c029020b01040c6817b033d03a60748219024d03a602080e9001e49cc075c2a501e10106020812f01d6041c0828041026d03ae0208137020e03ac027811081d7041c02081370102042481480ea820f043c083800f022a086445b808102790456083831b021f003c083852d0102043c8a1879f223e43cc42291c30a8a08648778134820f15c4020801b0349033601e80cc8113443474f805d0111015602a81471fd902ae2ef80aa80e301c406840ff80460afc2e7846681f3008c15f40f7860a3de2064c0a300d2054205cc269012e02e2061c0890df2443205cc2f7018d02de39580790c5e196c061408b8082066c42687fd028a02dc1c440418082022c00781010172086406440b980060ad41aa817d020d022e0458041022a003c0a280b9020a08646288110817305140bd811b204602de1a88102811702e405b8145031a060407f808b020e02fc299816a817302dc0208145019206340c0808b0f96041a05bc04f0082051481a80c88083010405b808101d6063407c40b78082020407c80b702f6043a05bc33d01ed003605c800c806700cc006405580aa003205ac0b70019017602e80b5001902c6006805d0161033602e80cc81b7017406d40c780ba031a055c0ab0019053e02e814e8073017401c4131826200320d2c05d05f1068e02e81aa833f0174222419d8aa200320cdc4c50019066628c800c832b0174385419187e200320c7c05d0789061e36e800c830b01741e0417d93860032053c0a70019027604e800c82f3296c006417382e600320bbc8bf001905c6201800c811f023c006416fa30200320b2d1330019055e02e92c482a3295c00641478d2e00320a2c2c500190506160800c827f1974006413d80ba303209dc05d085d04d602e8b1c824f01741cd411b80ba2a7208ac05d1945044e02e839682230174652410f80ba2baa086c05d0309042e02e8394820f017458d410580ba2c5a07fc05d11e103e602e8a6c81ef017460540f380ba0e4a078c05d072103ae02e8c0681d301741be40e780ba0dda072c69f0019038634c800c81bb11fc00640d98922003206ac4950019033e24c800c81871a9c00640a38be6) (q (ReplayFast.packedGroup 5 0xa9401a8a2c800b00ac0024001815e0002002c01b002204cc00a800b279a003439f818d00ba00040028b1f024600e4593400d801e0044029815900da00342f68005031a048c0bd8b27165a007c29284ee8023063400293cd02f6056408e81210246167c593815d007e01040078003002208cc39a82ef014a02c402c85570aaa053c026804f01622c7c597808f027e1802020c00f031a00149e6817b02462c9c01f859f02ba04840ac80a10082035c0584041829e142c2888558807f017401c8001163d0016002801a805700ac01ec00f009e0252015c197005500ee04b8000805715c4015818d010204241778a77031a15c40b687a10329001604580048013002402040398262010201bc12d008100d60ce800480674444020403182fa0012017c179000900b61cf8040805703ec0204029a3aa0102013d15f0009009682e80048047110c02040218842010200fc55f008100762ae804080330514002401781ba0102009c0d50081001e1c48004800304040038001003e00a413482f70ad600740058013002e006402b814f0062008426c802302722d0423b802a8047090c0214019800e007c014800104d20bdc183804b00920064063401d808200140038001003e00a413482f7019e051405c801d017a00d40438217042a3d5a00ec007003e00a400080b9001e007401e811f279a058200fc00105ee01b400f81590179007e091800100da0bdc063801d8b8e055a000c007003a05ec0c680010246003c066810306a2001402080cf028a007c1d681991ed6113c0648acc803f010400280cf028a24e4593401d8002001c08080810082001400780cf028a090c7a6801d1b7e061c034844f145100760208005019e090c0a28f4d001e113c0594019808a3da4053872c800f056c002801906da001c09b812f000200b40a9808300ea01f407e8163029a10ac32c8025023200e4017872902821ba4566886d159500660a98007010600dc1f188570e59001e02080d902b6001c11c80210031001e0208007000204bc06c815b01be008c00e803b01b6054c00f8041004e0364007817f00663ddc7158f6b1e460ec41d68099159602b40fc878500b63bfa019c041004e03640078055075a03f4565820b0065008e0118fb3057e03fc0108070803b034c0ad80df003e05fc028941d006e007403984b4803f056c07c401d8c42056c09b836d0e4a007405a801e803b006c1b68023057e1964482400782b6001c055801c80770db408f812520ea032c05d401d82b600741b680d300a201cc037820f00f60afc01f803a803b056c00380d30039001e2e185c904710006000800702b5000600080f88077) (ReplayFast.packedGroup 3 0x151c2a79071102a17d40718022800b1d4c05b4001801e00ac0028101000228d40068a3700160042006c001026e004c3a9800c8027003c0158005020228f4152802b000a04040008a35005e28b2000c00f0056040400280010023086451e4001805604040028a3b0e02004409b800102ca28da008c00f06c60d44002802b020228ec00c8031146e00ec04f852f004900360158005020228d400b8a3b118201e4394865b0dd2003451b801110e621d48bf883f005213c427c8718802300140158101118202dc00c8136801b1ca437480050056040446080790cb600dc51d400b801e00740098101000a00ac010813f26be))) (q (ReplayFast.packedGroup 2 0xec3f9800914ea00341b48af2801b0d440bb836915d9002e591817716690016002803c801300f4000810306a20064001812b005a001c013800b0fe61fd40af85470a9e059c0b4862f20e2181440a904500ce0184031872d0bea00ec37480e312c200cc004400b800204ac00c8003000e009c3f987f502be) (q (ReplayFast.packedGroup 1 0xf409b803d000200249e6810306a2006400180070fe61fe40af8edf00ce00ec002800b007a00040018019279a040c1a880070ff23b7c002815f00ce) (ReplayFast.packedGroup 0 0x3d0302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40258 : (runProg 6 (evenMask 217) (s40258,get4 s40258 0) p40258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h64 h70 h78 h87 h90 h93 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u80 := (R (R (R u78 (R (R Z721 u70 70) u77 77) 78) u94 94) u110 110)
  have u74 := (R (R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94) u110 110)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s40258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7843,(R u1 Z3 1)⟩,⟨Z1024,Z4876,Z1024,Z1024⟩,⟨Z1869,(R Z5677 u124 124),Z1869,Z1869⟩,⟨Z2661,(R Z6934 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z185,Z3858,Z185,Z185⟩,⟨(R u87 Z1177 87),Z5015,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2053,Z5806,Z2053,Z2053⟩,⟨(R u87 Z2828 87),(R Z7139 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4252,Z386,Z386⟩,⟨(R u26 Z1314 26),(R Z5274 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2226 107),(R Z6316 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),Z7507,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4742,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5400 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2482 u110 110),(R Z6784 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3357,(R Z7681 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1040,Z4897,Z1040,Z1040⟩,⟨(R u45 Z1892 45),Z5698,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z6968 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1193 87),(R Z5033 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,Z5828,Z2069,Z2069⟩,⟨Z2859,Z7411,Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z4352,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1391,Z5294,Z1391,Z1391⟩,⟨(R u43 Z2243 43),Z6472,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3117 45),(R Z7569 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4779,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,Z5453,Z1678,Z1678⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3433,(R Z7741 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1096,Z4940,Z1096,Z1096⟩,⟨Z1966,Z5764,Z1966,Z1966⟩,⟨Z2763,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2763,Z2763⟩⟩,⟨⟨(R Z321 u23 23),Z4054,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1219,Z5196,Z1219,Z1219⟩,⟨Z2090,Z5856,Z2090,Z2090⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z559,Z4560,Z559,Z559⟩,⟨(R (R Z1465 u90 90) u124 124),Z5321,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2298 45),(R Z6586 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R Z7632 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z958 u23 23),Z4803,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1772,Z5482,Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z6843 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R (R Z7775 u64 64) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3800,Z146,Z146⟩,⟨Z1112,Z4961,Z1112,Z1112⟩,⟨Z2021,Z5785,Z2021,Z2021⟩,⟨Z2804,(R (R Z7033 u64 64) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z353,(R Z4112 u124 124),Z353,Z353⟩,⟨Z1239,Z5217,Z1239,Z1239⟩,⟨Z2155,(R Z6052 u70 70),Z2155,Z2155⟩,⟨(R u113 Z2921 113),Z7464,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z607 74),(R Z4661 u124 124),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u87 Z1603 87),Z5378,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6719 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3310,(R Z7656 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z993,Z4848,Z993,Z993⟩,⟨(R u107 Z1830 107),Z5502,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3551,(R (R Z7796 u64 64) u94 94),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R Z4880 u124 124),Z1028,Z1028⟩,⟨Z1877,Z5683,Z1877,Z1877⟩,⟨Z2670,(R Z6940 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨(R u87 Z1181 87),Z5020,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,(R Z5811 u124 124),Z2057,Z2057⟩,⟨(R u87 Z2833 87),Z7146,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u80 Z396 80),Z4284,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5279,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u107 Z2230 107),(R Z6348 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R (R Z7530 u28 28) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4746,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5408,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2497 49),Z6789,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3375,(R Z7690 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4921,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 Z1930 109),Z5704,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z6975 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z251,Z3984,Z251,Z251⟩,⟨(R u87 Z1197 87),Z5041,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,Z5834,Z2077,Z2077⟩,⟨(R Z2865 u64 64),Z7418,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1400,Z5299,Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R Z6492 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z7588 u28 28) u94 94),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z883,Z4784,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5467,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6820 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R Z7751 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1100,Z4945,Z1100,Z1100⟩,⟨Z1975,Z5769,Z1975,Z1975⟩,⟨Z2772,(R (R Z7005 u70 70) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z329 87),Z4084,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1223 u23 23),Z5201,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2094,(R Z5863 u124 124),Z2094,Z2094⟩,⟨Z2882,(R Z7449 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u28 28),Z4570,(R (R (R Z588 u10 10) u16 16) u28 28),(R (R (R Z588 u10 10) u16 16) u28 28)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z5326,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R u45 Z2306 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3260 u125 125),(R Z7644 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u87 Z968 87),Z4807,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1779,Z5487,Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7779 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,⟨Z1119,Z4992,Z1119,Z1119⟩,⟨Z2032,Z5791,Z2032,Z2032⟩,⟨(R Z2812 u23 23),Z7078,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z359,Z4196,Z359,Z359⟩,⟨Z1245,Z5249,Z1245,Z1245⟩,⟨(R Z2179 u10 10),(R (R Z6068 u70 70) u94 94),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z2946,Z7475,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z633 45),(R Z4684 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5383,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6725 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3319,Z7663,Z3319,Z3319⟩⟩,⟨⟨Z1001,Z4862,Z1001,Z1001⟩,⟨Z1849,Z5663,Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6874,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z7805,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z4885,Z1032,Z1032⟩,⟨Z1882,Z5688,Z1882,Z1882⟩,⟨Z2677,(R (R Z6945 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z193,Z3868,Z193,Z193⟩,⟨(R u87 Z1185 87),Z5024,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨Z2843,Z7160,Z2843,Z2843⟩⟩,⟨⟨(R Z402 u70 70),Z4330,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨(R u107 Z2235 107),Z6404,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),(R (R Z7538 u64 64) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4768,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1659 80),(R Z5416 u124 124),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2506 113),(R Z6796 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R (R Z7733 u28 28) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4928,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨Z2750,(R (R Z6981 u64 64) u70 70),Z2750,Z2750⟩⟩,⟨⟨Z270,Z4026,Z270,Z270⟩,⟨Z1201,Z5046,Z1201,Z1201⟩,⟨Z2081,(R Z5840 u124 124),Z2081,Z2081⟩,⟨Z2869,(R Z7424 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z531 43),Z4486,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R Z5307 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2251 43),(R Z6558 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3211,(R Z7600 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z922,Z4791,Z922,Z922⟩,⟨Z1744,Z5472,Z1744,Z1744⟩,⟨(R u49 Z2524 49),(R Z6828 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7756 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,(R Z4949 u124 124),Z1104,Z1104⟩,⟨(R (R Z1993 u70 70) u110 110),Z5774,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2776,(R Z7010 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z334 87),Z4096,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1229 87),(R Z5205 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2099,(R Z5990 u28 28),Z2099,Z2099⟩,⟨Z2886,(R Z7454 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4602,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1572,Z5358,Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z6606,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3292 126),(R Z7648 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4812,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1784,(R Z5491 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z6852 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3521,(R Z7784 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z165,Z3825,Z165,Z165⟩,⟨Z1134,Z4996,Z1134,Z1134⟩,⟨Z2044,Z5796,Z2044,Z2044⟩,⟨(R u87 Z2817 87),Z7101,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z366,Z4222,Z366,Z366⟩,⟨(R u26 Z1258 26),Z5254,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2212 43),Z6122,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2961 26),Z7479,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5389,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2435,(R Z6738 u28 28),Z2435,Z2435⟩,⟨Z3325,(R Z7672 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z1010 u28 28),Z4867,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨Z2646,(R Z6888 u70 70),Z2646,Z2646⟩,⟨Z3613,(R Z7822 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,(R Z4891 u124 124),Z1036,Z1036⟩,⟨Z1887,Z5693,Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R (R Z6961 u28 28) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),Z5029,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,Z5823,Z2065,Z2065⟩,⟨Z2850,Z7405,Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4346,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1387,Z5288,Z1387,Z1387⟩,⟨(R u107 Z2239 107),(R Z6456 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7554,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,Z5448,Z1669,Z1669⟩,⟨(R u113 Z2510 113),Z6802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,(R (R Z7737 u28 28) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4933,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1959,Z5760,Z1959,Z1959⟩,⟨(R Z2758 u62 62),(R (R Z6994 u28 28) u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z300,(R Z4038 u124 124),Z300,Z300⟩,⟨Z1215,(R Z5051 u124 124),Z1215,Z1215⟩,⟨Z2086,(R Z5847 u124 124),Z2086,Z2086⟩,⟨Z2873,Z7428,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),Z4500,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5317,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R Z6570 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3234 u64 64),Z7618,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4795,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1768,Z5477,Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R (R Z6839 u28 28) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R (R Z7765 u28 28) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨Z2006,Z5779,Z2006,Z2006⟩,⟨Z2783,(R Z7024 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z343 87),Z4104,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1233 87),Z5213,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R Z7458 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z4638 u124 124),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1591,Z5374,Z1591,Z1591⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z6706 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨Z3299,(R Z7652 u94 94),Z3299,Z3299⟩⟩,⟨⟨Z986,Z4843,Z986,Z986⟩,⟨(R u107 Z1818 107),(R Z5496 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6862 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3545,(R (R Z7790 u64 64) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨(R (R Z1146 u70 70) u94 94),Z5001,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2049,Z5801,Z2049,Z2049⟩,⟨Z2821,Z7112,Z2821,Z2821⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1296,Z5270,Z1296,Z1296⟩,⟨(R u43 Z2222 43),(R Z6168 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2989 126),(R Z7492 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z776 u77 77),Z4734,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1617,(R Z5394 u124 124),Z1617,Z1617⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6747 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,Z7676,Z3339,Z3339⟩⟩,⟨⟨Z1018,Z4871,Z1018,Z1018⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨Z2650,(R Z6895 u70 70),Z2650,Z2650⟩,⟨Z3617,Z7834,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z4877,Z1025,Z1025⟩,⟨Z1870,Z5679,Z1870,Z1870⟩,⟨Z2664,(R (R Z6936 u28 28) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z186,Z3859,Z186,Z186⟩,⟨(R u87 Z1178 87),Z5016,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2054,Z5807,Z2054,Z2054⟩,⟨Z2830,(R Z7140 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z387 80),Z4254,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u26 Z1316 26),Z5276,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2227 107),Z6326,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),(R (R Z7522 u28 28) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z809 80),Z4743,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5402,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6786,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z7682,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z4898 u124 124),Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R Z5699 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3962 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z5035,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2072,(R Z5829 u124 124),Z2072,Z2072⟩,⟨(R Z2861 u64 64),(R Z7413 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4357 u124 124),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1392,(R Z5295 u124 124),Z1392,Z1392⟩,⟨(R u43 Z2244 43),Z6480,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3119 45),Z7572,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4780,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5464,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6814,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R (R Z7747 u28 28) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1097,Z4942,Z1097,Z1097⟩,⟨Z1967,(R Z5765 u124 124),Z1967,Z1967⟩,⟨(R u126 Z2768 126),(R (R Z7002 u70 70) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z323 u23 23),Z4056,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1220,Z5198,Z1220,Z1220⟩,⟨Z2091,(R Z5857 u124 124),Z2091,Z2091⟩,⟨Z2879,(R (R Z7444 u28 28) u94 94),Z2879,Z2879⟩⟩,⟨⟨Z565,Z4564,Z565,Z565⟩,⟨(R u93 Z1503 93),Z5322,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2299 45),(R Z6588 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,Z7637,Z3246,Z3246⟩⟩,⟨⟨(R Z959 u23 23),Z4804,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1773,Z5483,Z1773,Z1773⟩,⟨(R u113 Z2549 113),(R Z6844 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,(R Z7776 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z1113,Z4962,Z1113,Z1113⟩,⟨Z2022,(R Z5787 u124 124),Z2022,Z2022⟩,⟨(R Z2809 u23 23),(R (R Z7036 u64 64) u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z354,Z4118,Z354,Z354⟩,⟨Z1240,Z5218,Z1240,Z1240⟩,⟨Z2176,(R Z6054 u70 70),Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7468,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4664 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1605,(R Z5379 u124 124),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6721 u28 28) u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3315 u124 124),(R Z7657 u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z995,Z4859,Z995,Z995⟩,⟨Z1833,(R Z5503 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,Z7797,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z4882,Z1029,Z1029⟩,⟨Z1878,(R Z5684 u124 124),Z1878,Z1878⟩,⟨Z2673,(R Z6941 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z190,Z3863,Z190,Z190⟩,⟨(R u87 Z1182 87),Z5021,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2058,Z5813,Z2058,Z2058⟩,⟨Z2834,Z7152,Z2834,Z2834⟩⟩,⟨⟨(R u80 Z397 80),(R Z4304 u124 124),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R u26 (R Z1330 u10 10) 26) u28 28),Z5280,(R (R u26 (R Z1330 u10 10) 26) u28 28),(R (R u26 (R Z1330 u10 10) 26) u28 28)⟩,⟨(R u107 Z2232 107),(R Z6366 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z7532 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4747,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5409 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2499 49),Z6790,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3378,(R Z7695 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1065 u23 23),Z4922,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),(R Z5706 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6976 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z263,Z4010,Z263,Z263⟩,⟨(R u87 Z1198 87),Z5042,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2078,(R Z5836 u124 124),Z2078,Z2078⟩,⟨(R Z2866 u64 64),Z7419,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4368,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1407,Z5303,Z1407,Z1407⟩,⟨(R u43 Z2248 43),(R Z6540 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z7596 u28 28) u64 64),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4787,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,Z5468,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6822,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3445,(R (R Z7753 u28 28) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z4946,Z1101,Z1101⟩,⟨Z1981,Z5770,Z1981,Z1981⟩,⟨Z2773,(R (R Z7006 u70 70) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z330,Z4086,Z330,Z330⟩,⟨(R Z1224 u23 23),Z5202,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2096,Z5865,Z2096,Z2096⟩,⟨Z2883,(R Z7451 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R (R Z589 u10 10) u28 28),Z4572,(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z5353,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u45 Z2308 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3261 u125 125),(R Z7645 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u87 Z969 87),Z4808,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1780,Z5488,Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R Z6849 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3512,(R (R Z7781 u64 64) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,⟨Z1122,Z4993,Z1122,Z1122⟩,⟨Z2038,Z5792,Z2038,Z2038⟩,⟨(R Z2813 u23 23),(R Z7086 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z360,Z4206,Z360,Z360⟩,⟨Z1246,Z5250,Z1246,Z1246⟩,⟨(R u74 Z2197 74),(R Z6078 u70 70),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨Z2949,Z7476,Z2949,Z2949⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z4694,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R u93 Z1610 93),Z5385,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6727 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3320,Z7667,Z3320,Z3320⟩⟩,⟨⟨Z1002,Z4863,Z1002,Z1002⟩,⟨Z1850,Z5664,Z1850,Z1850⟩,⟨Z2626,Z6875,Z2626,Z2626⟩,⟨Z3575,(R Z7807 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1033,(R Z4886 u124 124),Z1033,Z1033⟩,⟨Z1884,Z5689,Z1884,Z1884⟩,⟨(R Z2678 u124 124),(R (R Z6950 u70 70) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u87 Z1186 87),Z5025,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,Z5819,Z2062,Z2062⟩,⟨Z2844,Z7399,Z2844,Z2844⟩⟩,⟨⟨Z406,Z4332,Z406,Z406⟩,⟨(R Z1383 u28 28),Z5285,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2236 107),(R Z6410 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3047 u124 124),Z7540,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4769,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1660,Z5444,Z1660,Z1660⟩,⟨(R u113 Z2507 113),(R Z6797 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R (R Z7734 u28 28) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),Z4929,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨(R Z2755 u62 62),(R (R Z6991 u64 64) u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z271 u14 14),Z4028,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1212,Z5047,Z1212,Z1212⟩,⟨Z2082,Z5842,Z2082,Z2082⟩,⟨Z2870,(R Z7425 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1444,Z5309,Z1444,Z1444⟩,⟨(R u43 Z2252 43),(R Z6560 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3222,(R Z7601 u94 94),Z3222,Z3222⟩⟩,⟨⟨(R Z930 u90 90),Z4792,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1754,Z5473,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6829 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R (R Z7758 u28 28) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z4951,Z1105,Z1105⟩,⟨(R (R Z1994 u70 70) u110 110),Z5775,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u126 Z2777 126),(R Z7016 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4098,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),Z5207,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2100,(R Z5992 u28 28),Z2100,Z2100⟩,⟨Z2887,(R Z7455 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z593 74),Z4608,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1578,(R Z5360 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z6608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3293 126),(R Z7649 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u87 Z980 87),Z4839,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1789 43),Z5493,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R Z6853 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3524,(R (R Z7786 u64 64) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨(R (R Z1142 u70 70) u94 94),Z4997,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2046,Z5797,Z2046,Z2046⟩,⟨Z2818,(R Z7108 u28 28),Z2818,Z2818⟩⟩,⟨⟨Z369,Z4224,Z369,Z369⟩,⟨(R Z1280 u29 29),Z5257,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u43 Z2213 43),(R Z6134 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2962 26),Z7480,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1614 93),Z5390,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R Z6739 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩,⟨⟨(R Z1015 u28 28),Z4868,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨Z2647,(R Z6889 u70 70),Z2647,Z2647⟩,⟨Z3614,Z7824,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,Z4893,Z1037,Z1037⟩,⟨Z1888,Z5694,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R (R Z6962 u70 70) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1190 87),Z5030,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,Z5824,Z2066,Z2066⟩,⟨Z2852,Z7406,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),Z4347,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5289 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R Z6458 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3076 u28 28),Z7557,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4776,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1670 80),Z5449,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R (R Z7738 u28 28) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3722,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4934 u124 124),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1962,Z5761,Z1962,Z1962⟩,⟨(R Z2759 u62 62),(R (R Z6995 u28 28) u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z309,(R Z4040 u124 124),Z309,Z309⟩,⟨Z1216,Z5053,Z1216,Z1216⟩,⟨Z2087,Z5849,Z2087,Z2087⟩,⟨Z2874,Z7429,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z556 107),(R Z4504 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5318,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z6572 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3235 u64 64),Z7619,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4796 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1769,(R Z5478 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R Z6840 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R (R Z7768 u28 28) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,Z4958,Z1109,Z1109⟩,⟨Z2017,(R Z5780 u124 124),Z2017,Z2017⟩,⟨Z2787,(R Z7025 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z4106,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1234 87),Z5214,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6008,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z7459 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z4640 u124 124),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u93 Z1599 93),Z5375,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2330 45),(R Z6708 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3304 126),(R Z7653 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z989,Z4844,Z989,Z989⟩,⟨(R u107 Z1819 107),Z5498,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,(R Z7791 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z179,Z3831,Z179,Z179⟩,⟨(R (R Z1147 u70 70) u94 94),Z5012,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2050,Z5802,Z2050,Z2050⟩,⟨(R u87 Z2822 87),(R (R Z7128 u28 28) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4238,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1299 93),Z5271,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2223 43),Z6302,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7502 u28 28),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4736,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u87 Z1618 87),Z5396,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,(R Z7677 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1019,Z4872,Z1019,Z1019⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2651,(R Z6897 u70 70),Z2651,Z2651⟩,⟨Z3618,(R Z7836 u64 64),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1026,Z4878,Z1026,Z1026⟩,⟨Z1875,Z5681,Z1875,Z1875⟩,⟨Z2666,(R (R Z6937 u70 70) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨(R u87 Z1179 87),Z5017,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,(R Z5808 u124 124),Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R Z7141 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 Z388 80),Z4256,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u26 Z1325 26),Z5277,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2228 107),Z6328,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3011 43),(R Z7525 u28 28),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 Z812 80),Z4744,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5403,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),Z6787,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,(R Z7687 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,Z4900,Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5701,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R (R Z6972 u28 28) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3974,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u87 Z1195 87),Z5036,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2075,Z5831,Z2075,Z2075⟩,⟨(R Z2862 u64 64),(R Z7414 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R Z4358 u124 124),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z6488,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3195 126),Z7574,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4781 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5465,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6817 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3436,(R Z7748 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,Z4943,Z1098,Z1098⟩,⟨Z1969,Z5767,Z1969,Z1969⟩,⟨(R u126 Z2769 126),(R (R Z7003 u70 70) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z324 u23 23),Z4062,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1221,Z5199,Z1221,Z1221⟩,⟨Z2092,Z5859,Z2092,Z2092⟩,⟨Z2880,(R Z7447 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4566,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5323,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u45 Z2300 45),(R Z6592 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3255,(R Z7642 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z962 u23 23),Z4805,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1774,Z5484,Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R Z6845 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7777 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3811,Z158,Z158⟩,⟨Z1114,(R Z4963 u124 124),Z1114,Z1114⟩,⟨Z2025,Z5789,Z2025,Z2025⟩,⟨(R Z2810 u23 23),(R Z7073 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z356,Z4120,Z356,Z356⟩,⟨Z1243,(R Z5219 u124 124),Z1243,Z1243⟩,⟨(R Z2177 u10 10),(R Z6056 u70 70),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u113 Z2934 113),Z7469,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z610 80),Z4672,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u87 Z1607 87),Z5381,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6722 u70 70) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R Z7658 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z996,Z4860,Z996,Z996⟩,⟨Z1837,Z5505,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,(R Z7802 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z4883,Z1030,Z1030⟩,⟨Z1879,Z5686,Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R Z6942 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨(R u87 Z1183 87),Z5022,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2059,(R Z5815 u124 124),Z2059,Z2059⟩,⟨Z2840,Z7158,Z2840,Z2840⟩⟩,⟨⟨Z398,Z4322,Z398,Z398⟩,⟨(R (R u26 (R Z1331 u10 10) 26) u28 28),Z5281,(R (R u26 (R Z1331 u10 10) 26) u28 28),(R (R u26 (R Z1331 u10 10) 26) u28 28)⟩,⟨(R u107 Z2233 107),(R Z6368 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R Z7535 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4748 u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1657 80),Z5411,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2500 49),(R Z6792 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3380,(R Z7701 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1067 u29 29),Z4925,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1936 109),Z5753,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2731 u125 125),(R Z6977 u70 70),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z4016,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1199 87),Z5043,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2079,Z5838,Z2079,Z2079⟩,⟨Z2867,Z7420,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z522 43),Z4474,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1408,(R Z5304 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R Z6545 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7598 u94 94),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z906,Z4789,Z906,Z906⟩,⟨Z1742,Z5469,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6823,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R Z7754 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z4947,Z1102,Z1102⟩,⟨(R Z1990 u110 110),(R Z5771 u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2774 126),(R (R Z7007 u70 70) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4088,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1225 u23 23),Z5203,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2097,(R Z5867 u124 124),Z2097,Z2097⟩,⟨Z2884,(R (R Z7452 u28 28) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4580 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1530 26),Z5354,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2309 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3262,(R Z7646 u28 28),Z3262,Z3262⟩⟩,⟨⟨Z970,Z4809,Z970,Z970⟩,⟨Z1781,Z5489,Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6850 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3517,(R Z7782 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3818,Z162,Z162⟩,⟨Z1125,Z4994,Z1125,Z1125⟩,⟨Z2041,(R Z5793 u124 124),Z2041,Z2041⟩,⟨Z2815,Z7089,Z2815,Z2815⟩⟩,⟨⟨Z363,Z4208,Z363,Z363⟩,⟨Z1253,Z5251,Z1253,Z1253⟩,⟨(R u74 Z2201 74),(R Z6080 u70 70),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u26 Z2950 26),Z7477,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨(R u93 Z1611 93),Z5386,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6730 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3321,Z7668,Z3321,Z3321⟩⟩,⟨⟨Z1005,Z4864,Z1005,Z1005⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨Z2628,(R Z6883 u64 64),Z2628,Z2628⟩,⟨Z3578,Z7818,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z4889,Z1034,Z1034⟩,⟨Z1885,(R Z5690 u124 124),Z1885,Z1885⟩,⟨(R Z2679 u124 124),(R Z6953 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),(R Z5026 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,(R Z5820 u124 124),Z2063,Z2063⟩,⟨Z2846,(R Z7401 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z417 1),Z4337,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1384 u28 28),Z5286,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2237 107),(R Z6416 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),Z7552,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z821 80),Z4772,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u80 Z1661 80),Z5445,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R (R Z7735 u28 28) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3715,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u87 Z1072 87),Z4930,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,⟨(R Z2756 u62 62),(R (R (R Z6992 u28 28) u70 70) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z272 u14 14),Z4032,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1213,(R Z5048 u124 124),Z1213,Z1213⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨Z2871,Z7426,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z548 107),Z4496,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1447,(R Z5311 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2269 107),(R (R Z6566 u28 28) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3226,(R Z7602 u94 94),Z3226,Z3226⟩⟩,⟨⟨(R Z931 u90 90),Z4793,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6833,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R Z7760 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,Z4954,Z1106,Z1106⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5776 u124 124),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2778 126),(R Z7022 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4100,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),Z5210,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2101,(R Z5994 u94 94),Z2101,Z2101⟩,⟨Z2888,(R Z7456 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u74 Z594 74),(R Z4612 u124 124),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1579,Z5362,Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R Z6670 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3294 126),(R Z7650 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u87 Z981 87),Z4840,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1792 43),Z5494,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3525,(R Z7787 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z174,Z3828,Z174,Z174⟩,⟨(R Z1143 u94 94),Z4998,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2819,(R Z7109 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z372,Z4228,Z372,Z372⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2214 43),(R Z6136 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2966 26),Z7483,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4712 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1615 87),Z5392,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2457 u16 16),Z6741,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩,⟨⟨Z1016,Z4869,Z1016,Z1016⟩,⟨Z1861,(R Z5669 u124 124),Z1861,Z1861⟩,⟨Z2648,(R (R Z6891 u28 28) u70 70),Z2648,Z2648⟩,⟨Z3615,(R Z7826 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z4894,Z1038,Z1038⟩,⟨Z1889,(R Z5695 u124 124),Z1889,Z1889⟩,⟨(R u49 Z2692 49),(R Z6965 u70 70),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),Z5031,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R Z5825 u124 124),Z2067,Z2067⟩,⟨Z2853,Z7407,Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4348,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z6460 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7558,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4777,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1671 80),Z5450,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2512 113),(R Z6808 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R (R Z7739 u28 28) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3733,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4936,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1964,Z5762,Z1964,Z1964⟩,⟨(R Z2760 u62 62),(R (R Z6997 u28 28) u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z315,Z4046,Z315,Z315⟩,⟨Z1217,(R Z5055 u124 124),Z1217,Z1217⟩,⟨Z2088,(R Z5851 u124 124),Z2088,Z2088⟩,⟨Z2876,Z7430,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z557 107),Z4554,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5319,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z6578 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3236 u64 64),Z7623,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z936,Z4798,Z936,Z936⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z6841 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R Z7770 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,⟨Z1110,Z4959,Z1110,Z1110⟩,⟨Z2018,Z5782,Z2018,Z2018⟩,⟨Z2795,(R (R Z7026 u64 64) u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z4108,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1236 87),Z5215,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6042 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7460 u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u74 Z604 74) 80),Z4648,(R u80 (R u74 Z604 74) 80),(R u80 (R u74 Z604 74) 80)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5376,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2331 45),(R Z6713 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3305 126),(R Z7654 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z990,Z4845,Z990,Z990⟩,⟨(R u107 Z1827 107),Z5499,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3547,(R (R Z7793 u64 64) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z180,Z3832,Z180,Z180⟩,⟨(R u87 Z1175 87),Z5013,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,Z5803,Z2051,Z2051⟩,⟨(R u87 Z2823 87),(R Z7131 u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u80 Z384 80),Z4240,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1304 u90 90),Z5272,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),Z6304,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R Z7503 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4739,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1625,Z5398,Z1625,Z1625⟩,⟨(R u80 Z2480 80),Z6781,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3352,Z7678,Z3352,Z3352⟩⟩,⟨⟨Z1020,(R Z4873 u124 124),Z1020,Z1020⟩,⟨Z1866,Z5675,Z1866,Z1866⟩,⟨Z2652,(R Z6898 u70 70),Z2652,Z2652⟩,⟨Z3619,Z7837,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,Z4879,Z1027,Z1027⟩,⟨Z1876,Z5682,Z1876,Z1876⟩,⟨Z2667,(R Z6939 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z188,Z3861,Z188,Z188⟩,⟨(R u87 Z1180 87),(R Z5018 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,Z5810,Z2056,Z2056⟩,⟨(R u87 Z2832 87),(R (R Z7144 u64 64) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z389,Z4278,Z389,Z389⟩,⟨(R (R u26 (R Z1328 u10 10) 26) u28 28),Z5278,(R (R u26 (R Z1328 u10 10) 26) u28 28),(R (R u26 (R Z1328 u10 10) 26) u28 28)⟩,⟨(R u107 Z2229 107),Z6336,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),(R Z7526 u28 28),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 Z813 80),Z4745,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5404,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R (R Z7688 u28 28) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z4902 u124 124),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 Z1925 109),(R Z5702 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z250,Z3976,Z250,Z250⟩,⟨(R u87 Z1196 87),Z5038,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2076,(R Z5832 u124 124),Z2076,Z2076⟩,⟨(R Z2864 u64 64),Z7417,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u74 Z509 74) u90 90),(R Z4360 u124 124),(R (R u74 Z509 74) u90 90),(R (R u74 Z509 74) u90 90)⟩,⟨Z1398,Z5298,Z1398,Z1398⟩,⟨(R u43 Z2246 43),(R Z6490 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7577 u64 64),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4783,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5466,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6819 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R Z7750 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z4944,Z1099,Z1099⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨(R u126 Z2771 126),(R (R Z7004 u70 70) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z326 u23 23),Z4082,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1222 u23 23),Z5200,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2093,(R Z5861 u124 124),Z2093,Z2093⟩,⟨Z2881,(R Z7448 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4568,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R Z5324 u124 124),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R u45 Z2301 45),(R Z6594 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3258 u125 125),(R (R Z7643 u28 28) u94 94),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u87 Z967 87),Z4806,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1778,(R Z5485 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R Z6846 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7778 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z159,Z159⟩,⟨Z1115,Z4965,Z1115,Z1115⟩,⟨Z2026,Z5790,Z2026,Z2026⟩,⟨(R Z2811 u23 23),Z7076,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z357,Z4194,Z357,Z357⟩,⟨Z1244,Z5221,Z1244,Z1244⟩,⟨(R Z2178 u10 10),(R (R Z6066 u70 70) u94 94),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2942 u125 125),Z7474,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u45 Z631 45),Z4680,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,Z5382,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6724 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3318,(R (R Z7659 u64 64) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z999,Z4861,Z999,Z999⟩,⟨Z1840,(R Z5507 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3564,Z7804,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4884,Z1031,Z1031⟩,⟨Z1880,Z5687,Z1880,Z1880⟩,⟨(R Z2676 u124 124),(R Z6943 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z192,Z3866,Z192,Z192⟩,⟨(R u87 Z1184 87),Z5023,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2060,Z5817,Z2060,Z2060⟩,⟨Z2841,Z7159,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z399 80),Z4324,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1360,(R Z5282 u124 124),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z6378,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R Z7536 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4750,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1658,(R Z5412 u124 124),Z1658,Z1658⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z7722 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4927,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨Z2734,(R Z6978 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z269 u14 14),Z4020,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1200 87),(R Z5044 u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2080,Z5839,Z2080,Z2080⟩,⟨Z2868,(R Z7422 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z525 43),Z4476,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,Z5306,Z1411,Z1411⟩,⟨(R u43 Z2250 43),(R Z6548 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7599 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z921,Z4790,Z921,Z921⟩,⟨Z1743,(R Z5470 u124 124),Z1743,Z1743⟩,⟨(R u49 Z2523 49),Z6824,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7755 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1103,Z4948,Z1103,Z1103⟩,⟨(R (R Z1991 u70 70) u110 110),Z5773,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2775 126),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,⟨(R u87 Z1228 87),Z5204,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2098,(R Z5870 u124 124),Z2098,Z2098⟩,⟨Z2885,(R Z7453 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u28 28),Z4594,(R (R (R Z591 u10 10) u16 16) u28 28),(R (R (R Z591 u10 10) u16 16) u28 28)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),Z5355,(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u45 Z2310 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3263 u125 125),(R Z7647 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z971,(R Z4810 u124 124),Z971,Z971⟩,⟨Z1782,Z5490,Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6851 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3519,(R Z7783 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3820,Z164,Z164⟩,⟨Z1128,Z4995,Z1128,Z1128⟩,⟨Z2043,Z5795,Z2043,Z2043⟩,⟨Z2816,(R Z7098 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z365,Z4218,Z365,Z365⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R Z2202 u110 110),(R (R Z6100 u64 64) u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2956 26),(R Z7478 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4700 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5387 u124 124),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6736,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,Z7670,Z3322,Z3322⟩⟩,⟨⟨Z1008,(R Z4865 u124 124),Z1008,Z1008⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨Z2645,(R Z6886 u70 70),Z2645,Z2645⟩,⟨Z3599,Z7820,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,Z4890,Z1035,Z1035⟩,⟨Z1886,Z5692,Z1886,Z1886⟩,⟨(R Z2680 u124 124),(R Z6959 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z1188 87),Z5028,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,Z5822,Z2064,Z2064⟩,⟨Z2847,(R Z7402 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4345,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1385 u28 28),Z5287,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6454 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7553,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z828 80),Z4774,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1668 80),Z5446,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3390,(R (R Z7736 u28 28) u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z5758 u124 124),Z1956,Z1956⟩,⟨Z2757,(R (R Z6993 u28 28) u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u14 14),Z4036,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1214,Z5050,Z1214,Z1214⟩,⟨Z2085,Z5846,Z2085,Z2085⟩,⟨Z2872,Z7427,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),Z4498,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),Z5315,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2270 107),(R (R Z6568 u28 28) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3232 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z932,Z4794,Z932,Z932⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6838 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R (R Z7762 u28 28) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z4956,Z1107,Z1107⟩,⟨Z1996,Z5778,Z1996,Z1996⟩,⟨(R u126 Z2780 126),(R Z7023 u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u87 Z342 87),Z4102,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1232 87),Z5212,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5996 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z7457 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z597 80),Z4632,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1582,Z5373,Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R Z6672 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3298,(R (R Z7651 u28 28) u64 64),Z3298,Z3298⟩⟩,⟨⟨Z982,Z4841,Z982,Z982⟩,⟨(R u107 Z1815 107),Z5495,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3531,(R Z7788 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4999 u124 124),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2048,(R Z5799 u124 124),Z2048,Z2048⟩,⟨(R u87 Z2820 87),Z7110,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),Z5269,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2221 43),Z6160,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2978 126),(R Z7485 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4728 u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u87 Z1616 87),Z5393,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6742,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3337,Z7675,Z3337,Z3337⟩⟩,⟨⟨Z1017,Z4870,Z1017,Z1017⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨Z2649,(R (R Z6892 u70 70) u94 94),Z2649,Z2649⟩,⟨Z3616,Z7833,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,(R Z4895 u124 124),Z1039,Z1039⟩,⟨Z1890,Z5697,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z6967 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1192 87),Z5032,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2068,Z5827,Z2068,Z2068⟩,⟨Z2856,Z7408,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4350,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1390,Z5293,Z1390,Z1390⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7568 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4778,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u94 94),(R Z5451 u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2513 113),(R Z6809 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3432,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z4937,Z1095,Z1095⟩,⟨Z1965,Z5763,Z1965,Z1965⟩,⟨(R u126 Z2762 126),(R (R Z6998 u28 28) u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z318,Z4048,Z318,Z318⟩,⟨Z1218,Z5193,Z1218,Z1218⟩,⟨Z2089,Z5853,Z2089,Z2089⟩,⟨Z2877,(R Z7433 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z558 107),Z4558,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1464 u124 124),Z5320,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2294 u124 124),(R Z6580 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3237,(R Z7629 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z957 u23 23),Z4801,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1771,Z5481,Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R Z6842 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R Z7772 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1111,Z4960,Z1111,Z1111⟩,⟨Z2020,(R Z5783 u124 124),Z2020,Z2020⟩,⟨Z2801,(R Z7027 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z348,(R Z4110 u124 124),Z348,Z348⟩,⟨(R u87 Z1237 87),Z5216,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6044 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7462,Z2893,Z2893⟩⟩,⟨⟨(R u74 Z605 74),Z4656,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u93 Z1602 93),Z5377,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2334 45),(R Z6716 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3306 126),(R Z7655 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z992,(R Z4846 u124 124),Z992,Z992⟩,⟨(R u107 Z1828 107),(R Z5500 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3550,(R (R Z7795 u64 64) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z183,Z3854,Z183,Z183⟩,⟨(R u87 Z1176 87),Z5014,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,(R Z5804 u124 124),Z2052,Z2052⟩,⟨Z2827,(R Z7138 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z385,(R Z4244 u124 124),Z385,Z385⟩,⟨(R u26 Z1312 26),Z5273,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2225 43),(R Z6314 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3002 43),Z7506,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4741,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1627,Z5399,Z1627,Z1627⟩,⟨(R u80 Z2481 80),(R Z6783 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3353,Z7679,Z3353,Z3353⟩⟩,⟨⟨Z1022,Z4875,Z1022,Z1022⟩,⟨Z1867,Z5676,Z1867,Z1867⟩,⟨Z2660,(R Z6933 u70 70),Z2660,Z2660⟩,⟨Z3620,(R Z7841 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40258 ok40258)
