import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255266875) (lf 7674692304856976687146) (lf 57349)) (node (lf 15944730714125) (lf 12886237248) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772698647) (lf 11274764328) (lf 31339772698647) (lf 31339772698647)) (node (lf 729111) (lf 1004396186532397094) (lf 729111) (lf 729111))) (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841275035655) (lf 105562780467216) (lf 25841275035655) (lf 25841275035655)) (node (lf 12685050028) (lf 7084369478396991160372) (lf 12685050028) (lf 12685050028)) (node (lf 6510321749) (lf 1071979319478042684) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891648401546) (lf 3277117) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416805) (lf 954846689523875864) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 116561118134336) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403111059) (lf 3228021) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 900825483422728220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8781650092566125297862) (lf 950357387305697292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 936830091722686484) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1335435) (lf 991297) (lf 9003074054247129382960) (lf 1335435)) (node (lf 10671546511) (lf 684626310076760080) (lf 10671546511) (lf 10671546511)) (node (lf 31339772813337) (lf 139649252048936) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023647) (lf 950357389318963242) (lf 2023647) (lf 2023647))) (node (node (lf 92919001391241) (lf 3260709) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174565) (lf 819738698689249304) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362543153) (lf 123157382692916) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 6936606350433440595976) (lf 2089183) (lf 2089183))) (node (node (lf 711647915559436422) (lf 3408201) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739125901) (lf 123155503644696) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 15503794345) (lf 846753699786588172) (lf 15503794345) (lf 15503794345))) (node (node (lf 83418980840616371656237060) (lf 1597475) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 950352989393338382) (lf 44535388905489) (lf 44535388905489)) (node (lf 663601) (lf 7674638258362913259556) (lf 663601) (lf 663601)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8781532987974186729532) (lf 9463472261)) (node (lf 123155906756752) (lf 756683905322778640) (lf 123155906756752) (lf 123155906756752)) (node (lf 66524279021593) (lf 7822338316140471222316) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901657) (lf 950367285326413872) (lf 8120901657) (lf 8120901657))) (node (node (lf 5033517067) (lf 3375405) (lf 5033517067) (lf 5033517067)) (node (lf 11342766217) (lf 7084306412609045069848) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 113261912113206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6936741458422261956616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398537) (lf 3391829) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709976289488437388) (lf 918826688060915740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 950337595827666952) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 6936741461720796839950) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 10940039198) (lf 3691241495) (lf 3691241495)) (node (lf 29140480991253) (lf 100066161770526) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 950349691261059092) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724918087123332661300) (lf 8707709969688055742500) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 4764852231) (lf 3408145) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 6715425569931664982032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026805) (lf 475182) (lf 35738222026805) (lf 35738222026805)) (node (lf 614427) (lf 1098994319501459506) (lf 614427) (lf 614427))) (node (node (lf 42334217805837) (lf 3506485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 6715425574329711493144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 1117015860944044090) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 9002947931467330224136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316510998665) (lf 3473761) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365801) (lf 136347495284764) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 950373879711924232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 6936714443421567451156) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10330573028832560988180) (lf 12080144436) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702859460787) (lf 864783491727212584) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972254741) (lf 950352990869733412) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 7231970444888118886438) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 801737494453698608) (lf 155659)) (node (lf 10478164980977407000588) (lf 13691543628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11437512781245968695318) (lf 8265006128515753967656) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 581655) (lf 116009617260582) (lf 581655) (lf 581655))) (node (node (lf 79790579942186610048679940) (lf 3473693) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 7600977371862391160848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114341535) (lf 900818886352912436) (lf 17114341535) (lf 17114341535)) (node (lf 6241820701) (lf 1071972722945146948) (lf 6241820701) (lf 6241820701))) (node (node (lf 25839664226311) (lf 3408193) (lf 25839664226311) (lf 25839664226311)) (node (lf 33538124849165) (lf 7527136356769936703512) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 139650862661696) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 6494019602851450667020) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 1008911876090232860) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 950367282910494732) (lf 1712209) (lf 1712209)) (node (lf 139654017663182) (lf 8781496937186935144468) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1098976173398360114) (lf 7158066364012550996100)) (node (lf 10671546511) (lf 7526956208386795044880) (lf 10671546511) (lf 10671546511)) (node (lf 66524816023607) (lf 918828887084220460) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575))) (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 954846689523630104) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581233) (lf 139650057355316) (lf 1581233) (lf 1581233)) (node (lf 15101305041) (lf 6936615357632695353352) (lf 15101305041) (lf 15101305041))) (node (node (lf 927828394321764486) (lf 3195211) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915728511117) (lf 819741997224149020) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 139651802185806) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711753897) (lf 8707709956493916209164) (lf 16711753897) (lf 16711753897))) (node (node (lf 117108257235077) (lf 10939924496) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089971177462849698) (lf 9371702681051725103134) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 6510223433) (lf 950357387439915022) (lf 6510223433) (lf 6510223433)) (node (lf 16846332147) (lf 6936777502612443775012) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 9003074060844199149628) (lf 10000375941)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 94300641436780481642561560) (lf 9150539918246993887276) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564368537) (lf 1062972119417978928) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624254603) (lf 3178801) (lf 13624254603) (lf 13624254603)) (node (lf 11879653513) (lf 92369177608216) (lf 11879653513) (lf 11879653513)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 7674638242969750470664) (lf 1876163) (lf 1876163))) (node (node (lf 10035389090457605734408) (lf 3539285) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189316623) (lf 94561087356956) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 1004392885984198664) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 8707655914397899292686) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 13087604776) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286613) (lf 7600923336363444011038) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229322190992) (lf 1004399483859370004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905641205941) (lf 9003074047650059616292) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13355786375) (lf 3391763) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 7084369458605781860368) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 12885426222) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810635) (lf 116012436029496) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017453136196747268) (lf 3506487) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 9150395792063801491480) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 7527172407557188288576) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 639588116658765836) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3195235) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941189333009) (lf 864790088797028380) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806735) (lf 1062972116733624328) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 6936723450620822208532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893333) (lf 1144021519950659638) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 1144006672784932904) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 950357388916310052) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 9002857875967457067046) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204357) (lf 17114816751) (lf 936845484885475376) (lf 1204357)) (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 12282388631) (lf 7822338313941447966760) (lf 12282388631) (lf 12282388631)) (node (lf 1827033) (lf 950367284655325222) (lf 1827033) (lf 1827033))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875314855) (lf 123154966773776) (lf 127005875314855) (lf 127005875314855)) (node (lf 139650863120542) (lf 7822284277342989189172) (lf 139650863120542) (lf 139650863120542)) (node (lf 14832804045) (lf 1071979320820219984) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789794823) (lf 3522881) (lf 43432789794823) (lf 43432789794823)) (node (lf 90673421238059478307651596) (lf 9150449835259330035736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 116561655005256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892551) (lf 9002776796880513089548) (lf 1892551) (lf 1892551))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995944592) (lf 13690830876) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523155985) (lf 1071979316256817164) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976913) (lf 747687701855387684) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 9002857882564526833714) (lf 2483101701)) (node (lf 12953313425) (lf 819734300642738192) (lf 12953313425) (lf 12953313425)) (node (lf 35737953542185) (lf 98967589650476) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1071979318270083114) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399558) (lf 3424553) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 711652307900809240) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 954863182198292534) (lf 614467) (lf 614467)) (node (lf 942181) (lf 7674512142180183867400) (lf 942181) (lf 942181))) (node (node (lf 26939175854093) (lf 3457357) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304812884133) (lf 1116979577059786780) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 136354475212896) (lf 59928820162573) (lf 59928820162573)) (node (lf 136354878521512) (lf 9003074034455920082956) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1004406080526581774) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224480056519836713138) (lf 846766893926121508) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 774698304637599760) (lf 1351843) (lf 1351843)) (node (lf 32439015923739) (lf 139649520484396) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1099000916437008432) (lf 16711885001) (lf 16711885001))) (node (node (lf 13624500363) (lf 3309873) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 7527046284777389129752) (lf 32438747488267) (lf 32438747488267)) (node (lf 117111747289221) (lf 954868679756480570) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 7231970428395444469768) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059469) (lf 3539287) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049810471) (lf 918828887084204060) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1004399483054063624) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 7674692289463813898254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6715326495144419672198) (lf 105564055535662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 950367283447365652) (lf 696403) (lf 696403)) (node (lf 1117027414004498612) (lf 792724797640802342) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 11208417415) (lf 3227925) (lf 11208417415) (lf 11208417415)) (node (lf 125906229502117) (lf 918813493921529872) (lf 125906229502117) (lf 125906229502117)) (node (lf 33538661785629) (lf 1117005965339246638) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728715) (lf 130856044576824) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3277113) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538124898341) (lf 7379517368183718068248) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 6272559594774731063308) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 3178861) (lf 14027202705) (lf 14027202705)) (node (lf 3288719377) (lf 900819985864507420) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 950340894631034892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960495) (lf 792714902036152340) (lf 7449960495) (lf 7449960495))) (node (node (lf 14563877001) (lf 1597498) (lf 14563877001) (lf 14563877001)) (node (lf 846776247694688404) (lf 98967321215016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704470204565) (lf 1004406082002976804) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 6936768498711723900970) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 8523817057) (lf 8781496952580097933360) (lf 1204359)) (node (lf 1288081172555022350) (lf 15033983072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16577388711) (lf 9371873823335123632168) (lf 16577388711) (lf 16577388711)) (node (lf 1728711) (lf 1071979318001647654) (lf 1728711) (lf 1728711))) (node (node (lf 110511187370119) (lf 3522847) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 756688302966538264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 1099008065611399276) (lf 1040479) (lf 1040479))) (node (node (lf 81605370723237347941498886) (lf 3260741) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460059301) (lf 7822338305145354944536) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 113263388508236) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 7674638245168773726220) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439284441139) (lf 15033171996) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412305) (lf 950349690858405902) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449747505) (lf 6936741473815424745508) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 1071960072789655608) (lf 4630618117)) (node (lf 15100747921) (lf 1116971880478375952) (lf 15100747921) (lf 15100747921)) (node (lf 66524279119897) (lf 11543199788) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967257) (lf 116010288349232) (lf 8120967257) (lf 8120967257))) (node (node (lf 1812045835) (lf 3244331) (lf 1812045835) (lf 1812045835)) (node (lf 92919941079177) (lf 86871619387416) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 6936714436824497684488) (lf 942183) (lf 942183))) (node (node (lf 44533509398543) (lf 3440975) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707709976289488486564) (lf 819747494782369820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 116010288668720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 6494001589552452780046) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 100060054863900) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 8264952079822667284510) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858284177) (lf 1071972719321268238) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528305913909) (lf 1071946878650089508) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 1008885487811018768) (lf 1351717) (lf 1351717)) (node (lf 11585104750433446281242) (lf 864791188308672558) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1007709) (lf 950373882530496562) (lf 1007709) (lf 1007709))) (node (node (lf 15944059559941) (lf 3277107) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884478223274941366282) (lf 810731499300438040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 13422362682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283))) (node (node (lf 11879456911) (lf 3318163) (lf 11879456911) (lf 11879456911)) (node (lf 11142328842871013457958) (lf 109955994992668) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8707854109071898132676) (lf 950362884595482632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 8781587005880947834894) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759285257) (lf 819754099167117364) (lf 31337759285257) (lf 31337759285257)) (node (lf 64324987297813) (lf 136350046027806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 1071972719723921428) (lf 1728707) (lf 1728707)) (node (lf 1117027413064843444) (lf 801731996895559718) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 13745036271623) (lf 3408153) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526037914533249156) (lf 7527136352371890192400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11658630518499183001628) (lf 15033172014) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1663131) (lf 1004417078730031164) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835717) (lf 3440955) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723179) (lf 100065759117336) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101460473106039095304) (lf 7822347334334842257472) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443613413) (lf 6272631652368769122316) (lf 16443613413) (lf 16443613413))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416572945) (lf 12214255644) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967695) (lf 950352989259120652) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 6936777493816350752788) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959660571) (lf 954870336271843392) (lf 3959660571) (lf 3959660571)) (node (lf 1098981675319459988) (lf 7822239234749645635624) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9002984002601856041108) (lf 1062972118612672548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437720) (lf 9002803834970951778346) (lf 136905708437720) (lf 136905708437720)))))) (node (node (node (node (node (lf 90117) (lf 17114816755) (lf 8707709972986590625834) (lf 90117)) (node (lf 33537051025429) (lf 12885450816) (lf 33537051025429) (lf 33537051025429)) (node (lf 65424767508519) (lf 7527136365566029725736) (lf 65424767508519) (lf 65424767508519)) (node (lf 680007) (lf 950356289538883622) (lf 680007) (lf 680007))) (node (node (lf 40133852274697) (lf 3375389) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 7527172381168909221904) (lf 56628540203047) (lf 56628540203047)) (node (lf 105565801316524) (lf 9150404814656219037748) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510321741) (lf 1098994320172548156) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 3309885) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350157) (lf 1116976278525132824) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 9150593972437638709312) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 6494001588452941152268) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 918839882200645660) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 116007872430092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 1098959680723943444) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1597579) (lf 8120967233) (lf 846774590507515954) (lf 1597579)) (node (lf 1302679) (lf 6346364587667236257808) (lf 1302679) (lf 1302679)) (node (lf 66524279136309) (lf 819749693805674540) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826967) (lf 116009885696042) (lf 1826967) (lf 1826967))) (node (node (lf 110511187435657) (lf 3309861) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 83566776254488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187618913452080) (lf 9371954894725486215220) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 7674476113383164837896) (lf 1826975) (lf 1826975))) (node (node (lf 7600770206283894702214) (lf 3424585) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 136349643374616) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 116562057658446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16711983305) (lf 1062926485121597452) (lf 16711983305) (lf 16711983305))) (node (node (lf 117108257235091) (lf 107212047613968) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031319405306755432466) (lf 7600815249972386922526) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223437) (lf 1004396184921784334) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 8707655926492527198244) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 8707800054874742849596) (lf 10000343173)) (node (lf 123158188507288) (lf 7084306408210998558736) (lf 123158188507288) (lf 123158188507288)) (node (lf 94298575369917379513745432) (lf 112161729380396) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101272277) (lf 1004410480854859824) (lf 15101272277) (lf 15101272277))) (node (node (lf 9597722763) (lf 3506477) (lf 9597722763) (lf 9597722763)) (node (lf 97318121808009) (lf 7527028270378879615000) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7674611221371986198536) (lf 1892581) (lf 1892581))) (node (node (lf 10035389073414974177288) (lf 3424597) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189349415) (lf 954855485616750620) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1004380791356112904) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 6567833601843698991118) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412517) (lf 1008893184392511518) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 950350790772703252) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641320661) (lf 8781496945983028166692) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026797) (lf 954868679756480558) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007643) (lf 116011093688376) (lf 1007643) (lf 1007643))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 810731499703140376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 15033172026) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069))) (node (node (lf 114908697043081) (lf 3514795) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365777) (lf 376860) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 936823495659749384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233580) (lf 7674584206371291693076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84628054252196339615170568) (lf 13087703092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99517816152213) (lf 927833887449923624) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 1004396186398179364) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114800375) (lf 7674692302657953431590) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833463) (lf 6936777509209513541680) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 13691805772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11437512781245968597014) (lf 9150449844055423057960) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 974871) (lf 122606687027238) (lf 974871) (lf 974871))) (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 112159850332176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114259615) (lf 12080070708) (lf 17114259615) (lf 17114259615)) (node (lf 6241755165) (lf 1098994320709419076) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3440961) (lf 25840603766799) (lf 25840603766799)) (node (lf 59927477723173) (lf 7600923333064909127704) (lf 59927477723173) (lf 59927477723173)) (node (lf 14564335817) (lf 7600977402648716738632) (lf 14564335817) (lf 14564335817)) (node (lf 6912794663) (lf 6936741460621285212172) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446778294416) (lf 12885426204) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523156041) (lf 950373879980359692) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017630414) (lf 9002857866071852417044) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7674692309255023198258) (lf 1089541)) (node (lf 10671562897) (lf 83572547584016) (lf 10671562897) (lf 10671562897)) (node (lf 31339772715033) (lf 954857684640055340) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 950373881993625642) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 1116976278524887064) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953559217) (lf 864791188308705334) (lf 12953559217) (lf 12953559217)) (node (lf 1013431976714764496) (lf 7674485120582419595272) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927828394254614662) (lf 3244363) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304812916909) (lf 864777994168942620) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 123159530176596) (lf 59928551710733) (lf 59928551710733)) (node (lf 136354878750920) (lf 8781496932788888633356) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 117110136316053) (lf 13087408144) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 774706000413687838) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 116008006647822) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 7674647265562168016932) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 9003083068043453907004) (lf 11074117765)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 116559775957036) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 1071972721602969648) (lf 15101272265) (lf 15101272265))) (node (node (lf 10403045515) (lf 3211569) (lf 10403045515) (lf 10403045515)) (node (lf 792726454291169416) (lf 774702701878804504) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117111478853765) (lf 900825483422728250) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060967) (lf 810742494416699420) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 950350789967396872) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 8781442890692871716878) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 12282159251) (lf 12282159251)) (node (lf 64325524332597) (lf 8265006123018195828766) (lf 64325524332597) (lf 64325524332597)) (node (lf 1008921229322158224) (lf 950357387842568212) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641074869) (lf 6494019617145101828134) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10134610055) (lf 3424531) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 9150404794865009737744) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064438813) (lf 1008916274136809518) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056413) (lf 122609505796152) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017453136398098436) (lf 3178809) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350187) (lf 98966247473176) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 7600959383852160712768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 6936615359831718608908) (lf 7852564549) (lf 7852564549))) (node (node (lf 11879456905) (lf 3228003) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 954862082686615580) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 1071972718918615048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307430383788) (lf 6494019607249497178132) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 84122774184073) (lf 123156241842234) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460773) (lf 810740295796162600) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 116009483042852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 8781532975879558823974) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335429) (lf 17114783983) (lf 7231970450385677025328) (lf 1335429)) (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16577388723) (lf 112161460944936) (lf 16577388723) (lf 16577388723)) (node (lf 1777863) (lf 950373881725190182) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 819747502366670982) (lf 136349106503696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 17047224478) (lf 9150449850652492824628) (lf 17047224478) (lf 17047224478)) (node (lf 123160135106764) (lf 1098994321514725456) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 105563317338136) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 123158724870216) (lf 5302231115) (lf 5302231115)) (node (lf 1892519) (lf 792710503989641228) (lf 1892519) (lf 1892519))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995911824) (lf 13825064988) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465225) (lf 1098994316951322636) (lf 5436465225) (lf 5436465225)) (node (lf 7449976881) (lf 6936723459416915230756) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8707800049377184710706) (lf 4630585349)) (node (lf 15100797073) (lf 79168729743376) (lf 15100797073) (lf 15100797073)) (node (lf 35737953542169) (lf 819749694074175532) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 1098994318964588586) (lf 8120901717) (lf 8120901717))) (node (node (lf 7379454317793767399556) (lf 3457321) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920724719606218145828) (lf 7084261376612771282968) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1614019) (lf 12214288438) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 8707529810309797806088) (lf 827459) (lf 827459))) (node (node (lf 44531361898509) (lf 3490125) (lf 44531361898509) (lf 44531361898509)) (node (lf 130303739076749) (lf 10603446300) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 136354744303784) (lf 6936642382528994508814) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 954862087250813074) (lf 10201096216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538930286643) (lf 10603577374) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085573325) (lf 950367283044712462) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 882795691481956388) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 94567664025616) (lf 1368227) (lf 1368227)) (node (lf 67623924949035) (lf 954862082686615598) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 116010422566962) (lf 14564270233) (lf 14564270233))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 58827831894059) (lf 7822194189957278826520) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172896167502018) (lf 1008911876090232890) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 7674692286165279014920) (lf 1892515) (lf 1892515))) (node (node (lf 9731956873) (lf 3359067) (lf 9731956873) (lf 9731956873)) (node (lf 61026049810447) (lf 11543085084) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 950357387037261832) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 8707709957593427836942) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 105557613084718) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 113260301500446) (lf 33538661720085) (lf 33538661720085)) (node (lf 942163) (lf 950373880517230612) (lf 942163) (lf 942163)) (node (lf 1117027414004367540) (lf 6936768496512700645414) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 1008885487811117072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95507501207548606221221916) (lf 13825065006) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2056403) (lf 134154579509304) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 3326265) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 7822338327135587500096) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269))) (node (node (lf 7674638247921714299016) (lf 3244397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416605713) (lf 918834384642424860) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644899552838074382) (lf 950349690724188172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 6936768486617095995412) (lf 7449927759) (lf 7449927759))) (node (node (lf 972861642219094152) (lf 900827140743299136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098981675319574692) (lf 819747495050919976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 950367284521107492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131065) (lf 7231916403891613597738) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1335431) (lf 1040481) (lf 9002857881465015205936) (lf 1335431)) (node (lf 10671579287) (lf 1144037463741677664) (lf 10671579287) (lf 10671579287)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023635) (lf 1098994318696153126) (lf 2023635) (lf 2023635))) (node (node (lf 92918464454789) (lf 3178789) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981061849222) (lf 774702701744455704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 113261777895476) (lf 35738222010417) (lf 35738222010417)) (node (lf 778271) (lf 1099009165123027054) (lf 778271) (lf 778271))) (node (node (lf 113809185431691) (lf 3293509) (lf 113809185431691) (lf 113809185431691)) (node (lf 95119232770189) (lf 112160387203096) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8707655913298387664908) (lf 15503777959) (lf 15503777959))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439284424723) (lf 16643981340) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465169) (lf 1004392886386851854) (lf 5436465169) (lf 5436465169)) (node (lf 893009) (lf 8707628904894762926116) (lf 893009) (lf 893009)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 1098981670956531768) (lf 2483200005)) (node (lf 15101075609) (lf 9663905808) (lf 15101075609) (lf 15101075609)) (node (lf 35737953443865) (lf 105564659515436) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288921) (lf 122607358115888) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885787659) (lf 3260715) (lf 2885787659) (lf 2885787659)) (node (lf 11342766245) (lf 6641584554839210524696) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 747672308692598792) (lf 942187) (lf 942187))) (node (node (lf 26939175837705) (lf 3457359) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707655931444491223180) (lf 92362869375004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 130856044576863) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 6936723447322287325198) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 107215269134364) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834789) (lf 9150395795362336374814) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085573265) (lf 1071979316391034894) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724918087124272316468) (lf 1098968476816965668) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 1116971880478523408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11585104750433446215706) (lf 12214255662) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 761883) (lf 1062965522482430002) (lf 761883) (lf 761883))) (node (node (lf 24740957921293) (lf 3309875) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 83566776401944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 13690830906) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 8781532959386884407304) (lf 1990851) (lf 1990851))) (node (node (lf 14026940559) (lf 3375457) (lf 14026940559) (lf 14026940559)) (node (lf 11142328842871013457934) (lf 112155286683676) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8117504253868195217548) (lf 1004406080123928584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 8781713106670514438158) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48932092846101) (lf 878307492533633076) (lf 48932092846101) (lf 48932092846101)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 1098994317488193556) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 6936777503711955402790) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133315338247) (lf 3424537) (lf 40133315338247) (lf 40133315338247)) (node (lf 8412526040113556504708) (lf 7600923328666862616592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 16643981358) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056347) (lf 1062965523153518652) (lf 2056347) (lf 2056347))) (node (node (lf 774698310208405636) (lf 3506491) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 864774695634288664) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460473106039078920) (lf 8265069192104676802624) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676933) (lf 6493992581253686394892) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 105557411708956) (lf 4362477609) (lf 4362477609)) (node (lf 131405532717255) (lf 1004396184787566604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 7674647256766074994708) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959676955) (lf 1008911880586788928) (lf 3959676955) (lf 3959676955)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1071972720797663268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 6936777505910978658346) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 17114816747) (lf 8781496949281563050026) (lf 90119)) (node (lf 33537050976269) (lf 13087801408) (lf 33537050976269) (lf 33537050976269)) (node (lf 11437233557518980268054) (lf 7600923341861002149928) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 679959) (lf 1004399485067329574) (lf 679959) (lf 679959))) (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 7600959357463881646096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953510047) (lf 100067638165556) (lf 12953510047) (lf 12953510047)) (node (lf 6510321693) (lf 950373883738456132) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59927477755949) (lf 10201022488) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 123158187999296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 6936723446222775697420) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 927847081589604380) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125297806) (lf 122604942196748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017663206) (lf 7674692292762348781588) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 1335443) (lf 794689) (lf 936846584397103154) (lf 1335443)) (node (lf 1302671) (lf 684626311284719632) (lf 1302671) (lf 1302671)) (node (lf 35737953558569) (lf 94561892679724) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 950362886877184042) (lf 2023623) (lf 2023623))) (node (node (lf 110512261177481) (lf 3326245) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061863) (lf 864774695634042904) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953559217) (lf 136351522422836) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 8781280757807751200776) (lf 1843297) (lf 1843297))) (node (node (lf 927820697673220230) (lf 3457353) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318390243469) (lf 139648178307096) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 16711983273) (lf 7231970430594467725324) (lf 16711983273) (lf 16711983273))) (node (node (lf 117110136283283) (lf 864780748316999696) (lf 117110136283283) (lf 117110136283283)) (node (lf 133602945179827) (lf 8264898036627138740254) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395921) (lf 950356287928270862) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 9002803831672416895012) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 8781587031169715273788) (lf 11074084997)) (node (lf 123158188507280) (lf 7379454313390888255504) (lf 123158188507280) (lf 123158188507280)) (node (lf 94300641436780481776877608) (lf 113261241024556) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14564368585) (lf 950373882396278832) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403029131) (lf 3457327) (lf 10403029131) (lf 10403029131)) (node (lf 11879653541) (lf 7822176175558769311768) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943859833552900) (lf 123157516910646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 792708304966385672) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750796) (lf 3473749) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189349391) (lf 1116985074618007580) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 950340894362599432) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 6936768483318561112078) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412501) (lf 10603675678) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322191048) (lf 950352989795991572) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905641320629) (lf 9002857874867945439268) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 98965710602256) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026781) (lf 1008911876090232878) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608356753915930) (lf 122608163455032) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000833945388945089052676) (lf 3408183) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128654337392778) (lf 7084360455804573614104) (lf 128654337392778) (lf 128654337392778)) (node (lf 13490512007) (lf 16643981370) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 6272532573176966791180) (lf 7852630117) (lf 7852630117))) (node (node (lf 11879456909) (lf 3539297) (lf 11879456909) (lf 11879456909)) (node (lf 3288719405) (lf 819754091852234780) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 1004417075240370184) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 8781388850795878055956) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573028832560988168) (lf 12215148598) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702322573477) (lf 1008898681950552104) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995510293) (lf 950356289404665892) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 8707709970787567370278) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1106053) (lf 14093884496544902529118) (lf 7674647272159237783600) (lf 1106053)) (node (lf 10478164998020038606860) (lf 13826023502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11437512780695877238806) (lf 105564391079976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038938879508502) (lf 950362886608748582) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 113259361976336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12886392990) (lf 7379562419573154644020) (lf 12886392990) (lf 12886392990)) (node (lf 15101305045) (lf 1062965524495695952) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789811215) (lf 3473729) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399305) (lf 112163608428616) (lf 14027399305) (lf 14027399305)) (node (lf 1958119) (lf 7231889365801174908940) (lf 1958119) (lf 1958119))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944616) (lf 1144019866924613660) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412365) (lf 1062965519932293132) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 7674728321559367811092) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 872488965) (lf 3195139) (lf 8707709977384637136946) (lf 872488965)) (node (lf 12953313433) (lf 711647907975233552) (lf 12953313433) (lf 12953313433)) (node (lf 66524279136297) (lf 11543101484) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1062965521945559082) (lf 1777753) (lf 1777753))) (node (node (lf 7379454313395251101828) (lf 3260711) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 10200776728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 900819985864540214) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 6493920521460625080328) (lf 843877) (lf 843877))) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 900806791724777500) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 136353669906516) (lf 59928820162629) (lf 59928820162629)) (node (lf 136354878750888) (lf 9002857861673805905932) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 117110136283269) (lf 756688304778575896) (lf 117110136283269) (lf 117110136283269)) (node (lf 1089970077883973778) (lf 774706001218994206) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436416017) (lf 122605076414478) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 8781451909986754379812) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 8781713142954398154832) (lf 13221601413)) (node (lf 352291) (lf 774698303832293392) (lf 352291) (lf 352291)) (node (lf 33539064422427) (lf 123156845821996) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950553) (lf 1071979318672736304) (lf 16711950553) (lf 16711950553))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 918839882200645690) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 846751500763332616) (lf 1925351) (lf 1925351))) (node (node (lf 9731956877) (lf 3424599) (lf 9731956877) (lf 9731956877)) (node (lf 61026184060943) (lf 819749693805658140) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960662733) (lf 950352988990685192) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 6936777490517815869454) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282224791) (lf 11544059948) (lf 12282224791) (lf 12282224791)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 116008409301012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134705544077493) (lf 6936741474914936373286) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 100065222246416) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977629) (lf 13690830894) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810587) (lf 129756532932664) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743115) (lf 3211577) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 819738698957897752) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 7674485122781442850828) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026940553) (lf 3309923) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622097) (lf 12080021532) (lf 35737416622097) (lf 35737416622097)) (node (lf 100948774286038799349235726) (lf 1071979315988381704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6936741465019331723284) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 123158389325882) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460757) (lf 7084360464600666636328) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 122606552809508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 8781587019075087368230) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1597573) (lf 1148555360443678942) (lf 7674692308155511570480) (lf 1597573)) (node (lf 1288081172555055126) (lf 15033720928) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 135801968418983) (lf 8265069178910537269288) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 1062965521677123622) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499207) (lf 3473695) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981128999074) (lf 139647641436176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 139650863120542) (lf 105565196386356) (lf 139650863120542) (lf 139650863120542)) (node (lf 794719) (lf 1071986467847127148) (lf 794719) (lf 794719))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292621) (lf 9371810764144247308312) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214667) (lf 136352864600136) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 6936768482219049484300) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446778294416) (lf 14227767324) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523123217) (lf 950340894765252622) (lf 44535523123217) (lf 44535523123217)) (node (lf 909393) (lf 7674593222366639472676) (lf 909393) (lf 909393)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 936852081955274808) (lf 1409392645)) (node (lf 15101075615) (lf 864770297587531792) (lf 15101075615) (lf 15101075615)) (node (lf 66524816023605) (lf 7527091331768779194412) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 950357389721616432) (lf 5973385241) (lf 5973385241))) (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 10920724719606218145800) (lf 7379409281792660979736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 8781316786604770230280) (lf 827427) (lf 827427))) (node (node (lf 26939175854089) (lf 3359055) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304812884109) (lf 92362064068636) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468941) (lf 139654620758136) (lf 59929625468941) (lf 59929625468941)) (node (lf 1925227) (lf 8781316789903305113614) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 13087473688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 1144001175226794014) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858316945) (lf 1004417075643023374) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159701) (lf 936838887815708708) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 819734300642885648) (lf 1400995) (lf 1400995)) (node (lf 11584825526706189451290) (lf 12080021550) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711884953) (lf 950362887414054962) (lf 16711884953) (lf 16711884953))) (node (node (lf 1155085) (lf 3195187) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8264916047727113371672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 12885426234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015049) (lf 3391835) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026049777679) (lf 98959536537628) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 116007603994632) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 8781496933888400261134) (lf 7315693645) (lf 7315693645))) (node (node (lf 31337759301653) (lf 1335342) (lf 31337759301653) (lf 31337759301653)) (node (lf 64325524299813) (lf 116558836432926) (lf 64325524299813) (lf 64325524299813)) (node (lf 679955) (lf 1004417076045676564) (lf 679955) (lf 679955)) (node (lf 9150688575524852891828) (lf 7674638259462424887334) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7305658333200028598407) (lf 3326229) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 9664151568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11658630518499585720364) (lf 1144027563506122798) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1728667) (lf 950367286131720252) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787525) (lf 3359035) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 7822239225953552613400) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460473106039095364) (lf 9150503900445091135552) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876165) (lf 6936642381429482881036) (lf 1876165) (lf 1876165))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 954863182198259740) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967755) (lf 1004392886252634124) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 8707655917696434176020) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1269787) (lf 1269787)) (node (lf 1098981675319574676) (lf 7084369471799921393704) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8117540287063797563540) (lf 1004417077119418404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130805) (lf 7674638261661448142890) (lf 16712130805) (lf 16712130805))))) (node (node (node (node (lf 1597575) (lf 1040449) (lf 8707746005082144538672) (lf 1597575)) (node (lf 10671579279) (lf 16644595832) (lf 10671579279) (lf 10671579279)) (node (lf 35737953558581) (lf 123156577386536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 950356289807319082) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499205) (lf 3195173) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 83565970948120) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 116560312827956) (lf 4362575929) (lf 4362575929)) (node (lf 1843423) (lf 5239505895649074839560) (lf 1843423) (lf 1843423))) (node (node (lf 113809185431687) (lf 3342661) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739125925) (lf 113259898847256) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 16711999689) (lf 8781442889593360089100) (lf 16711999689) (lf 16711999689))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 17046683676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 950350790370050062) (lf 53331750395977) (lf 53331750395977)) (node (lf 892977) (lf 792723698129174564) (lf 892977) (lf 892977)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7674728343549600366652) (lf 4630683653)) (node (lf 15101075601) (lf 711647909048991760) (lf 15101075601) (lf 15101075601)) (node (lf 66524816023593) (lf 7822320301741961707564) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901705) (lf 950362887279837232) (lf 8120901705) (lf 8120901705))) (node (node (lf 5033271307) (lf 3309867) (lf 5033271307) (lf 5033271307)) (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 55530505183301) (lf 109963377180726) (lf 55530505183301) (lf 55530505183301)) (node (lf 876611) (lf 6936723444023752441864) (lf 876611) (lf 876611))) (node (node (lf 44531361882121) (lf 3539279) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709976289488486540) (lf 864783491727163420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 950336496316022792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 8707610878401625505806) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 1335324) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 98966650126366) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556937) (lf 1098994317085540366) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 7231970443788607258660) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1543626759) (lf 3293455) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 9664053264) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11585104749883086422042) (lf 105557411708974) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 680011) (lf 1071972721737187378) (lf 680011) (lf 680011))) (node (node (lf 42333143965709) (lf 3326259) (lf 42333143965709) (lf 42333143965709)) (node (lf 94569476931722) (lf 864774695634190360) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302198343) (lf 13825065018) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559503) (lf 3408225) (lf 114910844559503) (lf 114910844559503)) (node (lf 11142328842871013425166) (lf 113254932529180) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707800064226900869260) (lf 950367282642059272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 6567779561946705330196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330428896601853558792) (lf 12080021539) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996995749) (lf 94569274638376) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 950350791846445092) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 846767993437749286) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 22541666164743) (lf 3473689) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 12886450356) (lf 17046683694) (lf 12886450356) (lf 12886450356)) (node (lf 9224371956932425629850) (lf 1062972120223285308) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918813498284261508) (lf 3178813) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538393350181) (lf 900803493190123544) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 113262583201856) (lf 13490512069) (lf 13490512069)) (node (lf 15906676901) (lf 738667308461096972) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 112155286781980) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 950356287794053132) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 9002812830075578630164) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3959644179) (lf 1008913531800387648) (lf 3959644179) (lf 3959644179)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 1071979317867429924) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 846770192461004842) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 155655) (lf 139654823035114) (lf 9002857878166480322602) (lf 155655)) (node (lf 10478020865789331144716) (lf 13423370312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11437512781245968695334) (lf 7822284270745919422504) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 974919) (lf 950357389050527782) (lf 974919) (lf 974919))) (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 109960827043856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114341559) (lf 864790088797077556) (lf 17114341559) (lf 17114341559)) (node (lf 6241820749) (lf 1062965523690389572) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 7379562404179991855128) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270277) (lf 136352327729216) (lf 14564270277) (lf 14564270277)) (node (lf 7449927719) (lf 8781397853597086302220) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 954868679756480540) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092016033906830) (lf 950362884863918092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 8707709960891962720276) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 1597587) (lf 1729451534196670528) (lf 1071954575231483954) (lf 1597587)) (node (lf 10671579279) (lf 7084234350616960499728) (lf 10671579279) (lf 10671579279)) (node (lf 35737953558553) (lf 864785690750468140) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1004406082405629994) (lf 1630359) (lf 1630359))) (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 918817891967795224) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581245) (lf 9372062981116543303732) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 6493893499862860808200) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 927828394321764490) (lf 3539273) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130304007577765) (lf 86864505847836) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 136353267253326) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369576617) (lf 7674692288364302270476) (lf 15369576617) (lf 15369576617))) (node (node (lf 99516071190661) (lf 878307490117713936) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 92369580261406) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5436448785) (lf 1004399483456716814) (lf 5436448785) (lf 5436448785)) (node (lf 8255332403) (lf 801730897383931940) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 13221568645) (lf 3211529) (lf 8781713131959281877052) (lf 13221568645)) (node (lf 123158188458128) (lf 7600815242275805528080) (lf 123158188458128) (lf 123158188458128)) (node (lf 94300641405253634983526424) (lf 8265096202707324796972) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885013) (lf 1062965522348212272) (lf 16711885013) (lf 16711885013))) (node (node (lf 11476770955) (lf 3522863) (lf 11476770955) (lf 11476770955)) (node (lf 11342749833) (lf 9150341748868272947224) (lf 11342749833) (lf 11342749833)) (node (lf 117111747322053) (lf 136351656640566) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 6936768480020026228744) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605750792) (lf 3490133) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026184060971) (lf 11274616860) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871693) (lf 950349690455752712) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 7674638246268285353998) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 11275624488) (lf 10268893319) (lf 10268893319)) (node (lf 33538930286629) (lf 7379562407478526738462) (lf 33538930286629) (lf 33538930286629)) (node (lf 941365585509941392) (lf 950356288330924052) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641205973) (lf 8781587017975575740452) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 9371756716550672252944) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064504365) (lf 1116998268757737518) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810643) (lf 116011630624824) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 17046683706) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 6493893502061884063756) (lf 7315693637) (lf 7315693637))) (node (node (lf 14026940557) (lf 3162467) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622121) (lf 98959939239964) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523139599) (lf 1062965519663857672) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307833036972) (lf 9002749779680795328532) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10330573028832560971784) (lf 13087719478) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322573461) (lf 11274666024) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045589) (lf 1004399484933111844) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8781496947082539794470) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1138821) (lf 17114816759) (lf 846773490995888176) (lf 1138821)) (node (lf 10478164998020038557708) (lf 14228414548) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12282388647) (lf 109962437656616) (lf 12282388647) (lf 12282388647)) (node (lf 1777875) (lf 1004406082137194534) (lf 1777875) (lf 1777875))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 116557896908816) (lf 100616656707719) (lf 100616656707719)) (node (lf 17047224502) (lf 7527136372163099492404) (lf 17047224502) (lf 17047224502)) (node (lf 15101305037) (lf 1071972723750453328) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863553039) (lf 3506497) (lf 43433863553039) (lf 43433863553039)) (node (lf 59927477723149) (lf 8265006119719660945432) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270217) (lf 113263120072776) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 8707628891700623392780) (lf 2023655) (lf 2023655))) (node (node (lf 15944596496389) (lf 3416479) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318323159184) (lf 13422362652) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465229) (lf 1071972719187050508) (lf 5436465229) (lf 5436465229)) (node (lf 909421) (lf 6272640672762163413028) (lf 909421) (lf 909421)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8781496953679609561138) (lf 1409359877)) (node (lf 15100797081) (lf 79167924437008) (lf 15100797081) (lf 15100797081)) (node (lf 66524279136281) (lf 7527082324569524437036) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 1071972721200316458) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379454317793297612932) (lf 3326247) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 6198817661073102192664) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 918834384642457654) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7231790284410349322248) (lf 876645) (lf 876645))) (node (node (lf 9346855575561) (lf 3391821) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915460010125) (lf 927828389891653660) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 126459139653800) (lf 8707745985290935238668) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 810731505810817156) (lf 878307490654584856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1089971177395601554) (lf 8264916051025648255006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223377) (lf 950362884998135822) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 9002812838871671652388) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 67624059232299) (lf 136350985551916) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272217) (lf 1098994319367241776) (lf 15101272217) (lf 15101272217))) (node (node (lf 11476885643) (lf 3260721) (lf 11476885643) (lf 11476885643)) (node (lf 32438747504683) (lf 6715389545532692463640) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377247941) (lf 927847081589604410) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 936823494652919816) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015053) (lf 3473751) (lf 97316511015053) (lf 97316511015053)) (node (lf 25841409253391) (lf 94561892663324) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 950356287525617672) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 846754799298215950) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159239) (lf 13087637548) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864357) (lf 109961766567966) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 950362885400789012) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 6567833615037838524454) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499013) (lf 864770297587777552) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221912093) (lf 1008919572671741998) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826971) (lf 129757338239032) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787531) (lf 3227961) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416811) (lf 7084369463003828371480) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 8781289767206029213708) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559497) (lf 3342691) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477615) (lf 100059450884124) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465358) (lf 1098994316682887176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960527) (lf 6567833605142233874452) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876937) (lf 1335354) (lf 10268876937) (lf 10268876937)) (node (lf 134702322458773) (lf 7822230227550390878248) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 950362886474530852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 8781713119864653971494) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138823) (lf 1040505) (lf 8707709976285125509168) (lf 1138823)) (node (lf 1288081172555055118) (lf 15033172035) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12282290327) (lf 113260972589096) (lf 12282290327) (lf 12282290327)) (node (lf 1777815) (lf 1071972720931880998) (lf 1777815) (lf 1777815))) (node (node (lf 92919001325703) (lf 3490079) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035920284480454790) (lf 711652306021744664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 17047142558) (lf 109963242962996) (lf 17047142558) (lf 17047142558)) (node (lf 778319) (lf 1071986468652433516) (lf 778319) (lf 778319))) (node (node (lf 81605370651179753903570950) (lf 3227973) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577771) (lf 109961363914776) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 139651399532616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 7231916387398939181068) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 1004384090293698574) (lf 6510223439) (lf 6510223439)) (node (lf 909361) (lf 6494019616045590200356) (lf 909361) (lf 909361)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 1062952873400696888) (lf 2483134469)) (node (lf 12953264273) (lf 1008885487810871312) (lf 12953264273) (lf 12953264273)) (node (lf 31339638497305) (lf 100067101294636) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 1004400585250062384) (lf 6510288969) (lf 6510288969))) (node (node (lf 1006739467) (lf 3195179) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824421) (lf 9150296712871999160344) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 738665109437841416) (lf 876647) (lf 876647))) (node (node (lf 44531361898505) (lf 3408207) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936768500368374268044) (lf 810740295393411100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 116009886015530) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 6936714440123032567822) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813060) (lf 107213658325020) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573321) (lf 1062965520066510862) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306045013) (lf 1062939679261130788) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 864770297587679248) (lf 1466531) (lf 1466531)) (node (lf 11585104750433446281258) (lf 100059450884142) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 761931) (lf 950367285460631602) (lf 761931) (lf 761931))) (node (node (lf 15944059559947) (lf 3227955) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884532267570048622626) (lf 94568200896536) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 1008916274136809530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8781496930589865377800) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059465) (lf 3440987) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142049619144025096206) (lf 105557411610652) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306960629901) (lf 122604673761288) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 8781532962685419290638) (lf 7315693613) (lf 7315693613))) (node (node (lf 31337759301641) (lf 1597486) (lf 31337759301641) (lf 31337759301641)) (node (lf 64325524299797) (lf 123155906297886) (lf 64325524299797) (lf 64325524299797)) (node (lf 1745107) (lf 1062965520469164052) (lf 1745107) (lf 1745107)) (node (lf 1103514964915290292) (lf 8707655927592038826022) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11658617006051033448476) (lf 14227767342) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2056395) (lf 950373883201585212) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 3391803) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 112163071557696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876133) (lf 8707529812508821061644) (lf 1876133) (lf 1876133))) (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (node (lf 3288702993) (lf 1116992771199516700) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 950350790235832332) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 801722101290909716) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080612379) (lf 954868685058244672) (lf 2080612379) (lf 2080612379)) (node (lf 1098977826827436180) (lf 7527091329569755938856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1062965521542905892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114393) (lf 8707655929791062081578) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1204363) (lf 991329) (lf 8781713125362212110384) (lf 1204363)) (node (lf 1302683) (lf 17047249022) (lf 1302683) (lf 1302683)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 1004399485335765034) (lf 1827015) (lf 1827015))) (node (node (lf 92919001325701) (lf 3227941) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663461) (lf 810731499300290584) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 9150593965840568942644) (lf 4362575921) (lf 4362575921)) (node (lf 1827023) (lf 6493884492663606050824) (lf 1827023) (lf 1827023))) (node (node (lf 113810124972175) (lf 3375433) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884139) (lf 116558433779736) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 136353133035596) (lf 15772278987) (lf 15772278987)) (node (lf 16711999657) (lf 9002803818478277361676) (lf 16711999657) (lf 16711999657))) (node (node (lf 83418980840616371454885892) (lf 3211649) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319406406334308386) (lf 756691601904173086) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436448841) (lf 1004393985898496014) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 6936768495413189017636) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8707746011679214305340) (lf 4630814725)) (node (lf 105563720712336) (lf 86871082516496) (lf 105563720712336) (lf 105563720712336)) (node (lf 66524816023577) (lf 109962706092076) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973286937) (lf 1004406082808283184) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885804043) (lf 3326251) (lf 2885804043) (lf 2885804043)) (node (lf 11879653543) (lf 756688304174596120) (lf 11879653543) (lf 11879653543)) (node (lf 55531042054213) (lf 112162400469046) (lf 55531042054213) (lf 55531042054213)) (node (lf 942147) (lf 7674593206973476683784) (lf 942147) (lf 942147))) (node (node (lf 44533509398541) (lf 3375445) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707709974640019669132) (lf 900812289282998300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1004379691844468744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 6494019603950962294798) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691175955) (lf 1597468) (lf 3691175955) (lf 3691175955)) (node (lf 64325524299827) (lf 9150404802561591132190) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912724066449) (lf 1099000914155307022) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 7674692301558441803812) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 2617368583) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 1143993478645399568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 123151745237038) (lf 1548349) (lf 1548349)) (node (lf 1007691) (lf 1071979318806954034) (lf 1007691) (lf 1007691))) (node (node (lf 42334217707533) (lf 3375413) (lf 42334217707533) (lf 42334217707533)) (node (lf 128654404575394) (lf 10200924184) (lf 128654404575394) (lf 128654404575394)) (node (lf 4899528711) (lf 14227767354) (lf 4899528711) (lf 4899528711)) (node (lf 1597603) (lf 8781587002582412951560) (lf 1597603) (lf 1597603))) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 116553870065692) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 936823494854443016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 738671706507608084) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573011789929414664) (lf 12080930868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996995733) (lf 92362869424168) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 936839987327336486) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40134925950983) (lf 3490073) (lf 40134925950983) (lf 40134925950983)) (node (lf 30239724216359) (lf 9150449830861283524624) (lf 30239724216359) (lf 30239724216359)) (node (lf 12886450348) (lf 819754092120686644) (lf 12886450348) (lf 12886450348)) (node (lf 1810525) (lf 1071972722408276028) (lf 1810525) (lf 1810525))) (node (node (lf 7527046280383705464964) (lf 3244349) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 918817891968040984) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 8265096213702441074752) (lf 14027399367) (lf 14027399367)) (node (lf 16443547845) (lf 6936714439023520940044) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 3195253) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 475164) (lf 4362477585) (lf 4362477585)) (node (lf 131405532684431) (lf 1004399483322499084) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 846758097833099284) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 86871821664394) (lf 12885426211) (lf 86871821664394) (lf 86871821664394)) (node (lf 65424767508531) (lf 864783491727310888) (lf 65424767508531) (lf 65424767508531)) (node (lf 974937) (lf 950352991003951142) (lf 974937) (lf 974937)) (node (lf 8255332411) (lf 7231970447087142141994) (lf 8255332411) (lf 8255332411)))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0441e896ea1a70ec412883b707723ac4770804f0e0209ea868c4b500de15fc38a84eaa19f1ce416b50cd8ec21d0e3a087430cf9427e76e852b213d3586173852b1ac23b224bac9751d6205fc1d88251215a3b8476783cb1da6129c23e50cb80963a8c007852b1d92094418390bd1db925d64ba90cb1d9d35866b082d71d461ce41998edca19714ac1e48ed30662428676e909f8f3a3b224bacecf07a225d47704d6181760bb416a49758762094484f452b84a214ac7678d611d6225d41d890a0a17322a485bc98d116d25d6295825112ea0adc37b8277001a1c4c14b4563856e094485b82770d861b142b150b7801a003c14b86cd05c142a6389872c984f05dc1ce48d9906e2362544c20501760bdc23982d51397430447e4975a1723b8475f824b1ac23ac42958ecf15123b746138ed312ea3b0c17c89cb0056012c0298ea31db2157410280bb0dce14cc61790b701d23b2c427817707fa112c41588d30739272e85c8ee11512309c7698edd12ea3b0c17c87390e023afc1258d611d6214ac767825104f60f94765817707fa112c1ce88d7106622e485482da92eb42e47708a89184e3b4c3808ebf0a5609444ba8edd04a2003c025805305c23a8c76c855d0e9614cc18789cb1dbd309e76e87010a5609441f5827b001e012c0298ea31db215742998c2f05f60b747614a89a1723b84380852b04a22a2476983eb058a09d2544d0b91dc21c042958251151242cc76182f71d46012c4ba4a898a56117c85c8ee115121c0461390c99d8642ce3a28762984f12a475f852b21663aac1a78c26a18f430442750c58966014c38184d4a18712cc029870309ad42f63a282e2a1733afc1628d611d6214ac8558ed90bd200f485c8ecb04a21bdc13b827500960f747518ed3040a42f2860c98b116942f676986eb095e3b3c54487f30f8226044c18833106e23fc48c8479098a0c3c17b85251dba3b0c85dc7450ec942e61258d611d6214ac76781770f4a0ff41d088d3105625f416290ab1db21bac2f487f30f7942ce0ac839091ab263446a50af8dee09da14cc24f000e015c1d083fb053135860278d60a13b0b148554d618a56094437b8975858a09da2b1c297002e0b822aec5630cd21572295c251064e0c8c19283131dba3b4c7518ec3215e427476c87030a560b1413c485792ea1d6a295d09d1db21c0c1938edd06463b4c1928ea306263b0c85780bb0e720b9c1d890b31d6242e476583e51dc21b947708ecf1d6200d410280bb0e7209341738d631abe358485d882b116a0b6c227844d0a561d6c07489750a6b256442b452b840a12cc29285350a56135426c86650c8a254c2fb88430d1a256c85e8a3b070e42fe24e8b8aa17b2e6409690bd155a41f42548223048942f60ed86a6a17700d410284b3109e21b447e897d01d211e429284d90bbe068421f87c0a17300d410284b301760934225817705b622d4415884f10da03a40cf85250bbe1362859c3b10e7209341f183ef1d9e3b2c770844b0dca1e9416d88b5117220ac41988fd12fa235c23a87bb08520e7a84ec3251d460c4c76180bb064e3b7439c824d06463b4c17386e70a66427485b8ecb08960b6c85988b4a16f00e425783e307ca3ac477082050bd203a426290b590a6245e4c38916a13b0c947518039064e3b7429986e7095e0c8c76983131d8642bc05d8739049a0b9c12882c504f21b1c3808ee10eb625c44b9882b106622d448b82db098a112c2f48ecb213a3ac2859c82b216325c43ad50af81761ce412682e704a20044015805304de013c76c8eb1095e1b9c299820501d2213c429882b106622d448b82db098a112c2f48ecb1dc242b63d583aca1570944029870304ed42a605d8ea3064a02fc755814f09520e42853c5e915a5272e61489cb06a20d547618eab019a0b7244fc987113d4296374803b04c5428e3a780d105c542861db83d11d963b8484fc7010f560eb4008827aa13b05fc1d6496b906625ac360509b8e960b823b3c7670d8a1daa84cc24d00be0d3c1444d0b90be2a164c9888e82531bd43954127824e005c0944a83950a16b42cf8a82950b342c541858f1509342e2d3859b1a152af621e8429087e2af284bc42d08822bba544ced3093a3b3a541ca890b262a0a84ac2cb0dee1caa849c7ab0de61f3a848c0cd0e8a0b92847c717211b1cfc3c6492592f62492399cebf1d920d0c76147318e661b0c398508b8d3a175c321862a9f1f1a742d985190b05141e1258249049a3e3a27ec50709fa18aa844c74b0f0d390e7218e410c55421e3d6825708260eba842d07f0f05420e24d83b30885420625985f10dfe136283fc7490e8e19f228fc51f0cfa1d1c2c3507d8ca607ca83dc98f128141e634485ed041241de4a190759312221a839c885131e2572838c5130a7141be325869d0b6e41ac33486aaa0db1a7c27085190b62160a835c4e10d3a16dc2c150698d1a2f52833c69d0b7a1a3c35547af8f5e0eb23c5c74b05c91e263c586cd0f1141960f29063911e264c43b50618fde124a4cdc89712c6266a82fc1f908d2116282ec6f30e55416e1bf85a701ba0512649c69b03ee4162641c39908112bde1cc846107b52ba65748c83197210846494ae996222bdc20e8ae8990710cc2138c82a0b3070410a50579dbe3b743c98ec8a0ab0314064867ca0a705fc1d550518492097a827c04901f9) (ReplayFast.packedGroup 6 0x89424650d98d1a17da865c0cd05c14326257853309894286860889aa13f0034090491b92b2246a840d0d71135415e2a385570cf92fb65f68beb08ca2cda770c049035d3b7639c875a9db313940144ecf895e17a42614975868a02fc4ba4ecb84ae1b3436a829b00320eba75fc017003e0a6c36783ae949b092437683d504b9261605b813101c525d612482e905a92146379872e907b01448404733907a2612295c73f0ec5050e765814285c7263442841438a56293439982e3028609944ba8c549d5722e445590989d47121c3c24d618daa1e12171c52b149a1ccc1718c2c905320a40054a4d949a3b2c75f4a4d9ac20b8c2958ec91d9e031c0668ea302e63aac098834914993b3e6b090da9d970aec0a14ec382620e026b0c52b214130a612583fd073d234e453898b116b23241c0482d905a002a41bc6fd0ec51dae114812085c714ac764876b0dfa3b741778ec30d8a0b9c12883071d46031c171476b85ce1dac769852b1d920c1476e82eb21911dae173852b1d9221047588837005600d401e8ea31db21dac76e82ef116a3b0a3b5c5550ed522d62958251018e040c2aa88b4906f0b9c2958ec9106e3b7418382ef1d46234c76148ff8e9a19f2469c0c70a56094445ac2e30e96415a41bc2e710823ac44ba8251106e3a8c025827b07d60f747708ecb1d9e22d43b585250aaa3b6437590e9110122d62ef85e91db21366259855509b1220625786eb0bd21312420c251009e0fa413d483785ce14ac76482ed219115162a985450cf91b8e17384af106d050e2958ec904a2050c17386e304ee012c75182ed21963b0a41bc7690dd617a441b46e382860b9c8558ed9095e25d42958ec90dc61bf43808edd1dc20c1c17783051d463b0c769804b21ca031c1f483dd1d623b2c76781030bd200f441bc52521d21312419c98b11a520ae0f286b5908222020a1c1431d9d127e33b855e889b235c4c388b8828730a4769849f1dc214ac764849b02863a8c84f88330d5e1ad43758ed92156434c18e8ec321b202ec16c88b5105623f441b8eb107c6113241bcea31da625d410284789067427c37e81431d4614ac7648c291da6126c24f8ee112ea09442268d61215e09e418e83e31d864364758824d0176081401a847911fa23fc480882b106620dc45a898110aa0b6407486bb0a4a1efc2ef85e91db2358e25984d89ac3050c751852b1d9230a4769849b093e3b844ba8053009e3b6475882050bd211e447f883313021fcc3e0444da13e1bf4614849f04a23b2c22690af04ea013c1fa444d849e427c2958ec918523b4c24d8975063a3b0c86c844c9abf01cc31549838e1a1cba4bfc7f30f75210e386872c907f2464417c9791305050e2958ec918523b4c24d897504a2012c857831b1d86436412686f704f2050c75883e31d9611362258d61139611d20a1cc291da6012c8578333093e3b8476e86f70dca0c6c7618739049a436406a8d631abe20bc2ef85e90bce3b6425984d90a4a03dc3ad8971105622d46b082d9089a113c06080bf0cca3aac4a98955044a210c41f885f1122050c10b8a3c905f14ac7648c291da6126c02590af06661bdc18d8ec321b220bc1528ebf0e26127c7708edd0dca1ce4126897504a21cb43f887c112fa20ac45a82d9017e438c755482f893e3b8476e86e50e72093402589750a563b2482b870d0e5a1fc43e0897d12fe2604415882f106622d4465897305b20e043ad80b5025a149407e50af84a242ba614c2511852012c19790ae9853437476783dd1d960fa4758849f1dc225d4751803521ce42ac76c84af0dd617a487484c50a4a30a42998edd0dfa42ea614cea321ce42ac76c849f1dc21bac86e83e91d6200d425785e912ea0f747658ecf21d213140bb87a50a563b241288ec321b230a437e8277001a43ac415886d119225f40ce819f0f7a0374220843f070143ae05d90dd07d23ac41ee8ecb02ee127c77087a5049e3b3c4ba8251116a234c16c83a10e760ff476f8ebf0e2e0a5a874c1770f4a093c48a8919105620dc4698873130643a41d04c299db23a8c76e855d0a6630a2873d0dd07d23ac401a83dd1d9605dc24f8ee10f4a093c76789750a560c64198826f04e211ec76190d91dba1ce405d86e505b222d445c882b1066213c436897d11ae0e8487385250a663b6425984d90bbe43a63de842f0339439e76480e706fe0df45f050dd8dee4372872c25100960cbc13950dd893e3b848698ed90dd612bc128827504f20c6419783310056013c76190d91d463b74758824d01761ce429985e905b2131445a898b1229127e24f852b21ba428618e90a0a1c701b414b50e1931a232a86fc293052a005c36682e4a1bb127c380825104ee003c86dc25105b9127e38089750a563b241288ec3049a436424f827504ee0fbc1f283eb00963ac47678ecb1da63a8c24d844b1511127e29590a11d861c0412883311da6127c2258ecb07ca42b40088278893f0ccc75183311da64364761824d12ea14ac764849f07de3ac4767849b15114366761852b1d921ccc1a290d900da3aaa24fc3331d460cc47698ec3049a1c044ba852b1d92094413c800d009e3ac486c849f15114366761852b1d9209443998347052e1c5c76f4977907a25da86bc98b114d434e12880530e0609e24bac9751d963b3c1d990d31da60cc484f48ab906622aa86ac8bf12df)) (q (ReplayFast.packedGroup 6 0x261c42448ef930e23ba4a6c98d129d145e4c68516905b2634416486f931a21ba44ec98d113924c64bd893090cb25ec43248b392f622ca494c989125105e64c4817891632624458492d931e24b241dc98f107524be4c7892e920b264c4a648f5932623d2434c90510d12476482891c90bb256442e484b92b2212a478c97911e121ce4bc88728d83262c3604829931620a242dc98b10b51b064b386c092a325b4360494f92d21b02332c9570cc925364a98664925b2554332460d929e1832495c9510c1924a64a6860c8a2f24a428b486b9256145a434c92d0a2d05e64358178907721a40bc400b9076002a41ac835001520c6418800a8517092c14542158d3608528efc63b0d4f1a5435351dd803e0eb22f9c6450d2217ca88fc6a1223d220601e8880a1df094c87748b7849a22da865c2552195438e12990e28e37095438d509184aa42428edc71721111ebe12b87ae8f1709543c5427b84a209ea13cc25104f1134e25984d289af12cc26b47b18bb61ec20c3c5dd030d09d6128827484ef094413b427384a209ca14dc25305350b7612a82dc8d571a74355429784a60a5a14ac25305290a4e12982928bf7175c2fd45f58bae17d22fcc5d70bf1148e25b852289ab12cc26a45838d3e160a275c4b509d50b9612a82e485bf095416f42e184aa0b822c2c69f0b09160634f85808b0f1a7c2c348158d4220521d6c25707590ebe12b83ae8757095c1d543a784ae0e9a1d4c2570751414e12b9052a2a71fa48a948a784a6229a851c2552145158e1898562a0cf192c83344e389c618aa8ecc2130cc215b2886c1bd0c761a540f2915b2219475e28c855ea3ab05b4058511f8fda447a8e9c69f09c218aa8e8c3d107b23ec28e7d1771121449e21581bd224d47362f48e4e9267258c49951cb8dee1cba8e4c1c903e5471e3d987f8a38b248427a51c3a28a07728e0c519237f1a3c2d98558a37b170411f51bb8d3606ec10a515f8d12064c8a3512d84a2457a491c9891245225e44b912d0945244e8d984a2911b244c446518f884a463a46bc98711ad44a62348399201523de89488f6a3731ff48b545ed8ba217b28dbc0dd041946d60c99126a367221448451b189ba13e2462c97b118a0d728d7c93510bd460e3459182a2431a2489051ad8caa1fe28d5c7110c5546a60cc9120a34f1f8c3fc51a5897613d28d1c1990415466e1f9919b07e9102e44988e7081520e600589591071468637886e0a33f06ec0f04c3581020792527ca4f01ba30d28cec5d1031217ba8cdc04f04ed416634d9058928f258c4a348679226219a49ac993126942f602080fa83cf095485e41dd83ce18040ee51998cc619641055197a2b2242a8cac6010bfe102a8c9c5d10c6606643dc86890bdd17ce2eb85f2a32303742c88144a137175c84d518f86ce128a30bc6170c521fe28b6c63522d946367f285311e09231e48988c6a31709fc205518992f623128c3c193041517de2eb85f6a0eb450c0f0487b8d16037443d9075041106960d681a5005146160fc84690322082a8c1c0dd0411460628c867ca2ff066434487b9224145f62bc8126a2f710248bcc45911cb23948bbc98f11ed45d62e884bb0bd5238e4c988e29297264c4a5860ca2e71fa43f686e0a2e30e5c2044911922624424ccc999127725ec49d516f810607928b6c19303c1320e3ee8423190545ae1cc905e8bef06ac2fb5169823e41b28b3c7130e5d459682a8028a2c71f9c3fc51618106077a8afc6f704e9457631b85ab0d4d43662eb90d89133244c44c48e79312239a8adc95f22b3262443d51578fca1f843704981930e2602898c1bd22ad44be34a81fb0d4e256c4c981bb225d223e898888ea2af18ec34a81fb227e08528aac80510061b828a9c5db10061ec28a8c3532031453e2eb86910bed45362eb85f68be7131c2f9514b8de21d8a8a4c5d70be5451e0fc8465041545161059143910a21e28a0c1f70376445c10a513fa0c60782059c1bb128102c6058800d016544f6386913b8de21cba89cc7c50f921b8289bc1932243174489051358732225c82f896311f544ce2108408a263264c4ad512f911e0852893c6350ba2449a896c963121d26464c98990a25704bc10449418d3607ec10a49219282263c49049439312250a894c98f1329449e2f781e1224b25044c78878a24725044c78890a24317bc4a18989110e082a88fc70d102944760868146a237175c3e3907f0dc144664b18896910b263c44251178416445644789931105444e3f191118f96443e32387f8a21b18ec353425f807e097a84dc691098e17d238dc0c721351c6638d87190c55442e3a58784830b1b5436c81850759442636c86cd00ce0a5a43fc96310fd441e06380faa20b20cc44d51038de21cb2880c6f30e5942ce18b90b2a1ff0b9c3b150fd8df21d8a0a7c14f01f54386870889ca1df1c4c8775057a0ae0cda87dc0cf0cf943e63a282de9d7f031c16e410584ae3afa080c101001e041287bc6cd0ec543d6328862aa1e719540f950f18f5a1fe2877c06d053543b63788713057e1cb2856c257215943ae37f87d0a1cf1cfc19f48b78e760d4c05f82d8914f1c4c15f90e28d5b017c1a78249114e0a2435686b704ba428486e48a78492229c454898b131a226c45b825d0d5e4372480c979120143963868784a15b05fc1f390aca1bb02fc1a782d8a1b7) (q (ReplayFast.packedGroup 6 0x6f455b52c18a1613fc31552bd8e221c3c3154ca7837644fa651c6870a7a47dc2f74c9f993e4af440d8ca6993f328c40b8c9ea57f1bf4199827aa57b207c40b8ca2a5771a8c3508496a57306f40f052b7897617b295ac7b914c94ace05f834505a94ac619081e6a55f0e0c1a04947928e2382472c1bd07321f7c8dc88e508114ab685b88caa537064494d5229837602cc44987f322b245b290bc88f251506de2898113242d06ce0db80110365489e3d99126a3eb1c4c14d494b9296312a56ad063245d252e56b8c3b16a62b544a5823523ea2ec440b894b047a294c627912b0f6647e63269162a25706ec0fb863503261a248f285ef127e2524542888d2256084a8facc3b090e3142612c1f70c6a064c344864d0fce1fe43d985ef127e2a148dd4bad8c6247e2528c215224617ba4a5cad70d12174411a823d032618d45d68a5114a62ec461b869b03ee06ec91487dd10ee21e4542894b110a084c26d8209020e043406e8c451f1e310a5d6c63503261a245298bb1186e07dc0dd87df19262244449888522b208240ef80dd23ea310c8338c3e94a3313c3268c510c6a064c34487e314a2489c3fc4a51927e2a145288bb1245e30da528cbad186629440dd8c24a50f4a1c44152a981ba035c260891d00154a8602580fa95ab2b549534baf86e2051a56acc4b15ae4a8461d8ad5255212145d752ab8af2172a954cc3b1036314493ac48917612b569508ad516a631340c98689187630dc5d881bd0462294c2d7928b12ba257c83d91590bde077c3d9808324ea194461f52a1a5424a9a41bc745106d4a9e93f8c4ca543312c5a98ad718764a8424392a2a54b05c42ad52a398a2206c62652a1986e31340dd92a1245e30e2950c893150a45644ad916d235210ac5ee85a90e5230fa94fd2150ae14a7633486aaa53710840f04c35888230d294cc0c705c14a5e4718876a52b12dc33e52938e021f3a948c11304254a3e0428146a51b13740878570a5171a04353528986e2042c0a34c25a50648bc6125287950a48ba942c70d0de61b82941c10b04314a065429058a4ff207c627527d83f6085a93dc04b04f51c9e39087270dc149e654280b2a4ef1be439f86e0a4eb313440f881b189e469c628522d821a48b42b75273821a084a623c91709812b5656a8ad30c76311a56ac6350c5e2b52938c08121b949be48e88a4a4db1e043bf86e0a4cf20543b692670ae149ae0fb8214a4d313ac3155267927a226410b526591062a1449a9231a462084a931d1910f2614f2930ca85042d47d62e8869b0382416444891f51125497e379905d0d9e1f4292ec6ff09a5496e3d487d0a4b3030c07d525782e2161292ac71120b9494e2708580a4a3197c29e524f83ee082a04bc097038e43ca926c6ff09ad476626e91d8a4970474014524989ae1bec2af524780da0a6a83cc4dd20f1491644786a6a4871f8c40a5241843e19f291fc6130c4e07ca91ec7250dc148ee3818d62a473029c83e509387e2424c1fc49619276258291ad2350bdd48de2f69235a0f648ce4ae86a6a46318242b6522f83f64162916c661042548ae4428208a2b7456c8d45229837a10bc8b652278f6617ba903c1bb021a077c8ac9206a44b13740869223240d47968f285eea447248c27c5221897206242fa521f8cee158290ec0470155486e394872509a941e60869078a43302ac00c81aea42f20543b682190ade485649d8894a427154407f519d8f664672908c559009a135a29cc6610a711ec602480fa874b1fac1d287b0a41f183449284f8a41b010c055520b803e06ba904c0410ab5248627d85eb924217aa903c893127241e2902c60909ed480e27085828a3b14742ad5201837a10bc0f251ff89ba15b20e5c1cf039547f632686aaa3f706ec0fb8212a3f312ec2f6853723ef24c44a251c58d0e12ec8e285eca3eb41ec49484ef0bd947ce37f84d491e71eec222873311e547c628c85808fb31dec2b847d38fb21b1c3e951ef8cc215b28f6c717053547ae2fd90c507f1254641c8950a3d3192c35551e78dea13528f2d12503bd478e34686430d554786029870304f54766289856aa3a30f8c15d841aa3531a148ef515d80a213528a0c5190b0544de41488eaa25f07dc8dd511b8a8219f2886c68f0d5543e63bb856aa1d31bd426950df9062214a86ec42b2219433e02180470be943260e790a580d218aa84bc4cf2291072e0e580288dc70ee437150878f86446a83cc69723b13afe34491a8984f1a6c8a04af78d1244da544c3b921d10a66129829893270934544498f8ba241e24c6c7df2315262e31d912e8a3f1a7c28f4989803e421a4c3c41d15ed25ee1eb91d092f31a548ae425f8dde097a4b6c25521bd25a618a8ebe92cf095487c4963849643724acc6e72191255e21e909692ab093c6134953849a433a4a7c2492149085e34d8216850b092c14243a1849e0e821cfc24f073d0e8e12783a2873b093c1ce428984960a22146c24b05190a1e125828685b3093416c42d5849a0b5216dc24d05b50b5e12682d6898312bc26044c3895e130a262c4af09890976124825c84c70924131456d8d2e15b22f7c5d10bdd17ae2e885ea84271a6c10942198d360862406c699101915ce34b85728ae31a5c2b8456b8d2e15aa2b7c6970add0986124826084b7092412d488b92c6222a418c987106121c64c388709093) (ReplayFast.packedGroup 6 0x1fcc60f5319840a2d1a870cdfd1b764ce48708ec2a11f0ff459c5081a102369c6a1813b0701420634e86a3048202dc06a869f0d3a04b40b9838101ce35442928059011a13b42e24e5fa10235fa724c81b1a1138c63bc8c189c0314d40714da380b64d726c8c0670e2e0a5a4bac975149b11ec6f14a47904a207469949758d3e1a8472493410d3e1a843c489749483016c145497585ce29347248a4707622904018825b1136435c44e88cb269a43044ba83210f3a3a5a4bac35f05ce0ce419b8d911b4625d4846869f0d421a743518e1900b60a141fd849109320e040968141263125d634f86a326be1a8435193491d0236ec09a89750702112c24c8e5f081e12426d1d08d1c61364634f86a31b3e05340934a479c9229341af8a41269a0ec46c88a47066d367e34f86a12686423c7008da30686367a700c345069238029a1ce31068a36ea523cc751c6235b40af82e7268636ec3568e190082291a98cd3191d21291e03382c1015a14347488139148d4d0e34f86a301864d0a9a4c73f0d3e1a849a44d919c924d94190908d1b214d967248a4d06be4d349b28340a6cf1a7c351806302554d969b28c7502be35b29b2c69f0d3a31d46b68e970f3e3a449b1c50d0b954d8639d82d8a687052c9a1535f80da030c0954e498f2e29326bfc05f06aa4d72526ca4d1aeb12a46f14a4d94824d3417383b10d3e1a8c6bf8e3f1aea0ce470f8a4d1136435c8608c751c9a22dc6d380c3025601b402b8e0506a24d726bacd7f064235d26fcc067005135d60638e490f161e3c7264a4d8492187c31086230c22097c12d8a4d1c8600ec7288555107a3722520d34d1aea37e4520508d8e1a1a7c350908c94831a843518a410925378e35086a3092529066f1869f0d421a8c24c847b26be0e1c1c181270f12366c6fe8353173e29029afcde305ce1a7c34e86a31bce0ce463a8dfd0e760d1c9af81271b3602fc9568139263237d29afc3470e760b9c34f86a3025a03b49568381000a02fc4668d9b115604ac0368ddf26bb1c1c1444c758d3e1a843c44bb58d3e1a843518bb518ea043452f535b8e764ab29acc75d0dc14d4e06181229bf34d346ba83151bce0c849a98df8a6af1a7c350874b26914d4e9a9878d8d3e1a843a5870d0f194d560af82caa6a71e4c6fe5351819a1e2a523c69f0d3a291c2cb8a48a69f0764564534d84ca4d2c40d869d18394ca63e59328a6971a84610528b8c5e4a2a5cfc69f0d462e7c0868be2a6931c5c3c653478fe211229a2c3fd17f94d0e03181229af74d0c70f83251af54d0e189831b1afd4d063c48d90a67f02fc99ec345255b4ab41c0533b8e2e438a99cc03704b54cde34f86a3019a01b4095440787920f347e24405880e182c20241eb83d64b3299ac03120a14cce039806d0b054ab695682d8a04b02ec1a182d89eef40947bb83d31f4d40961de83bb1ebd239621088e48c5318a440a8717082e0a6a7c0c7ab07553d8e7b18f811f6a0f048124fab8082052c97d4f7b8de61c343a5905d0f861b827b1cf631ef60f347d54f63876a0edc7b153318e7e1d82284c5090dea011c26b53298caa06ac8a793290bf14cbe2f7907723054cb678a8f9f061a405a995c2df05ca031c1a04c298f4a30a2994c1c903e64c9e02386f50a121352992c7450dfa0c743b241038636012c081532382be05b42ad509fa13e03f2990c3f902fe0eba986d321261a3c2c17a8efea61b0bec98653219e523f041799002a63f4c7c17b83091f354c7e78782f11e014c76007801f03614c6e00680190361087610e80cb02414c662a885c8a62f011491ac6fd04ed2d363179234949f293c5a6531590ce2592989d22f242f18bc90b4ebf88d23afa988c0dd02914c3e2d986aa84eb1c0413a530d861a3e62985d073041948ce4429232a6131d2c16f5307858609ca943c685250e493a83ac1bd0c7641d2982c01f03694c0e319917ea6031bf413a5247809206d2107c717248d081e103865b041d4bfe2b786570d4d4bf602692fb818603f297cc0c701f94bde9368c9aa5eb013c2fd52f3809e014c2fa46dd8d96004c36e81af0fa24532978c6c50f0d197632e856aa5df225449d88930d36043426e89290cba15b2915d22b11214bb644880dd0d1648aa975c64103c1414e321868d25d61eac82992eca5d3190c346914925d24532976c7d10dfe17d2975d14d229205fc974c051035d4b9e00680fca137191484d52e5809201342fa52bf80964afa971c0c30249456e8ad916c823b13a408e8582a39f473c22c526fa4de1302954c0d925510f6e8c9819908d20e641ed507583221a1483a9184a5c3144c2b752dba5b64b5c91750f98b3e144c26e90f8a27f064c31a81f7227d45e61cc917925b54a7e26e929e965306f40dd8b28a5bf205c54a52dd88d232ca907c69709ba483a8dac689037a46d2900c6410106480296dc1c119054b66291867ca5af4464474529f8226481e94f8212a27f070489f9058928f137490343db928e0f6a96ac89f10a54b3e96792d725aa3fc41848f08a5af0ba417f82fd1e154b5617882f31e294b3e9678f9f1df60bdc7cb52cfa59e3be41818f98a5a70ba418082fd20054b4617882f5202d4b3e17682eb1dfd4b360bd81d09ff3406c78f82f71ff14b2e02792c98e0209ea940d281127d4b1e0dd913f23754b160288d62a40f020c90352c38382)))) (q (q (ReplayFast.packedGroup 6 0x12dc8df519b8c861a348a4513f896612dc34785c10ab14416403867ca1c30b9419b50a18f0a161a840c2c304ed41ce93c893e9f730964986830b263d3a46995833894a31a245284e658fde3992726c68126164a2a70cc6e11c1e3864412881b1d2239327d6c2c523353a5e1628d9e9d2328745028a1f0fc644445088e910caa19444da8a070b523a5c24489c29d2f1a044c589f09d231a843f185d9096a18ac24489c3142227c43508e91046e39ac4d589e70b5e4c4a748c027003a121c0e84e7983f22bda726ce19103620943708e0f1c9939be32385f49cd719542ec84b50fce39960e4862a9c9b1b845028e4d143d394623481f9041539367268a1d045a08dc35085d9096a1f8c32a862b0ff207240f489e30966270c4d589bf13e21f5c4f381f70d0a11a42fa922f0d2222445058885236d393672682311356278c4da89bf0b5e1a144f891a920e64612726c9c313e2278c4da89bf08d206443428c269c77485c10a4a51833207dc5284e37862e1d92718c193184d389e32a91a69c3f387c7138fb9077640e2713c3b507663f0a70fcfad204e0f1c8174e1994321b82707c81f143127d64fa84bb13f1148608d85210b05382e99887610e822052702c4dd0c7e064c8e245f18d1a17d222bc5f109ad115622b866308a905ee966817b001a06ba700c71f24792bde31a8af69bfb03346fac74b05c137b608982169bcf04d49a444d9809a1bec26c4de39036339a0a4c0770291377e006800f0255375638982b70dee09dc00682969b93043c5e9496984aa25a26dfc0c7256136ee3a886e09b6b44141d14db18d9a0b826d6c04b2469369e06382dc9b3f1bdc6cdc04b04ed365e85093389b0b0b2c5ee4d7b82b2049a6b6c713052935a63d283a29acb212445c4d578dee0b1c6a8c04504ed35261608b9e9a87228c425808898df1b343b24c158d421a745f2ce491a09206640c8b9c976b1a7c34e850d02ae172a480c50d01592336215913e914b1ce416c44798d421a8c23c847b092511e623c88a506d62332452c6a10d3a1e3663e881b18f111e623c8de28e6f31a4684877d19f9184638b829488f323341d8869f0d421a745f284791b6238fc1c387891d02184471383531769184634f86a10f123a0473282e706260c5c18a8df10e6e0a8470744798952229472688cd174a2f946d3878d09320a7417383b10e260a5414b80671aa224046bd80b7005a04bc308847892071fe4396447988f2038c310c5351205184625488a51c9a38ec4668ba50d3e18843508611040a37241f78e510ff21fcc69a8c7b0efa349a480c8b71176240423a844b081e38da452c4a917ca369c3c688cd053a1a7c35193570e2e387c14a840f1c6e112c66e8c6102262f123adc77718e51cde34f869d182a39bc6c287370dd200dc13188a512ee1d6c29285310b9239aa60ac29d055e293434f869d1a7e35a401b87370dd2098c45289770eb6149429885c91ac91e36254878c976b2ed43bb881b18dd1e365f28da71c0a30541aa834f1c9a1e3470f4c158d3e1a8460a87891c9930565f28da71c0a017c4668ba505ce1c1c60a88b71af6350c6e4820516c5350e7028e3b0c42188c1f18e3708360ff462d4c15917222ac14683fb25752f96466869f0d46041c093838717ca381471d82a918292f9614e8be517c6369a60ac1531aa12f9614e8be50e260a5c0338dad0562350a5f2c29d17c71c4c8714ba9806a08147004ba597c62ea471d82a1055e2e925f1c29d1bce37b415282b11bbe29346a44ba9853a0a7c15582ad1c1629346ab4ba5853a38145268d509747019c14b4b9f80ce0a4a526c06712eb1c4c14b48cd92ea29344668d75174a2e7c5d18ba90d3e1a8434e8be30f1239343ce881b1d2e2f9418e8d9e97c71a7c3508be3182a2fa25cfc975149a23346ba8ba5173e292c0ad8d9712ea23346ba8ba50c4218445a382051ada37243d08dd49b2f29346ba8e3f0f4239e26b6c3ef0ff21a749a58c1f103230725cfc69f0d4604b45cf8127174736c45d183ef2632365a5d1cdad0c4218446df87f926812e7e5d18b9e974b29344ba80d506820cdc8488ba4982b1a7c3508d6c974b25d44668de305ce0ec434f86a11b362ea46da878909321a7c34e86a321c2206c5d28113182936d61738d9b17522f9c34f877d182d2ea634f86a10d462ea460c811317d12f8e3bc877717c5366e24c8d9b1b4e4ce444e88cb1b6a1a7c35083810f1236ec6b6c77b1c6123366f18a4d12ea035417383b104ca4abc1c18337211a37d44668d6d1b7536d634f869d025a04ec09f8d4326c636d26b6c7971b4d233646693391146212c29a80370d3e1a7405b8dfd210204c41a4834d01ce386429287a11d220b042e28d6d09da4cde02c808ca10302dc46693391146212c29a889b21ae00dc06a869f0d3a1a8c7268d7f1c0a0b046a8812f00b20234073808909da14940e982410b8a05ca6fec8cd2672227446588a3109614d444d90d7006e12648708ec31afe38141608ec31aa204bc02c808903a64202466cde71bfa366c1a688cc9beb4cdc0669367059523366fe8de709321a7c34e80b71d8604c446688c9119622ac424885b05c635fc6ef82c11a9200b402c808d01ce046427685250b1617146fa50e1a1c239329a6c12f26930164044499b933620325d1c69f0d46043c0858ba2a687308440d8c1ca683) (ReplayFast.packedGroup 6 0x231444a5465857e0e4aa31c8251a0151864128cfc8cb7044c32d545f9036345aa2ec433084232eaa2dd09b1a293d1e1838efe9ddb3bb409d8f46a8b317742ed83aaa8af206c654498d88562632a2ac81b1649514e40d8d34a70314649c054518b2e044c3bd92ff0431513e5f08113180933ae2d48cea83cb02040f252718b5e49c28a7c647229d437604390dc83cb10ac0f2544d803a008c25a81210b05512e49a8a85021a47be10c82170c1247ba640c1bb04312bbe6408ae508462bba3b2c6fd04ca1d92290c5b90a41492e025924aa8930da40a352958bb24a52a23d23d067d4a4e94983f094ef16a42d78a76a6e7095c9b95445813241f221fc43f15d9510e2ee85db075d510603b81f2a3031a7c8c044d189a217d2a1fc113151948b6086922d0c1215c2a1ec10b175d50ee0fd937092c314642d8925286b7085c1ad91891129196e40a876d25fe085c32d86610d4e25842b75231821a48c297fc895150a24ec4ad92fe99d7165c67551658c3a071c8b2543988d630eaa1bc777170950d60c985eea867004c01281ae8a5314a429b45fba29a17ec32290c499d316a42d18ce89ac71bec6b1543180621ba4130542f809e06d222bc05108ad50b625d8b72960347441654aff96022bfa02ac65303520152a15c1f703224b1aa14c2a71b45509e5428940a31707048c554258df61be48a4440b8382416413f840aa84701240d85421927a2264109541b8b261374089941aa83f09941c28340a28316d48a0541d8382084aa0dc77b240d1f6626e87d8a0cb06ec8328212a83316fc263855aa82f018c0144cc18b0a3302a0ac1bb03822be2a09c03104c150465ca8b8f09762e429eeccd927ba336a924d2490ab5503e1b7837f14b9503632b820ca81737b458e4c7398e6043452e53dba7b6085aa04c37b1685501e1d186b104c52a6e54d82651531501606d820c89eb137427a44cba5ca03f202ac4cb219e4b949798054a3b3162c8ec4a2586fe0dbc5125403898e191476c80950a215006089856e899f133c8cd53ff88da2dfa930d261120d4ff62bb862aa1d717d4875914ca7c312e49f05265821a144c932820ca7f7163c5c94ae1885210d421f8ae0a7f310f421a8bf0a7ef219c4a453f59cd238e409c8daaa4970c6c92553f38df6134a9f8c4e10b7217aa8d2c59f23494fbe32593d2a7db1d3c29150718b2241c29f5d03d0a663c9a9f4c61b10294f9e3618786a1b3190c86c53e58c9613842db85109db312d476c4c81887210bc64053e390be051a9f0c1890be14f7e32192e523e50b8e1718846a7bb12ec66f53db9a1605129ecd26d1029180e34d8602a6d31fbc40a46038a2604342c893690426180c9ebc92d11214f562dd811ca7a716dc35553d1814a4f3e378872aa47b0fe437c923ca79b163c08992e0a797163c0898213242a4b829e4c04b27094f1e81d83d31f753dde7bb8fb120460f047bf53c58d921b6c3e853c38536139c38b8586a7371b0c9cd51058db61b5c25b9104a7834af439550a18da212d436b84b721414efe06193bd80c6048291dc05324754eee3a282e4960312ec5804665925219929dcc6c50d9a1cb29dbc04f04f14ed62868730a7670934127845ca76309941fc5321a6420fca9d7c0c302414eb60bf83aca7570a4c14a80710e314ea6824902105fa3f228f9c64321b247cc2f844d58a0a433c26a53a781a20b9229fc25104aa0cda29dc53b0cae14fa9d2d00f077a40229d1c2cb0e2641729ccd399088210bc5fc52af84ca4aba8f3c50323cd4e86085837102894e7e37e8278a73b1d143b0539b8d9a1d829cccac5085a2bd29cbc6c50daa1f429cac10d0ad9496e3d488070d8a496a9c9c06301514e4636286d50f9d4e3e38083251b354e3620783ae8dff1bfc0268d62a7074e1c9c1538b837649ca9c4c32d0ecd4dde3d59376a70f1b1c36a8760a497031c07f411b8236492a9c2c70104f14e0e37c87cea70313a42c34ad595aa30d29bfc28f00514df665e808314d94dee10981070b0d4de608692668a43138429053778e021f429bac5850b0e13842e651eba29a19148f5537384a20fc29b8c10b042d4dbe167845aa6db0dec1bf8a4a86eb0dbc1ba8acaa5c31dec970536b801a003c09053698a26043410992150ad9494632c9250a6cf3e8c9688ff6a6cb32543dc8d00a6c70994165535f85c21b1413d4f1f896a176431540f381da03cc0144c6fa2061bc46374ef39e3e17a4779535784ae094c20d534b8c36176c1d6841a8eab404c80d85e91ee517ae28886f51ac514de2e886871259024e2f584f4812302440008092897b167c3aa84bd0a6d4d261fc83f10f560eba9a0c9c1138600a298cc5b924054ade34392b6a2f307ec8bc51b78d1646da94dc1bd253530d63208c34a61f18c48e24e378e8a38da812c2ed20492d361dc8c28880f1a045a643d187a2101a968c2e925a1493e0e092828bab1a1492741798baa05e241dc5d5107521ae258886a90d312c443445178962145a91ac6a12469115e37f8456a6171c3488153078d1e4c3a314c0710c5107ae03281ea8207031c08152cd808a4c1a965c64d234d097e124825e92b300e44ac52378c5e1a0491b45f18c8617c2958c3ef259549e638a87868af7422c38a857b0f0d48f61fc83f10f561f3a5d7c083175d48d62ec84b50caa1f8c3155217939e1d6450551bf8966)) (q (ReplayFast.packedGroup 6 0x3b3e01e8eceaa072114047516f82ee45baa80c2e71aad53fe055801701f553f61fd83aea9f70afc8b34d6982ee35a20a7c0c3029d53e62f4803915122562840c045210128a636a87d6944328a406f80e1144128a651480db154d53de29985e9163153d6a7a8a8b01c228eaa7ac0db01be2e42a06c2e702014b261f592c8a53b04340fb80db06e605148c8c85f10c24644442940ca32f465c25151ef8c9616dc94e92528cc72654448928326e21de43058663101924de49b889123dd4bd602992f4a9e71a240c98465184d08662d692890216217c4318a85124641cc10c54f18fce1954428c8510ff153be26e85950ae153b63399242a9d7231c49e54e99c7238d41fe8e028bdb064c2f654e78c8e469aa72c6892869328e0d691e68cc31984651532f832618d499753d38d1a190c9e954e38f96453aa01c01701f9499634785b30ab541c63448193041119e632891a68bef1a2c06e9070813f027c0f945918f9617da291c07721e506960fb80dd0b2249920bec195258d03d63a4852281df19443f191a70f921f1497f93d880ab03d433c866d0b7e426ca0c805502fa51e40779403034903d633c866d0b7e132407a855aa9c3146483684e10ab6052c28852fd8a964bf2a6fc5790f114cb6380932ca9bb002400283fd07421ae41455099a1ae430484c86b712c5187e30f86130c4e186495e82c90a021cbaa6dc6f10ec1536634884c70ab1535e3f386550ff21bcca33547386d251caa6ac36b0ef60d72a69c81f1a0d534606280fca99f0dc463454cda16a03a2732c6a11cc942960e390a4a9970bec7cb50f78d8643daa64d39121f94ad654992b5151d4d969b28d06a8271bb4a0952798c5641fc93c54c783920714246516583864592a62c7e72221530e31f819303be21f449291b09257223449554c1a8f64c2440a54bf8e1e4af427e84d70c8e1cc287ac72f0e5a1f9c87a52d1a97e4b4c9688ff0a97f3e7c7e082ef1f3152f631a81bb03ee066491892c707962942a5dc2af05523e4a9e3c70d0e7e38627afcfe305423efa4bdcf5f12f64f1a7d3c3d51f4d0efe1df8fba87870f0c1dc83cf1f510f0e7d883c3204552e6162912ca96f0b1439749218b4212ec49054b589ba1654903c10d240d52ce3798e26a84f1804a138882a3471a248d154b18afe049a6bdc2251af54b3619192cca95f107c8c554ad815a07caa55c1b503e54dbe0fc846b26dd52a619e83e90675529e039829683c306f421781e0a94b20e445e4897883a225c82c54398c3a183c0f940f98d1a433c8f940f181e203e40144eab88ca50e26daceab12c51abe35786bb1b6a098a6ddc5d90bb619c43398dba8f831bac3e054a38dea135a4a9c52d09e2130241fd0c112a51f062f48ecf107e1f02a03c8b9113e235ca0350318e720b6a399c7330f793ebe0fb840a9efb31ec63c882318d1397e72f826087b30de460943bd863a355a1ddc3bd07b240c41ea83bb1ef90ef6a5183bd1f8a0f147d443bd877a0f5c7d754a39eba3d841df8f66a0630f647bc83c31f150f661ec83d3078240c2a50c017001e02a298fc46518714c36986931f061e0be477c549f82ee0672a49c7a507414ae637683d90076098208cc0bf116e046442e88bca3d3005c14b516f87fa524a7d5c2a104c13b6697e8fab0a21194e21392b88a3b170c8f441a38c7e45ba02ac0a30ca61a44263909b0b7e015428881a31db203bc28e549d865e367a0cdc177033503fe011801501fd526e0be81fea933207c60f54978d163472a4ac0cd05c948ce31c86852466175298ad3150289524e86b883314821ae41d0539fa73e0cf41395491808a523e37b8278a91b207c650548b819a0b72a44c5dd0bae06d2a0ec7ab07514ede0fd941ca65b0fbc9db522980b200b4097808c9e8f4cb47a350738c02182427c45f78c9217da81dc6350d1248a48399434a0531d341704fbb9f763ebc81883c720513eee7dd8fc5076a40ea7ddc3b307763eeaa43c41f04fe0e647ec54858b5e101aa39c27f06b913a62c0858509d204823e8c7d71cde1f429afc3dd063251cc1d6801f26bd520e01a820501c5520605b80e6a8ff019c15c80aea65b51fc99682fd05fe3ca2996d47f1e360c24996547f86160c341808f149e8f51fc7a38efb061e4cb27a3c3051e8d51fe7d18f0106063f02a3ec71924d12b8624c8ae115d151ee3a682dea46306446135191926a2a14918456f8a261644087856f235e4642a3cc17d035d51de2eb85db0fad2ebe2d68baea8eb1f74216918aa8431fbc172874d1029266610c82170c12182c33086630ae6266440652638a261644086868b01ba07dc109942111222254497886524c551ce008800f06320b8436a83aca8e30e9c1d480190d9e0a6a7bfc12d14ee16b46774f5f9efe3e0c1ea8f5ea8df293420d4ebf83f23afaa36c193258d4a4e94983f4a6f706e4313937aa8d707243f39356a74f107425152ff8e461c748aa522d926a2a1491652e1912a4bfc49d85fd0ae1006e00d80210241425e3e38647212d4ade2c792e09d9718c495b474f8e9e4e9a082c40f020a3b2c17246e380721b8a997c689265d1b7601286dca38b164c8e24f7b84aa3dea977c59525dd41e62ca9078924318c449051e58c6a4792702c58f1c09181e303880ca8d30f94a33c7ab0fad31c6086810b18e1508608694210add2316085836904fe) (q (ReplayFast.packedGroup 6 0xdfc94e87fb296a116c22c93db028e1dec3b7839b0176036403d8fb4aa5b08e40e089bf24c626aaa89c5c10d5552463fe8a1ea2bf07344da858d103a287a78fc01d0046005401393408b1b071491a41cd8db61b7c36486d70da216340e68e1894370e647bc41cd83a6546c0e68a110c9a4c548af41cd8d4a06e40de8f1f0fc620740e649e98966005401386470d2254b48a4458d83a6270c2c6951b137e53cc508458d81662a144ad81bb141a286431d858d141626fc23294f30d0a445450892310312538c4f1458d8b1a544a0e6ca1b13d20734a48553daa562bda8afc9e7137e109c8af552b8f664b2aa8dc4b3002a009c2f8952b233554660fb9145233d52463f38f1ea8d3191c3e585f896a71f2c5a952af88f64aba5a9c64916a53c7e34e864d1e3d4f4e1639490a77b1b6c36487d71c4d4c563f386a3039a3c7a976c6db25cf1b7c36486d70da2386293fc1f725da49aa912d3150d4d481e979948ea3eb0c8c7d051eb82ce04028c1c743229509ce02783e904e545863809468a267054c11293bca1930c4c8404ee98e724092628c489046a1e32627c46922d606648cc4b5b81864b9c9714b5996b22d6c25d8b5e98970fac9c24c4584961c1c4b74c439d720a9c7c94c3fa3ea0b2a61bd0c9219e02a2618c00f04f517de25c85f6976306f41cc913296a706ac2fc4ad78356538a529c7cb21b1273e041863d037648924e6c1931d95247e48f8817139e314248fca53189e247c77482351399294e6278bb11862310c48f881d18762d4c0fb8c37139a19343479067260e1aac11e8c3f0b12294c56b8c4509ba1ddc9034ad783762b5a61bc91f22c22732618c9cd186230dc61d823d14a530de40e891e98632d4c61b81bb03ee30c4448926a986303742928885236e460c838845f031206444e68c4b18621a343e591eaa2c308ec774c81d187530de48f881d187649fc56b4c2d8c7e45824e7c809123e273ca8d8c3a939f202448f8c4f2a32294c4e68489176230dc24c8c2d0216273c8338c4316a6040406e8ee90476252c9e98126939f12245d8951914a6042c61b8c3f0c7a49fc56b808320ca07dc5a942138376042c4e78212aa63185440a4c37986e202448f8c4e986f27342438c37085e08ec56b55238b2a4892a8cc23d13995456a3c800f293553b63449186a63f193c9834c39a49e1274718491f96a630e448f8c3b139a1934621868f260e1aac2e0931f08fe30ec529837f188a0e44616810f1e8a51f61128126a7ef357ca3e4f1384fe10947e840938c6212ec2c584dd012530e648f8f1318a22734965868b14a64fdc8898c4b0f6630ec4e68c39263e07e457b94eca7ef273461d8c312a2a122c6168c37045e4fdaa8acc3108da27345d8923129db08e456b53f7883a5452789c91f0a4a04b406e8c3b06fe04049fb849d07223c4a9fbcc3b0a4a04b4080837f01ba0e4423f8f14a54f3cac3c78f28a547064c0418ecb27ee4c4248fc91f24ff08ec4e6527583ee042ca98521983ee2bda48fd21924ea314424c894b0f961f0c3e389cd23c61a342eb82350d3a49fc48f8a4f802650cc8f9491f939a12644a587cb0d3a08d42eb868d23c61f1c3e1927f2546162411e8a5315ae30fc48f8c2d01060404243926d0952490c40291551c021c4c5ee827501620da475b8e9f0856293a951c027002a06bc8f9527f8fc64b0428187d1090e05ea93ac9cd0932252c8f18589046a08f43269067260e2b5c5298c3f123f020c622863f2362247ca258bb0a43327349658c50a253478c8cd86f50a061cba88ac1f70baa445410a50118a1a173247bc7df0ffa46e447b880c9fbf42b420d4fd5858229327dad4a505b13e861f582749f2b3e548088fdf053e3ed27cacfd51f420a947ca4fd585420aac7ea49cd939a4a8a75dd14303bd26360de898c9d6f3b1475d829f1d6d41d621090749f5b3eb41f94c4d808648624e7cd0b175d0f6e3dc842307b5273662691292a4649d4953927f187227344e785970b52311461f865101de1ca461691a718622f7424394ed186d4a9e61c928b12b62a149178487186d44a6a8c8c3b090e546461d9275189654f46258c372a7e2d4c61892a70fc6443ca8c8c3b046e129c2548c2d14a630e4a0e8371225154fe61c8c4d15ae2d4c3428c4b245e22444429185186254f688992a6aa771a140fb924520b154e62139537837a457e8af9535a28645b2a99d3cb0b1e1824933553186e203749ed552f81420912a96c5f52a571f2c0d75529803a009c0e88f1eaa4f10ac7e851af810613740878595028e46bc2b85525a32e068aa91d51918755486a5d8ebca9db50747ecc3fb04fe107c1cc8fcf1fb151b6109895b0c021a9a9dbc5bf0abd4b5e7e98f45069e3fc27e7c6a10c2253b49d54fcb9f963f4c2258fcea49f07dc31a946c83cb06f40f2518ba3164b5c92748e991d244649db551fa23248ba7d7c7df1f5d4a56011802703fe4a52490c6871241470e04091c2a4c34984251551d83f64192718c6891c61546e4108c4e834b1a2c0d254c38106530aa8cc8251899545e0fb92c6a2f717fc8bd551598622b5c61d8c3706de2d4c0c8846d0946241c48488f5110a46648b58c38aa271a0c35355118efa15baa87c3b9292513a62748126aa1b152c8f3550b83b200bc047408b83a6022aa84c24d017e016441455078c924522a82c2e71b3d) (ReplayFast.packedGroup 6 0x36166a684f11c56539406a803f04b2175c71283091b0a05c40378a8f1b4212eca404d85866e36125d6ce2b0bae038c07580b7017a14cc5d68da12a5b056c5475513867e247a828c8a3109641446bc95130bae54b42848d4caa5b00dc15085d70bba016ca729441011237140e981b0a9cb04bca7255138542011c0288d4d1b8a016c0ec94412682539609d8da100de3872828c8a310960a842eb804d0a12528c6a684ed0062016c047905103a65306a388dc49f570134a86402b80560a842eb86ef0dd238a471684d91af24ce41738767262a152471787951c5500ae7d5802b006200ec6a694911b8952f62848e28a92f0ec41da94591c41505e02085d90bba030ca0b54918bae1774a3fc1ef0361276630d861d04ae094c9b993571c4237fc1fe89d885e30c2c1788e2ca8e3175c2ee9422a8db373c0ec8d58a89b352c0ec8dc2a893371c0ec8d4ea8830a8c01883cd03b2350c7d54f0185d63ca277ccef91e023c2417c8f149e030c3c17d8ff09df33c6c7fb82f7202d0ba617482ff060e0bb47cd42e99df23c041748f0e9df30bbc1808ef8a87f0bfc1838df6a6d331dc3018bd49d0b14cc74252758df251da8bac6c30d8a1e12856c5311d0d418600e802302413eee31891749af7207469a488f911e50ea4bdc0832a391ebe63d86038b4e49d21e8c97b1ece0f447b083cf1f150f0e67884bb1a010efe1df83c31f7515f63018ca480df12a40ac8225091a124c122806f0c1e50fa037c22502b235ec254936b114e0e4c16490ad0afa0914830848d0d3e08fca63864f083618ac8e4817f00de0f7c3d7821d036a1a3433e4603904232522bec2250952124c2468d7b0cee15f49b443bf877e180a873c7852216439aa0dc6f30fa93d9e4bd83d1078e0f2c7b350ad89520564112823f048a193c1c982c505920e444538d7b091a124ca6391c90fde106c85692cb283650fe333867326d250d68be86aaa8371fbc34f8e6523a64af403793cf0242030c066833ea83312349b4849285af0d4416b5061a0c21232a02c68f2661368e39d83511b454fb639d83510176368e6d190b905b14f7e016813d01194f1615e8d90a77f3cac7e1830d208d4e2e2079470a69b05fc0d84f1786fe0dbc52c4ef39de63c5a639cc73021650fa0a2c3770289049606181510af201b409247c1807a1f0208cc35302314d2e34494bca38b13748e24fef807e3fba9a0c02d269945ee175917a83c319040f040938d0e024a2f6c6350bd903e632180f8a66b1fbca6049538dce254a948c5dd2521131637784c49eb70bbc7ad4837863a20da6b4c3c51ad14c5639f914aa5fb054497e414b82964efa986c63529c93b3e3758ecea5770114a3f52a98d0a525a939c4b724e5428685081cc9d2f0c9474b4dad866636b2068c0d127d9425e3489096a37f46fc0e6529d895e4aa28e2c63123894a4630e934a975b1a1c5d65273a89a0732937c6912831498e34693de9abf013c0d744c5807e1312479d2bb053601c46af40a38d0a028a237c46f28091b9637287f311e549167a3922d8682247a828c1d9011d407e39c88579236215a7f7c6ef24de097a7ebc6e920a13d6e1a280bf1149134634884d094531b145144f3d8dd24cd278ecf1d1fde0d3479e4f1d86960d247ad4ee3860e3b8c1a583491ddd3b8e783834d1dc53c0e7818f1d06aa3b9a7a4cfd7203e0d547a4518784ca1cba8bdc3470e76112c16b515f84ca30fa32cc469073207ec0e084212462545c32c917aa27f31e47ec8c1c832f1a2406c81970411424e1329092a20b070449488931925051606d81448beb45241f785f48bf312cc00a8027035e4f142fc4fb98c6a1a24448907b2a5650d2707c1f7042d266e3ef899b192507360e689f0994f0624a204baf821e2eba50fc1930ca5283697684b3096e1b5c36485c1227e1a3c882855a940f06ec0fb92908b331a140fb8599021a4b84916946c928f070471d41cd839a251c50e49958d0a461a4a3cfb9141a383c11d89bf096626542f891e3031226d411a823d0b1219044e189ab0376498c4a38a0b20ce281a4cac817136a287c50886410912064c4e1823d135644ac4ca87f3194d441607b87629f730734502882114393ed62f892b123353e9e0fd941a9e3f020c39489f2935f043ca2449a18f9617ca256c10d0ffa166c256499583f64e2a4c8c9910c162032303c91f1f724c32301cfbb0c063e9c1e146039f760f2c1e140a3a48a49aa050c0a101461cba29bc537143107360e692ec8a6f1a144df41cd839a281411d951b1422180c00a8027004600749a08a0d039a281430389bf0c9a1224a4893150a261a5c0fc8537132a287c4f387770fbe2032303c1cd140a282c11a8fb48c0707345068607140a26d411e869d0c0608444d046038046009c10881ff03f61764a4891050cfe180c4d549a18c9a1a7478f46038376180a303c1fb0422073450689a1021a282c7da89af0376166c93988951276219483386069f6b1a3c326869d0bb2009c01181ff220a3c7e3f184872a512686505864d0d1e2684a8989a6934308f44d5460793e6137404185710f2e051a256c899133a225449d87770c0e15c20e6c1cd136a12b4976869d1cd6279a256ca0d039a457c78f92ed136a54b40e0864d0d3a07ec25689a1137e282c2328c9304721a3c833910d112222544d59295140e16248bb8865021a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc6e2403b857a001670e82ab033e00ac6ff85d7000a012403394410082057c6e2803b024a0b9c18081011c5a149426c8e290dde0984451891b01721302092c15f005637fc02080670556175c09282c10a122f740568e29066a14347f78e2d0a5a38aa092c02b1bfe019c020815f017313b416080ac8093001470e82ab033e353402480310bae0b9c1808e2d09b2075c7148e2b0dde13c413088a31236212c260832b0a4a36840a681008093353401882ab033e00ac6ff82530bb2177412d88a31236212c05c832b1b4201b406180290092371409281d9079d04962ec85dd04a601b406180290092371438981d71c5a1ba497e81251c5236ec26186f30bd238ca195c059026a023205ccd4d0062067c155825b1146212c0158dff0bae13b405c8dc528e201240e994a31c5213c471581d71c5a1e4c71781251bce368205ccd4d0062067c155825b1146212c0158dff03aa1874307818903b207cc1f38e2909e238ac05c81351b42049471781d70f2638b20ebc3350aa247aa05cc4f11c56059c511847b144a289a002ce1d055607540cf802b1bfe175c6bc803705fe096c44d88a3106614d4425832b1a9a04ec19d84ed017238a437a94a309a601442928dc501ce07640028088817300ac6ff8713006e067c12d88a31096246c29a88a1105e21cc44d883303aa1bbc05c81d90112001400380e70976067205cc4f109da117c69b85cf1b8a2eb41f683df1c6638843d280b90f7a25643f893cf1c5902e627784f30bc612ec0738005001202e404494930416075c1ff892a867704ec9148091011a36840ec80071b8a0fb41ef8e331c42524c1fd90ee86571c4c70e8d7905fe09642eb82c10a122f74714833b0de21cbc276850d1fde14bc71541d5833e00ac6ff832b1b8a0e2c6a681d50906387415584a48ddb0cec48f44a58bae0b045f78193166d07561c58d4d0656371401d819f005637fc2ed85d70906387415582c10a1235245f78e2907f61bbc2f482611c66228437988f103aa1f52241c38b1a9a0af60158dff057a29321c5c32b1b8a067c0158dff04a6176c2ec85d70c3a183c03b82af03b207cc55d8ae7071638cc95c85e9114638a44258713057e1bd470e83e70dc2120c6bc813b05fe024456684ed0eba43a2241ce1d04b238b4180833b15990f9e2eb804d2946543427683cf9c560504048438b833e183c195861d00ee07cc6e281d9055e2aec01d802b1bfe49d471694311146246c425838b1af20f3c6d08059011204d415f8e1c879f38b412986730ce217642ee806d018600a40268e2912a638ac09287510bb617642eb8e0128350e2e0cf82af24ea38b4a1888a310960cac6e281d9005637fc12c80d5061a4d0448f838b1b410cae0cf85d70bba076c6bc8037036a06cc021805103a6353471482af0dde0984451884b268236841e79275065638ca1e7ce29033e35e40158dff04b219c43338e2d0ac20c342998c2f0717229c19d432b833e175c0d981d30bba06d40218d4d055e014471486ef03b635e401b8261114223c41c588a3109614d41958482871712643f9844886574d046d085d705ce0cac70e813b0112024400284f101ce38ac25d952c833f0ec41e7819f1c65076e0249488833f1bcca3b402b84fa00ac1d89291292d00ae15085d70056228c425819f0dde1ba43768e291c5a38cc26c85091af2353401b805b29ca023404484ed03b2115c6e2419f833e0ff471085db07f617741d7419f833e35e401590511c5200fc451884b113620cc86b82a104fa09640ed8e250716353402d8a41050a1c1c71783e71b420d2470e84a506520e4409681690e150f9e6a68e2912fe27641f38e1c93b30d7c16589d9044a45f24eccd4d1c5218643078e2b0a2213c40a08a4492ff04b40a8870b811a13c4715438b871638743858287050a1ae4003805f074236847108257282d1c2e1a48da10e1308940a5438b894a0ca40b082c907150f9e25283290721076e22f819f1af200ac45088f11136435c150849d0886074ca388dc513b207646a6815f282e368402f82850692387425482c90725067e01590511c5200fc45188a111e221cc44d883321ae0a84124897f033e0f9c71981db07f612743f9844483b725fc12482a10056228c44d90d71066228443990511c5200fc0cf845f04b20f9c2ee85db03b638841d583f90086175ca3f43e784b20a84015889b21ae20cc45190511c5200fc4bf8249114221cc0cf81db1c42176c2ee94fd04b20a84015889b21ae20cc45190511c5200fc4bf8249114221cc478819f0612076c71080d50bae0f9c6e282050e12127422f8259088a110c3f881d3288e252a384c45f0bb6199c5a5833f0df21f421f3c5d70bba010c1f381b483b709f42eb85dd0c3618741cb83fd0836076c6c28dc4888f010ca4441db88be17740c4820526922d920cfc19f1c4907563f88446833f01dc257891b1a6e176c2e785dd094e51046e294dd2a820ebc71983fb110217a4a9f80dd0a5e06840cf81d503b6001c145870b0e12183449284f91d9d537613e861b0c3a106c71094dd02ee20e402f90db1b4155062ed85dd07c20eb2a9fc5d7110217a42978a8f02da38aaa20c5d70bba3616021947e92ff00ac8288e29007e228c4258535114220bc150827d0bae353402d94e5288202240468dc503a636140d983ed07be38cc71087a512fd) (ReplayFast.packedGroup 6 0xf9c6e28e2102ee388c24c81d70762120c6ff83fd088623ac47690d7106621bc1d0819b0d72000414544838702001415d8de087cf0e040028de103ae09946e28e251c42388c48f846b07ce0ff415d8dfe87cf00146f081d704ca0a7471183b11c4a067c70e8955106623ac84181d91aae35321c0cdc51c46067c70e861d0c1e0cec7ea8d4d03e60ac49a7433b9c42388c0cf8e1d0c3618746ff841b054a4d120eac1d5033e3874711833b054a3f546ff433b83aa175c2848e291c460cec6bc81d71c4a00146f0861b0c3a0f9c6e28205168617a471983e5070238821f3c0051bc20754022949087033f546ff841b211d0cee0ea8005058e37820eac19f1c3a38946bc830303ae00146f081d504c3099448f41d59af23534016819f1c3a04ec0ea84991c4a0c0c0eb80051bc2098419e8e2309060fbc1f18e331c42067c70e82b1000a378413883b104a20f9c3f8803b1c5e0cec6ff8713000a3784128803b1c5e067c70e82b107ce1fc43d285db0bb2175c37087350eba1cbc91d84ed1c5212bc3758381108a23ac0468445094b015c1fd82928703093c41982990d82023442588d10eea0e02241cd4d033e387471182b11c4a35e418181d7000a378430e860f1b8a07cc102844783b22a6a19dc19f1c3a0cec86b81248677016c0cf8e1d05620ec40028de1108a23ac044844503b20ff419d8dc487cf067c70e930b215238bc6ff81250696234a1efc12506960a9c4694261833e38745ee82b11c4507560cf8e1d1c4a35e418181d7000a37840ea826f1876126c71141d58bae17740ea81b104c10f3e15283fd17e90e2e0a9939284c307540cf8e1d1c4a35e418181d7000a378412886750ce217642ee8dc5040a388c24d8c3b154a09940ec8b3d1a9a0a946ff8067005202a40a980d283ab38946bc838b1b8a08140cf8e1d0606075c0028de104a2388c24d8c3b067a099459e82a51bfe1c4c0ea8260871735e40f780051bc2075c0cf8e1d1c4a0c0c711849b187609946a682b118190bc62eb85dd0c3a183ca5541d78bb617741d681d70716388c6bc8e211c4a067c0028de10c3618741d9841b05e2353402282b9273d0e2e0028de10c361874025841b0576523a0ebc5db0bba0eb47108e2503ae176c2ee83ad1c420e2c6bc8e23000a3784025948f000a378415d8dff07fa32121c5c5db0bba0eb47108e25033e00146f080d507163534022939f057237fc71183fd076638942238dc5040a2d921c5c5db0bba0eb47108e2503ae0bc603b8e25000a378430e860f1c460af46e281f3040a076454f42bd8bae1774a1741d78766388a0cfc0051bc20b140028de1057a0c9c71683251af2075c6a686710cce067ca728a4b02e238ac2af85311825067e0028de1033e388c0eb8d4d0c36183c1548dff0e261bdc481419f9c46075c6a680051bc20af41928d79005a0c8c71282e70c3a183c9968dc503e60f2410281d9153e2a6c1f282a91c4237fc0cd88a710e6368442a812f033d0af60eb8d4d000a378430e860f05e24ac46e2838b1f424e3c7128d79040a388c0f981d9057a2a621c5c005058a3782178c0051bc238cc17882c506510cee1f18e20865300146f0804f215d0bc671181d71b8a00146f0861d0c1e07cc16281d71a9a07640028de10bae42ac71485e9158a0af61548dd51bfd075e03780051bc2355c0028de105860af49968e331c46011412886750ce217642eb85dd0cce0c94191832701a6389401483cb00ce075c6ff8e2d1af2388c0028de10ce2186c30e86671c5215842998c9907c6106c71083fd197d0af66d08e23000a378402282c304a219d433885d90bae177430d861d1b8a0924173832506460c9c6bc80d31c4a38b405b8035040a00a402b80671bfe092c15e938507ca106c71083fd02ee26e4418885301d214242998e28857b175c7198b950bd252f2124c0051aae37820ebd23b218614142af419f816e520a092c34b285100ee38681d4805717a42998c40800b388c12c802b1bfe094c0cf80051c4a00ec70e849b05fa0aac38981251142227447888cb04920e0415e8da1069a38bc0eb81d58bb617640ea42bd8e26389470e849b0bae43bc87183fb0582110c6a681d303b23714a3883371295092670e825d1b4201b4712849b049109863cb8e2e84bb04b40988135027235e46a68e2b0082019c160890084931c4c14b829b05820fec6a684430276074c0ec94c11af1049601d8e1d0556001471282fd033e096c12e81250dd238b20ebc339123d04962eb803f006e38a426c8d7880930cdc48f403b805637fc12985db0bb200ec717871703aa049424c802b1bfe00ec71793c51a9a0abc01880051c4a067c12c82f104b622844789513057e01246b64125800a389424e812483ab1cfc8d04125805637fc01d8e2f278a353415782bf181902e639f878680930fec22181d303b2530201dc76d005637fc33886190076229c2c3403b807601240158dff149a1db4339861b102a35341578c190ef62fa2024c02b057e37fa01dc4a9000a38940158dff093a00ec38982bf174635341578be10efa301201dc76d0ce218640378586800b001401d832902ca12ac1c8403b807635341578d79006e00140ea819f005637fc2eb8713057e229c6d08059016e01249a081d303b2371498d8296809309244228847113a0984a0986b31c6620a41f083ed1c42)) (q (ReplayFast.packedGroup 6 0x183c0c485e903e6067c1ee833115a62f7403e843b129501f61268d551ca639c403e8177294a12aa0cfc60f0c3a06240f982ed0176175c1fa819f040a2d0c55481d71aaa39c409d84ab218e520a0ebc5d705620a942158d4b081e2dd20cfc60f0c3a07cc2eb8e631ab251b41588ac48113000405d83b104a201146ab82c705ce02240cf83270076075c14482d70a4a14bc0d083e71ced06862f48039000202ec2eb82050676247476784ed0716520c429884f10e243040d084ab03a64754747438b96860da45af433b8176216443a88bf130a06842558db903a60e2a16bc0390176220448a891d2182216425580e9040a39fa144c7b3007238f41028289299a2202144c61b0c1e14bc16b8e4483af09440cf803b1aae0c9c04482e7058e1bac2578001017609340eb85250a5e0a247258e3d1b8e391439d83e30a1a38d489d844b0f4a1c1486a82da8513355c17382c70f66000405d824d06761cec25588b90512373c73b83e30a1a395489d87a50e0a25aa144cd5705ce0b1c022828907c6374c1f3c50d273644ea144c0010176293425588b9115622fc39d8347049a0f9c35c87a51ca6381c72c849b054a14349568289025a015c05643e792d631143828e130a1a44ea19dc25100760b1c30d860f1d1e0b5e3fc93b483af09440cf803b1aae0c9c04482e7058e011437580390972000405d80d5076219c433381d709060f8c1f3855b0a1a44ec389833b10a6213c46b90c105ae12ac7388e5d1c2e112c61444ab868e4d8216bce4b1c6a380c39d844b05ad0cee19d80e6890700e405d8dd91b8e0d1c39d82d9117222f448b85350982039c276812d026202b40318d9487cf09440cf803b1aae0c9c17382c70dd600e400080bb07c6336c2258e351cba0d1c39d82d9117222f448b85350982039c276833b825a07bc05841d784a200ec19382e70dd612bc37b824d1b9e38f473f83e3068e1cec72a82d90f4a22e448b896b09821c14276872e833f02246ab82c70002075c0cf83298a660b9c37587b30072186c307901f098213b43fc8730833f035433384b90ce2158400085d70c36187473d8dd71cda0f8c0cf8e5b0836385422583fd196232bc25d852f195a143474641d78cce035425c86710ac2175c2f481d71cf608145ca41d78bd2175c0eac5331a3502261638d570972035433885d70cce0c8c1f483dd066211ec2b0819f0112394c72d8dcb1c0e38d429985e9054a3042044c61b0c3a067c20d80d50cce12e43388561058e02242f48dcd1b8e375c2998dc3054a0ff45fb419f858e2932044c0d50cce12e433885611aae0b9c1638039000202ec2eb8089182233cc002837b1b8d022616385d70c36187429785331c8e3a34736850d0112106c70a82a507fa2fe2044c2c70dee459a002c6eb0bae30444408cf3122a2a248608e391cda0d9c45240018bae00146f080010112355c9e98509065e0cc41f583e907ba38a46bc8e2d1c66388c6e28e210dd653e2044ce231a9a00146f0800103ae37140ec860f0c3a07cc0cf8e1d0562094433885db0bb2175c33386f703aa35e404482bb0e262b14370832907d638cc2f48e292476430c85585030eba157a194cd79000200146f086710cce44b486983311c52158471685331585075e2eb85dd009e0fa40da40899bfe016c016819f1c3a04ec15881d9011221140eb825d1c420edc8b7425d8bb617741d641d7833e38741588001000a37841d883dd22de38820eac0051bc21bdc6a6819f1c3a0ac4000861b0c3a183c025832f293a09ec42082bb07620f746e281f31bfe106c710802f03b245bc02d83fd108a23ac567808906e6110a000c19f1c3a00146f082511c4a075c1d881d500020fbc1f18e331c42388c3d2849b04ba0ccc13282711c5a0cec1948d4d05621c4c6dd861107f61b92194c1d5000a3784000804b292109760028de103ae00041f78e331c461fcc1f3832904ba389448f846b17350f9e19480051bc2075c00083ef1c6607542eb83e709b238a437584af07c638843d2824f076209442ed85d90fe238043dd82bb00761cd44be8dff1c5e1c1c36043e79c4a067c70e8e2d060a247a194c329000109760028de103ae00041f18e211c46186c30e82bb23a237fc124c3fd1965019e1fe8c32800300040ea81d71c4a067c70e80051bc2092471683051c46126c61d8265033e38740028de104a217642ee8c0d054a0ac46ff8d4d00ce505c0798da104ba2a021c0c525247509260ea80051bc236b400081d71c4a067c70e861b0c3a388c24d824907ca38841c082b91bfe106c1fe8cba870337140008e25033e3874711849b0c3a183c6a681f303b22c4a124ce25033e3874711849b03aa175c26c8e29000a378419980011b8a18743078e33070217a4586824903e500066e280051bc207540eb85d70c3a183c00083e51c660e041f38e290bd2120c199824903e62c7a241cdc5000a37840eb800107ca38cc1c083e71c5217a4712819f1c3a175c7168305163e247c11b8265151e0df460d43e7800a37840ea819f1c3a175c91d84d90a9638b43cf8e2a8703388c2eb81d91a9a52f40ea81d91a9a057c0e98e33000a378402581d71c4a067c70e85d70bd20e047168305123e09940548c1b00ce0a946ff4381800a37840ea81d91a9a0a2e1998d56800337141c080011c4600146f081d9058e3532000c381053a) (q (ReplayFast.packedGroup 6 0x20c4252826504d6398c9648e72833f09bc48f4089872e0bb405d824d076202240cf889b011a0a2401a817707ce35a41d189550d7e1aec1fd83fd05b622e4418805723da022a1f3c24d11b6236445d903105b60b5439a86bd068620e402b82d71c1a37741c5ce1506530cc448f42d78bb617641298717052e1b8413683f70df237da144c3b105da02ec044819f113602342ed85d91b9e370412883eb0512236445d903105b60b546eb873506861bf46e187170dc10a266ed87a507620bb405d819f113602346e08b4d073e370c1fd81d7857618420cfd0c110660b6c16a92b30d760d0c1cf83a307f605dc6ca820f1b85022604482ed01760ec46ec8e7f02ee067c6fd808d1136430441982db0d760e8a0cfc2ed01760fac74d8d6911b222ec81882d51d2a0cc4253836f1875022617680bb059a03541d886710bae199c1a384ab1172430444f88d7119212840448dcf011a37041f58ddb000a2d346e88dc32476430c28485030576067c2af408d806e0aac12d408991ae227c17680bb049a0ec401a81771ad225541d183fb07fa1ac435f82631062015c044829d0526022e7068e1b07d63772044cec3011236648778ddc8113022415d826504d638349648e1a81132f74149826f1c1a312c70d407f8dee000430d861d0112001403f82c505760994045884123a20f8c71e8e3529d20bdc2258c32811738e42eb861b0c3a183c0f982891b8e51241ee85e929d2106c57a407f800a02243d9800101761bdc126861b0c1e022c1738277009e01fc046870d120501fe307861d03e61bac01c84af0762175c6a78e390512371c0ec83dd0bd22b1471a81771512527c767886d00fe20a2046c60f0c3a1bdc1738277009e07cc17b86eb007212e425780bb01aa0ec433885d70cce02342f481d707ba398ca368aa901b6038454792a51631075e307861d0dee09dc02781f30bae186c6ea841b03ae3824a268e072732527c3d2873310e9075e12681d71aaa39c4729805b0e761c1c3d2817712a1075e12681d7055235ac6a9873b0e0e1e940bb83fd12de2374a8741d78bae2b145fc81d907fa354a046c6f704ee013c6a28dcd1bb2373c39d83dd1b961e946ea8dc300b60ff41548c4506a222bc142408b800a02243d984b900021bdc04681d704ee2f7402782d7065217a46a2808b1b990ca6307861d03e6175c30c8ad3065235540438081187a2a3c19dc1710a210ca6307861d03e6175c569861b08821fe462442d78c1e18740f985d71c72371ca2490a683af094401d86eb095e02ec1d886f7049a0cc41938e3d1c961cec14483e31c6a112c3d282db117226044b5870503ae1cb2144ce391c7a175c30e860f03e6371ca2485e9040a2aa2046c0050112000404682890652359a144c089000a023406a8667097219c42b080010bae187430782d703e60a2419d8e391c8e5124a7b433b8bd20c8c19485d71cf639b410281d915510b5e0448005011a000405d83b10dee09441f483e305ae39ec7368e5b08960cec389870d1c2a3a541548da286771e9400085db0bb21b846dd873505b622e446b839f169a0fec3088e1485af0ca400042898652375a046c6f70c3a183c13b8bdd009e07cc01580671b9a371c045c2a91baa370a033c0d50cce12e433885610bae17a45698c4103b214cc736402b81aa199c25c86710ac2175c6b3802b1a89001604484b901aa1bdc00086710bae199c1af82ed00ce1584045808d1ace14cc00282771882013c2f48d44800b359c29980d50cce12e433885610072000405d833d29520f7423d8d45000a354a046c0d50cce12e4338856100020bb41af85d70c3a183c09d808d067a52a41ee847b03e60a2415882d71bae17a40ec8ac485af0bb401c80bb0a66039c601884f21820dbc452428981aa199c25c86710ac200e405d8e6d1b9a394c29980058bd20012046c0d50cce12e433885610bae09dc5ee804f056237340158e6c81170004132807d85da247a033c00105da022437584af017609442eb861d0c1e00ec03e829d057609940458067031217a40f98ad303b251346b583430e0e12ac4a588b9084e22ac143406785760a7400082ed0176019c1f48dd91a8a368c6e1406785760a7400082ed0176019c39d84ab117e02346a28d4b07c631143d28d52811b0bb405d813b0119019e13282bb0002186c30e8dd91cfe385c8e883e31cba112c033408d9b460cec24d8e0c811735547388da31c1101f6128803b00020bb404486eb007212bc05d83b10dee09342eb85dd00fa067c0468d551b9a398c738813b009e0f8c39d84ab1ca622e422587a511ae21244b583a30e0a001c39784ed011606c2046c08900020bb4128803b00fa067c05d828905ae04ec04683e31b9e376424d833a811b0224128803b000201f4176819f05120b5c09d86eb007212bc05d83b10716126c73f8e550956368c3d288b91c1a235c4248713053244ec276808c87171bdc12885db0bb2186c30e833b1cfe397422587a507161cd437087130836385c1fe8bf287170cec12682db255a4cf445c83431b7225ac70b870521c50cee1a3935a85af00046b58d451ab20d1c1f18d5308962f7a144c25100760bb437580bb07621bdc15882a51ad635146a584ab07c61c4c45c8d530e5a26043d281d78fe21eea0cfc3e9066237346a282b117b901f617687b3007212bc05d85d70c3a) (ReplayFast.packedGroup 6 0xb341d88e5d1caa12ac45c889f1ca602346f483eb1cc2094c38982bb0dee00146dd8e57066242aa044c71300ae02242ed85dd050a0d1c9c68e5c850b081422f82ed01760b341af80d503ae397425588bd0a6a520c09d8d5316920ae419b41d78bb617749c6408980ae176c2ee938d1b95015e02b844b0112075c107c7971bb1075e02b80d508be0b341cb937307ea0bb41af870d04e2045619e891e8113117c17680bb059a0d7c06a83b1040a2d3c19b8265167602241b4836729061884239408985da02ec16a8993117a0de45d4405780ae022412c839705da02ec166835f01aa0ec46e683f7011a226c86b90c10956376408a8dc304a60a1208ac34309e5015e044803705da02ec12683b102ee04540eb84ab117222f444f88d704b6098c14e829f0d621acc1d0883907f6015c1498e0883af045404481d7072e186c30e820f1cc636ac20d838a841f083c14cc29f1c11083e17683b10d5a38220ebc11502ee02241d886711ce20a641078e6303ae36aa14cc717053a0ab45d18d54841f0d140838717006e0bb405d824d2672226c860883305b21cd435e86bb10520e843c3805707f64f0a08ac177011200dc12c839705da02ec12683b10bb6176404683f107ee226c45190d7218220cc29a84ab022a094c10788a505b21cd435e86bb10520e8402b83fb23da3a5437c87130dc1083e1a28089006e09641cb83f107ee0ec4176808d1136435c86088a30a6a02ec08a825309560b341af80d5041e36e4142c7170dda09c62ed85d924ed083e0448259072e0fc42538673044a50640ebc225094e1874333860f03ae054c0ad81f30d56090a0ebc2250cce183ca1a8244822b0e5c30d861d083604541a1834509a504561cb861b0c3a106c05d82ed0956229416c86b70532385c70a86f9022a04c4269411585da02ec0738525266102261d88115011237040bb81d71bba0d0c1fe85e311b20e8435d86b9204a42e414c41d78112370401a8115072e0fdc17680bb0762175c0eb8dfb095622e445e884910e214d47ea8d4702760ac40ec809101ce527c2768525097649746f941d784a60bb4166835f01aa00ec3764089822a0e5c17682cd06be03542ed85d90c3a183c1288271050a113404483f51cfe1c0438b86e105721cfc0f9946d067a2b2a044c11504e20a1422683b10c3a183c1f58089041e1c5c15c81f303ad0ae615c8ba283af0ec422683eb041e075c1fd871705da0b5c19484a70942247c1328be086530fac05d824d07620a74158843b052e35bc6a2800d00ae1e9401a81770dee09dc1d0847b11b6274c41c42d7959611ec2508adc841f04c417680bb0bae376474d80350f4a083c16c88b9117a260429a80e70a4a48ec74486eb0bd21efa107c73906523a52044c3eb022a09c4142844d0112114422982ed0176173c2eb82d70d7e34ec6ec8e9b02ee083c1fd950f11b222ec45282d91d2a1cf41128331175630ac93e85e727ad0b5e1f5839705da02ec1268d951b7236f401a81770e2e1abc1fd950f11b222ec37488a505b20a3c39a82d6889b094417680bb059a093406a86750ce217642ee8345041e0fec22683eb0dca034c6ca8db91b7a00d40bb87172a1e2364374826b26fd1ba66ca861d0c1e0a5c5d1805703e6350441a82b103b226b2372c6730d7e129c11294188d7f0bb4130933a889b39fc2268dae841f1abc73f820f1b5d1abe1c58db904c21842142c3970c36187420d828506860d1470684d387163672241c87103350e2e25390da850b04541cb861b0c3a106c13883b107160a941fe848309a6178c46c9493000e05dc1428dd7115242dc77445e3915a22ec279c2990d6e4092269c48307fa0bb4166835f01aa0ec426983eb067a308a269c3fd1bb63a640bb8ee91172235c45583a10d720a62241c3fd04a20e5c17683b10bb6176437e848309a61cfc3708705053222a446a90b7204a1aec1d081771b9e0fac6ed44d39cfe0fac74d448384a21ecc1fa83310076355c6ec94391ad60764567438b85da022c706838b059a175c3cf8e13000a384428190c284e3045417680bb068e12ac45c88ab04e2120c70683290f2638521c0c3811c21120e15283fd0e0e0a1a14cc2a507fa0a1a138c0bb05da12ac45e876d05760a64138826f0e26094405d82cd049a176c2ec85d70dc236ec3ae83311ac6373c73a803502ee12bc41c8057052d0a6615d82ed059a2f7485582b11aae35646ae83eb00fe35ba08ac2ed017609341d881151bd6120c39d84ab117222f46e68e63006a05dc1f58e7304c20a6473390ab066212963c98e6c85331e9446b84af0dd620e44b587050531120e24182ed017609341d88dcd1cc639c401a817707d61c5c7398261052e0a5402b83fb2926236c46c883911761af416c4483868e0d147388dab089b0aec99d43e78ce64fa208acdeb072e0bb405d861b0c3a398c20d8e090686045445283291cd904561a18e63017622f442e84a7022a1232144c271123d045610882251b5604c402f811481130bb405d808905120f9c6f58dcd1cc638241f583431ce635a422682d487cf022417680bb076200dc1f381771b990a2604482ed01760ec41448dcd1bd600d40bb83e78d5e501c16d42898112373412c8089072e0bb405d803502ee0a2446c88bb09560f9c738428982ee00d417680bb049a0ec46b483a312aa1afc35d82db1172)))) (q (q (ReplayFast.packedGroup 6 0x234127835f01aa075491681d500fa083c1d88005000201f4015824f011a01fc12c825b0e8a228c29a909105ca02d4131813129061e5c73f426380fa1e5c6dc41d5849e001400081d50f3a01f43cb8e9484b3023403e87971bf5093e046800500020b9c4b3943e83af0c1c73d40919bae3a642f48e86811b00ac03e8005000203541d886710bb61874333860f011a04542b0809106324d7c1f58d5703e6093c1838bdd0576075c3c98dd883af186c30e841b04b2357472b8e6703ae384212cc5d70a66310456885e9053207646b7424f8c1e18740f980d5022a175c6eb8d671d0e396c74c8e6d006a17a40ec949f158a21b415d916f1c29024606a808d022a00ac03e824f060609640488057040a0a147438287058e098a143cd672872111c73642858a661e4c744425980fa00ac046824f060603543338671022a158412c42638bae2d0c29984bb1d1a143459f425984b208146ec87931bad09665a0826516a1093e73d82018f2639fa0ebc1d907fa2b3a046c005011720dc000402b800a0004045808d034200aa0eac31f123d00ae015829f054a37aa046c02b054a01f42528e70811700ac15283071cda0b9c01582a7053e0a9414e8deb262e3552015c02b053a001400085db1b86023412c81d505ce0c0c18390ab1c1a022c70a8e1126be1d1437e8e070dc638220eac02b03aa385403e87931c2d075604680050002068618e891e811b00ac6ee82ab1c1100ae14e807d000a00041d885d7011a00d40158be30e260224a1f81a105560ab46aa85091cda253c3c988a31b723a2429a80b7026214cc07341a18e2602246fd87931bed022612a85db0bb20222033cdef0556398a015c7130572068400280010e26038c14e81d500ce35646b38d6f06320c1c855802b1ab9019e0d081d5000a000438980e3011a0a7430e860f0562398c18c90ab1ce607cc7368e67060e019a0eac3eb1ab20ac473141a1800a0004389808d053a01f40d0820504aa47a40ea8d6b21c62d8c1a68d4083ab17642ee80451bf10686071829d056206841028303006a03541f28e53049e05dc5f181151b56399c05b8059130a12bc86f41a18cce035433885d7022a15847338e6d0532075208ac6710bae199c91d90c30a06157a071c2550bb617643a286fd0dc1023638983b1000a000404682b91a8a0ac46e6408d853a09542ed85d90bae01fc6e082ff055a35145f187130a1236546e880b702621bbc13188a30a6a039c04880898e8a468203ec07d011a0014000825506060d7c06a845f007648b203ec07d000a00040448e63063e1e74736407d80fa023600280010e9609542ed85d90e1a1bdc370407d800a000412a874b00fa023414e82a505620aac6ee8d911a8d0236002800101120b9c23d80e307ee04542ed85dd075e0fec9a8874b04aa0d7c1d886710bb218643c58017001e06849b1870d0e4e42242c184a1011a110c0e9816d0155023647688f1113a233c0468d991bba0d2476141a181c6075c1fb411589423032071c00500021d2c12a80068123375c2998dd081130014984800080fb0fe4003c5db0bb24a12002c00705da0b341af80d500fa0f7400286ec80ff00dc01a8dc080fb0bb4166835f01aa001408a40578a5e42b2002c00704ae00ec002400780ae372c002800705da0b341af80d5022a4dcc01d4007806a0bb405d82cd000e37a404488a30a6a01f44c280e901c636a4292812d027e04ec72c8d530af214342e3407d85da00d416680bb000e37a404488a30a6a175c03e807f1cb204fc07385250a62396c6b18013007502261d8808d1ca501fe03e82cd01760bb400380d500fe022437d933081130b341af86ec80ff0bb4166835f01aa1524376407d84020b3405d82ed000e37a422f803501aa0ec433885db0bae199c72b86ef04c6226c45088a311e214d448d884b00fa398472982ab01122bdc03f8fef01ce13b4096813f026239646d485790b8e158437c87cf09424d1a03fc5250a6601fa044c4c512b2149403fce5b0df24cc203ec4af006a175c2f4888101ba14bc5478e5902da056c6a98da9055a54240c59340800f0fac7298e61000e01fc72b4007806a175c91d90c30a4a13b400380e710a6212403e8d5305620764048407d8bae1422003c13f027639642828d52800b015c17680bb0762175c0448287000a0f741f58e5d1b96381c7298e61068e1cec25580350e0e0a9445c8da31b6a22ac4388d531b524d7400384a702a6089411f81d3033a17a42848e56800b015c00287971cb90016143808905da02ec16683b10bae0f9403e826504de0b540028dcd1ce238247398035040a12ac45c88bd115614d4092948301d2355409f8525034248ec733400581120a1c16a807d04ca00146ec8e17040a0d0c1528b34800b022414382d507ca0bb405d82cd0bae12ac45e8535050a370c70d8035040a00141c080e8850b0bb41a380bb095622e445585db0bba1c1c152828485ab0f9417680bb059a175c7068e7f1d06398c1528da31ab200142848e74853339cc2f48e66850f022402b83b1050e0bb405d8e5d1c0e37a4255829f1b2d0a1e17680bb0762176c2ee82871bf637ac6ee834709560a9438388b911560a12143c2ed006e0a1c44d808d0532096a143c2ed0176176c2ee90d7218212ac7388e1705560d0c81286b7050b53f4143408980ae02240eb82ed0176) (ReplayFast.packedGroup 6 0x98c32a8fd9174d110e37a86f322910e060bd8811031611cc40188050cee1fec339866b0d42121c2b383810caa52cc22189e513ce15b43708cbd257a18dc2d481b90145110e3fd828713e227bc97f844319b117562d4953a87030e04234844c870307dc2ea91a303120e046968cdf22f2330a2b3c1f70d0a220c4428a8512ba383c9359059020e180462d86a702261624660447383ee1a1434a817b1022062c08888030cee1fec3358cd51402281423482871976096c683863922fe34041c081890baa48cc88a88830b12181454289051c1e159c083858519f905ee0c581110bc61ab40bd868508e633545e684bd88d248c2239c17b0d5a178c0c5863b0d0a064424384732a2e309c21092dc88e72f141d0d075178105ee356818b0bc60644357817b08e6338a0bdc6ad0316178c0c88487047a05ec2348bc5196629d421081bb097905ee40884870d5a062c2f18191074212a4253817b0d633e243cb8f728743121c0c886b10c8210e440284a9094e545c81c900f07422eca358c19119ca2f6432c8cc68d5f1ab40c585e30222341466a8bcd037611a4335823f0d5e341c326851d0d5633c49188c690b8216ec3458fa71a311abe0c886410872545a356c5e303160444244847d19aa11a42458cd510060ea465d945d00fd188624485e7891632ea2f1c18b02222c4c2f184891571178e58287fb090e0a1c57c45d3896648d40f48e6e8adb27944f392fe8a6b207c66344c599c62f5c69884c5198913ce40f8d2c89a7207c5ec44c588d245e2228c3811a02066422844bda4fe545c66d863f20ce3362228c7d308a111ce2398bd6894b49bca6c85f301ee43f2239c659090e3312229c43925d5114623e93651f15113640f8ce4888f16bc945418b96da04440c58c948887070431b85a9014510d640f8ca4831712245de8c55090e204464581f913be278c0c58a652876180c5428c9912b610d464b92ff20ce5234652443584262bac11d818f1941093e0428218831f1a144bc418b98aa322c11b8c8503822bac11e8ca10d0a18ec4c594510b52168c64d8c9712c23262088c24f022220946504111849e10d45328233049e10d45328c8b16da1fec3358bbd0d3607e423289e113ba08e428e8aeb192e38c40598c9d112222548f1888522ee24bc49d85890b8216ec22d8c9919361a2c28991d909ba1dcc8a3820d125a15b425e873b0316063c05b85d30222254221ac24f093215f41278b6d1916119462a882519420db409681f913be278c24c8435047e096c2464435891608bc6428aeb084e06f42518909121622148ac91b7034632648338c9688631c6447941af8de64b2a0bdc7e310062014339866b0d4206cca198647035e443c3e386e1257a088c0bd43f78d4251ac735825a87bb190c875438b8e2a13aa1c0c64921d506be0138015096606bc73743318a3a08fa194d0d30e021f42143d1351925093e143824f13ae275440188051042380463d424f9022093a131c9c1138638045ec424f893211f4107824f04c60ca42508435050e2014198949500de40647f883511fa64e2c80583b505763e7a198c48d08fa200c402833120323d141a983551fe23f4c12a942105be103c148802320161b841da82691f3d0cc6246847d07023d541989005063e0adc2078e1e8703123423e8803100a0e041ee8f3b06a23d04a1082df062647741c543dd856e103c1c5cf37076a3d321c0c48d06a60d541988fcd056e103c7cc83b51ff50cc6246880504aa508416f8023070a08fc12d8bd902162a4a194c80506520e844089038865319dc807833103ee49841c5832886631fec5e281f906610a1e131824f041e126423e87fb050e2f145d98ba703f210c41b38331902240e480784a300de241c1c08f4e850f12643fd86730d4207dc198828717ce10c4407848d07ba128c4838909150a23d444280b31282417c8d18adf03720e5c63b841b0c921c64a538e6487bb07dc143837b17cd0a1e1b7828687430d1c1a68ffd292a3d3a143c331112e0e2c2188433050e27244e38bfd04b62b221c5c7fb24c2128c408890720720e0647a835308b50cc633b8c6118020d9c2189261201e0ca608381130216204466e925714e90c7e1a783531fcd0c667e983552031098e245826285af0cdc16ad2cf123d0aae19c92d1123d0a1e21893f9183d098e127820f093211f440187fb07522044143882504c6318463c916b045e23e456f915911ce0a6694d85ff1761098e20e826319c608bc1198b0514ea06f40c8836d274e2424485888522b2081c0d180dd19b2419c66d42638732098c817428798b60a641438af8853332cc0fc843303222094662823314da0db42518909121622148ac91a3236e07746618cbf26fa16f48f14287845e0a164128cc484b30d541a88f4d292a3fea127c20f093211f44018b7f049e0ea45bc8399102240bc12c8b3316c6098e1cc82251e9a0d341a993a708aa23d4483425996fe0e6410787fb03f61164a8f88fa849f26f44df820f093211f43358b6310422e6c24582590c9a1aac12d8aad047e10cc0ad85bb049e2e4a12dc803100a19cc35081c90caa4bfc70092bd29e109664128b98849f122c59981131e9d083e23093fe83ab16cc28c921123ad023632a916280ff0e64811405780ae3a14746407d844a056c122402b80561e4c3cf8e8e80573a543cc8e8c800b)) (q (ReplayFast.packedGroup 6 0x279c4128bd7178a07e4232953c93cf209489794f31f72338a4f2c5890b09261608794ee92b3119466f485586e22152499c3651a02208469648c3a79a485450348c18c82020c8d8482b92b2021c415892686cb0d945ca477584ca4abc97c833886cb26141168774862303842358759059e0d9418888c1118623d4499925126dd1dd63ba89e5151e4da468d49e5846e26164c28b94939f0034a014985930a08d44c28bd50eea346c11e8a8f0c0631da4e4c7e30de2382a2e4d3750b9126165ca8cdf163e34ac4e484891309272669589c90eea346c4e78a8512b627662d191a88eeb14943ba89d9047634aa4f0c10f13a927768338d108b2b043426e859524cd27664ec823d151e08d48338b95163e2f54688896b18ed276629287751a5527562d684dd29de488c49c49d3832230b2216c42d0815271ea3d92428eeb2e54279c4f328c5029e053877489e7271c66f8d1b09e6261424389d3046e2a3c2448bd5139e2a144ad818f1a221ca444a91891986283c5088c77183609fc077810b29aa348a4e9c985090e52cc2448e270fc6195435281110fae51dc921911f0daa23cc3c38237151e273c542895b031e344483687290b624dac3e8948f13a612a47ca49d38b5e2a3a4e7ccc3245e2f524e3d463138e27262438984938f337ca3184f3198631dc4c28b1f20ea32740de8685138e12245ea49c79422283c31d898b28a216a469180ef1a2126e624482408fb3044c3ec49ad8b2e4b824c9c5870399261640d8d2e9303152c1a0497f8b2a273a4becc83252e114a4b7c10d28964f8a4b5c5ad021650f468591fa866f0d0419b9425273911ee23d8e9089ab25843e684d52745106620b841927ed258686285f48e171a34321925f08861c2a4acc63f010e46c23adc75b1a521dec63e475b8ef21d6a4a9c0d10cf9253e4f789bd08ca28024a5c5f11257152c8f1491588a23252481c04b291d11465b684651915098e228826315492406802834d1e81160625a84b70b02073247cc91f11e34b4447888f905d60c147cd48f99f460be47cb48f1a5a24b4c185936691a3234448f46878d0e3eea476caff15f90096009802503624dca46ec1f7037654d483848dba61a448c897459d8b3a028a46acff911aa3cb4176900691ab0c0c1758f1091a723544698f7091ab4e94469c8d307920edc80548d39ee60ecc7b748d19df2234446982ed1e01234e468900306063c3a468c305060e0bbc78548cf86923f3232cc1910cb1167e7ea841a8a77167c25d853a85e7314c5aa819315b10ba617482f291970b7c16e86c51861232639f90e485e70bcc464830d2995232677d82f51e1122f63fe81fb239e02ca456c7b322c522ae00f801101f52296007930491431c0493d489f8976167491b489d86be050409a8eec8a0b478c34686430bae1a7486780ab0b7a4fbc282888b0be1223e00c818124d1222e218947925b11cb637b872c90f754c49d54875837618ec051486f81062e8242ec7f52581215e23a89cb206121563bd856e908f1b3c6b047d18fa22fc2420c5af2a7520e6a4c8c1c838f071ca2248358cee20442c3482f8222447a3e8cb4718022e9c60e8bfd245e11a483a81c1050e2254564865f0ff61ff488a893b1842066460d89c9138e389c37987c324862f9c936876d182e1efe2cb94008f5b0ea4a0e87ad23591ef60c9887b22d91eee006838904d630fa3bad0f3038a09123b9c64d260d0bce1748fa31fee0bcc78d453981ba222c4998539236d1dae087810b17a51d4637388570dd91cf60d9934d07e510f659c843d16ed1cce30d907f22ad1c2e8cd915d21b11c16236819923461bee83b8eca8df30f949c246ed8dce00e426046e98dd22b0455e8ac68dd31ba45fa842f18151ba62138abd17f51b96193909c85c7039c17193de8dc71a448c042278c8e18aa065c70d0e7e1e144098811211a1bd4113806b0196151499842278dea13f4315872b0c8e135c9f9936b044e151235fc6f7296d1af6315806b80d61daa35cc6f7058a1cb235bcc7b104231a2359c6510a211abe63c86ad904a31a231cc7170c220a5c03990f48c0b1f348a64601a4b2003497145e3832210dc8e1456d911e063a2b3c0f70abd13160fc911728750ca6996832888e7088c8d54451833206445864431801e482a211d4d31a050e06210807e84c706545c3425b903e2e6212cc439032a1ee47c1418b8de6458a0bdc10f16c504460bd87fb03162dfc12c8aad1022200c0888b8b090e0ea45bc8b6309122ccc0fd8399084246ec448889322ee239c22e840506a2409a12cc17b137a26fc5bf81111716062c401880509122ccc24383a916f22d8c96d8b9b0caa38047ec8b4682f7096c244818b02223354234847d02f6096c0e28811100620143fd86730d42122c1d48cbb073240bc407905f18d2096447c8fdb11ce10c420286550846341a12dc17b03160444401866b04c60e04239825b08a24eb4262425b940a280466a87fb04b60a1c65d44c584c604440c5817b070211cc682866b04722a043278cd508d207dc40187fb0ce61a84683845122f207a465d87ef083631a4a1d8891110a46dc67b9067260e4fda228ccd508d21142239c803100a1fec243823b075213146628ce31432285432a8e01227d0e065e6823b17ad098e0bd818b0222200c1c08bcd090e0ea45e08bc51766200c402881f17b2) (q (ReplayFast.packedGroup 6 0x242c471888522b246dc14c81a31a3a32844d08d12967f13cc54848df87ee237a50dcad703562d4c99390f289e708cc27949878bae509486644f3948e13cc1fb92a911be444c2458825050a338c4c3822b1641261e2138c7919420dbc0c8891291c3209468e48df8932518c695487f8b060732279c3f70466291c11984f3222608ac412849909160a1423e8b3f1642338c43f914f283a237c0c88ca091bf286c650487f8312539c3d98ca1130e237c47088e310fe0a6259fc8250c1913ce119852509e52ce63ae90e0915b1d0c3b144f389e634aa1fbc81d115a0fdc69a4b378b424a8a573cae707e52cd6a9791c888cb119467346fb81ba1bea58cc12f1e412c362d0808526211bee37d8206922711944898e5095ff150c0804a458bbe2912567c22b1e2d2aee13f8a1f9c724eac7e848ad95762b3c1fb88ad103a2bfc3268a95143e08bc5ed4a1f98fa50ec30189d5912a348449d89d4915b0fdc586881d08ca07e43268b25152a287c57b88ad19912c361fb8aff903a339a0eac68f03a92bd640e8a9495cf46741f84ad98b6647c2569c62b0e331c64a534ad18e7a0fe24eacc7d0a4a4c1c8338d290eb627549468d16943f287c43c8885037a064c326820701ba348498390671a522754a618d16959f2b3c11c8aba959f207455d83f719ce2c94a79823317b52b163ef86992209287e31a8a1e9577291c1fbcabb159e2b1424581c907ee1a2411c8ad314b633945ec8ad103f2193c88693070b1231c410b8891112a22144329147194e051a569cabb158a08e41fb8a92959f0fdc5658ace95a31ebc68f4acf87ee331c55d8ac50c9e0fdc5678ad1152633945ec837f03f2324c0e08891112a2a1444291771276241c8db84a31a3e419c88693071a2a1624693863109ba4bbc9ca83ff0cbe1162568c22f15752b3e562823915752b362d985bd1a4e1f6468a4acb88ca3392563c75f26b116962d280dd1c992b161fb81a7904a34c204fc1a7013d296e1b7837f14b52b0e08984dd0b26499a55dc3f716460fdc561848b07ee2aec59147d98b261f6255dc3f715752b0e5ec94f319c92aee663842715752af62138cc69577331ca9b8ce495371a248b691250bd92926170800f04ed29160cc82f2944b41b43b049e79e8a45447f8431986323d124a8d4a9123d23e619c8903067920be00c81c324d1194e19c93c9067918e619c88f88adf25744428e50897f12fc4a844018f3640521fbc4010ca61f8c24c83f7022220542ef822f0caa1a84236847d091a531c04694d7035e15bc3eb9477083608e4983877f270e519431c82bb0b1f4cac155456fa5961f5c4178a9a88df1b3c54d43f7845e195435084990d124b2c0d787c50472163c1bf83f70e1a15bc0fb876b039251ac73586e124da1d2c39f8c73042e224444a888510ca11bc82d891f13aa4f6c0a380d500ee43cc55e83ef067d27562c4859b221a34623b5c22f0c131264246456f893208bc2c783f70eda0dfc96587c50f6606bc5d989c1178a270c0fc846524da531c5e9876b13aa15bc5e7906717a10fde92183f70919163e24c822f04724b2c3e287e30caa06bc51f81f7091a281c4d489ab1022279c9368609151a31cc93385890b1e44345454a0787ee490a4f3c76d135626a452e926d151a4f2c5459067221a2a1c2c4929e8e0b45549214653904a194a0a4c189040a052487946538e0a12644f382450916289c5488ce3194233141bf865293cf1c142008499048a122c142858d038a19543f186a113ce490c3fc8a150ce620148d5913893cf2a4478b860d0b1a071432a87e309321db43fc8c7919c628543d987c90f8a07e49368d25021e2754689872913cd2756318912113aa062429149e7872618447898c1c92230dfc1bd8a488e0b2094382446d893211b448a48c78caa1ca415f82bb27ee38e471a83b51bc91c1620088c70932289c6718ca1033208ac2468bd7011a1ecc38248c7880219543f186a1093208ac3fc87b30f9218345eb8ce3298e1c140c481f30142447c33992bc8e0b07dc344820b284e448234bc36f18f1194e0fc8aba8c1b11946714473900a3802200c705140e1264200823e88072ae456f8a2b0c062c6a200c65309162b7c5228af9160a279c200819915d51006329848b144a2b7c57c89b5145626c4522864d0fc61a8496587c90f8a100440a867308e64552200c9b5136217443b6926d163a1a5c087856f1636419c58b863129de137449e893b1222231c251835d0802100c30649e78d12451c4438885128624248c78ac925961ecc39485ef0c622c5a329c9e70916503c3298465093a32cca9591b48ca7194c6598a8983f254f2329c1930c6a109c8cb8652940f281c5444abba34646cc9d34a07904a281c61c8bd68e0b1c141198aba957b0fb49654abb8e0a20945038b2095371b543c34a07904a122c67195391989047e08f91408e0b1c14503864d14822f443268a4118722c6a503ca07153320945eb4a07940e2a264128b20940f20945034a4588ca2c12520c5c12219289e2368ca0940f53cc671470593ce2ae44f388251642281c0fb836f144e2c1423281f70932177c0d9847d15d606648d187051ee6220c58b8159150a41bca054a27936226d432687e3259606bc3d987c5144e490c33592ff0d562c5c2dd80931639289e4d889b5102249b458e8a23822654ca503cadf13cf) (ReplayFast.packedGroup 6 0x2eae750813f02852e965d28ea102623aa2468c33d11a12ea609d80ea974b04d409d8eea974304ec76b4b87815a02c432a90a496eb0a947664b5f85623f72480ce831cea17a46e7434792020d1c1a28f5496bb0a947d842ad98860ab414f8ebc96ab0d2c1a68f3a932712d44c94b51828204d47a84b4f83b2066a5a5cb4b202e2d363c7901896971e743cb904681d302ec17d80e896931d2c5a1c31525312b2e0318aca967f143455e4b0d8e963a4438d4af18a06431255ac50d1569147e28f867d106a1e12567c6fd064e4202566c039299a1302075c039060e14cc31190b501d52b2e0ab80ac957b1c3416391ca956b05bc2e64aaf996e319413f8c08953315e4844491192220dfc1be8c089223244453e4a5ba86e2e321cac2e70729293e5278b5706fe28ba527c37106de28d2437c86f156a0214557486f810221ba523c10b021a2d72513c7450e9e284687d82e4941f28d40868b8493bb247c3ac8b9091ff07ec9eb45fb8e9e23fa1f5c0db01c22a2a1f4c3eb07d217ea4eac74d100d268603f868b19ed237e66580830b5a237a463d19b098e12e467885ad010618fc4919159118d26163ac8f2892f33c847d8830d206d256602094fe92830b9c05386430d1a478c520816702e2241a489c2e70901243e5d28ad2920f0b9c483490d834a33e2484cc8f09763232483cf47259e509485d43f78bae0fda37dca810df633c2471c37d1619237e8398c2c918f481461648af9d8e40542789012912f3b1c0978f4486730f9419c480190020b4c22d477d95e212ec579476b8d121a2c68d46eda0f612e42f6443f885210fa35bcc45115d0db61b6889481f3313407c44518c861a3497280fd0862498a107c20f08a11a5e22f8f6689ab0edc26a467f948e2f92311c5330dd918361f293768bdb1a242f6460986ca2e1a0d4c649035115f636194be8af70334899417d8c6a05f229cc62322c913fe37893c689ab0aa48b744d18b725382232c68d0c860d0419c80c709950fde82a84ca86db24ec1b6407f904201fa053d1e11f6902863218a4080ff01fc1fb80a1126501fe27f80a70ed6029c03f80a11596478c2c4868d0c8613fc23284d51a3e0dfc26844d58c86419c983812d14b61264251890d10ca1adc5918d27175e345203fc0a11596029c8f1868d0c8613fc24c8ce5198e2a4c11985c10b8605c49618bd912822244442807f1a3e1a2c8a381890be2436426a873080ff11f48298ae900fe15f2268c0dd0d1614e425144cf8f9a133a221c4430e5506b60d684d08a73242448788850a72488410344ff81420fdc49980a118f613fc050857a89ff13fc053868d0c8602845ec81f70d5629045668a93127a22649b844ff814231ec05084ff0af7122c6bd44ff814e1a3432180a117b2347c3018a930d5608e42dd8b231186349a279c77d130911b64bc945a86db144c1b64465957a2c8a202c385123d069e25a84b71325061681c8ffd06a63d3a053c1a70143028405384050af611b4279881d030a119432684ff04722a5227fcc7d03ee180c4ea937089e715ec046846d814e0284202857b09e620743e387c30f9611943f3868d0932478c11f81670b8205c42dd860909fe382c194847d08da0aac1a093348c1331f45928d21118634a227fc7cb2a361a3434e811109fe478c198871f283208fc2e08a4f23e6162ea8a908689ff0044009800f0f961a3434e81110e3e50640ff908689e7101405080a709e50a3e0e7828f083506163e387c3030911962c5808d0f861f1c23281858fce0724845869d1cd651ac994868d0bae1934088881523c646ac936878709fe4fdc0c2841a8b171264a628ab9177a2ecc219819106de478c5e2823f0b82244c3458bd089e7126486c919b00a2478c11f85c123cd119640e8bda880b028432680a707ee15ec2028bd503ee08e45478c7726d24dc468d889520ce4c1c49d8d110fb2348a202c95917aa07dc3f3864d09322c7c507840508ca337c0598c27150a13cc48392cb035e1f145088c7706de128c21d8c1b0e521c7c6889155158620549368d228af7029c30444f3963e064464e44658cfe1a2c35591bd1a35115637894048143029c050849904890db62c591fe83471f2c0d140a1904a02820d4c1a909a1028622a836d11be029c5138a4715321f8c08881f7102a291c3f186a10c8e175c6508a19142a1a5c44b82850392399404687110f861f1c050926d03e64eb420d88c715a51156053849904850db646f9113148d068e30b8a1a814f029c11784f3014e0db422a81a3281e2bd440e849908aa119459294c508fa32a40c88433094624244858225110a45647a78207025e07720d1c1a315e90a662eb8c36834720742328ce7164a33240fc837f084e06f425189071212242c471888522b20a648db81a3195234844d08d1688ab1a342eb86a30fc6444c0888815043e088c83f857b0cf90db61fb84f3014e2a3c58f8c7706da115466f81f912b2109c0de84a31212242c4429159236e068c4ee8d1a88ab330c2458405903a34ba053c8df148e20940538404830b061483f440589163312053c60d0fc6191c2eb84f30d46126459f81c50c56286c23e8acf19c631e46508399083a4e9c483890911c623d4442840522d6115413f919906a20d3c60e8189014e40e48688f4e967f2cfc30684f31e2e338c59081f9084e06f425189071212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d24617c4870c2130ae614879b1f823f94150903698533d7c81a47498e1a1e243c291750e92480c4c14c279526207c5484c1b98f6207c63c47158e2a160a5fdcbf71a6220846824bf19402209450a4baf975e54847ee4baf975e0a8ca5d8fb0975f3ae41508ecc97472e8c822878f20852e8e3ca879b208d2d6628c93328c0f3b043038ed685eb3f0c17a9004961b3b4c75081331d512bc60008daf069e3832541ceb91daa0bd47604a49948e3ea41db8f60948f0ed41e68f78882f105c82149dd9e563c141a88f0a8ad301bc18f45318a62410c2b48f2885270a4c14a80171b61258ea3d8814861b0c347f2484f82be3f92424cc731765208e7608ed706a63aa2303c3511d79089e2eb82268ad314bc81f430d9e0a0c347c9433f867e181a298d3eb0a6214b47924119914e1c4c5d18f531daa01642b4813702310c7e18f8fe71f9a0d4c79d431f90460c7c1a88f54904740141aa8f40882f400417a8fbe82bf3e4c17a8fcc80d701ac411868f109219349838a41221a419c8df8c0902be38f471f86ff16961c3437b89830576105c38d915511a2150c33e821f024e3d1496b8a46909301ac411906702be2d2c386884e9047057c80b806b18121bfc5a5882312c621240b3840092c730240af90171e2a2bc45c848498dee1c344ee82e71c7a38fc025810301fa3fc400b8023016a030c064824d0e723d14424915520aa1a3491d9013095e2a0c524872925964584996900b1ee60a5c01e81771fa6017ca528962950748ec80986f720d62d6460d89829093012c07e80c302060324a68870d1c7a38fc42490850d521002524c5c715064052424c6f720d6260c15d92d716c5208e60486f716961c340af901700d6277417388190e562fc42768baf053a0aec163826704ca4f948078fd31d8e0444524884910452926386908911a1208e02d8e3d1c7e040c07e8ff1018641547a2868d213222944228822909f417480d8b9b0fe6403a424c5c308010aae58682aa90332e6c40b8b9c8e371d2c37cc70d0f0d18a640e8b1289ab2d1c6138b6280d701ac604881916961c3437b872f0ca2105c3f1815f1c7a405c71f86ff0f36405459f850325823b1c80980330e36234402589030762403c8d3932d1ee6076437c87c52016066c70c886d0e8e13543148fd28e371c3437b872f0a06404c37384ed0e96422438d8a49153216c478a82e71e8a2bc405b8acc874f2e64072c825171501ae5b18819082e1f8c0af8e3d1c7e2d2c3948c090576039424483a711a24b5c061814d21a201ac12086550c550e9e5a584171812039440884871032057c1638ec705763f4c80787290e1a1f8c71e8e3f0dfe1d2c844871b0f161d3c16f93511e2a003c00f8023019e09947a283a71c0219f4097900b22a6305c34983fd249a15742da8a3081cb057c60482c71d8e0aec7e988190e4a1ca414e8b63082e405c37f8b4b0f36405407288d125ae2fec95540e58f36405402d824b201e1c343f1874b21121c6c51b8f150db6305c01690c3202612bc2998c2922721eac8058a991e8a02dc09780e510a6213c424883109aa4d040ba8f7303a6357a614c7e3234e46b430982431722047c123441796961e248ba815f1c7a405c71f870d221630ac39784e11852184420b90f498572d2c386910b0556057c80b82bb18532d8c3cd92d729be4052613c27f16f128de3bf8e1891c3238467b4823aa163dca40ccc091696057c80b881910461bdc3cd90150e1a2fc43958b3f05763b1c2448b63146e234496b816722f928de54c871b06de3d1478a812f146d306e15d92d698170a8c7634897912e3c525fdc71b02a24b5a3fbc1371e8907c60f881ed0c551bfe128825505550dbe3a590890a420b920afcb4b0e1a309c60d8bfb0b1e1bdc1b78c1f130623443288d9f120603dc5b191a70f961bfc0b3815e86df2d2c6138bfb06de163c128870d0fc61a8460d82bb058e1224243823716c6302c468874b21124d4498482e502e6099400b801f004615dc1d381d11c02454c2ed87f70c550dbe5b1836f1715309e5b18c2706d62d1a613cb4b0e1a442c1558b6305760d14a6f8bf498471e7481b4c1f8dee260c38682510e964224172800f004603bca474c1b982228ea60cc017001e02ba60bc7c3221d28460688a1097f72d2c6048bf118122fec5b1879d17ea0aec0ad8fe506923d4a5fdcb63149e305c6048b4b046a2fec468871b0e1a0aec37b872b068a192c833917d29623b6260bca3718230dc45b14a379472207c51b4c0b8e3605341a24bab97de2eaa0afc71b02be0534288834509ca0a5a604cb4b0b1f163c1554c058e96439255ec8211af5208e5c58b9b10462e62287c04504a2523c55e850f2272469a488c9110d5a20941b5837114852ff680083431fc5163e3a5858e97f71d2c3ce87a120861c3437b872b0b6e1e1a5fcc2e705bd2fde41294d297eb1e743d0904297e31bdc421471b86361c6a467c01705c10d161a28f4106863cea1a2c345119d2fbe0a0813b1e4d0f0679b8f4d07823cca5a8cb511da604e47544b278396106a578c5330a62404c5789014948f2c9c5238a2e95b32b64309930697d33144112834688af4edc22b4993a0c2264a5f2c0051b0d2d565aa8fe706923d5240ccb9b10322e625efcb8317022e14049860897bb03340354bb19fd23f842f48f68975f48ec5d6c50323c5) (ReplayFast.packedGroup 6 0x16437f815d082e2d2c200870d0e960b1c3928a991c321e1408b87e1182e121c244878b26120904007801f255e1eb40da85310f3a40dc7a9902d06920ff452a4531a01e402c46983fd14c1105e018806b248a23440ae8b4b08021c341638a99022e309a1e6cc511479045e5d2889680d7057403582c700623022035c0590062057408b806b00fe1bfc14e82cb0dee1c7c39483cd0a4a2d2c2008fab02ce153c2e582f10d3e15e41a28c510482105c1738565202e3fc47a290130e72426437390b0882f4a8493d8023018a1ccc8d692b1227250e483f43cd80b2057408b80310596012c035807f053a040c90d840102ce14c208bc11700620f340ae4117822e059c20b411780b200c4035807f02ba0a7408b804b05e2105c7d5853116961c3484a85b11866122460d8127068914c607e81010b9a030c17384ed068a314412081d30a6215963ce90031daa3d4c09a9099116914c6763805b1fe2404c7a280332132540a20bc03108010bc6063831b254101f631b859c80b300c40ae82f1248a0b1c1788bfb00622344035807f0dfe05745a584010e961c343928059153238642ed86db182e19fc60a871b22aa15d406786930b6a01fc5408ba51d8e3c54097807c819f19f4067878a85e300c40ae82f1079b2d2c163858e85e300c4178816708010d3e1a286ae85e32fec018815d1696100439485cb0d3e15dc165804b048e091432a81c503e601648d6862b07de0bc2186c3491ea1057e3fb9014822f057401882ca80b31f8c33f403182ba0b1408b8031070a247c0b2830c8063045c02c803102be0d3c42d853082bf057408b805900620b147f2815f123e0d3c3ac8530869f045c1a78fe480b3057408b82c50706247c1868969109d00c60ae82c9022e3af479d80591fca0b1401883cd123e0c5435143cd82ba045c0188fe5058a0c345a4834f8f1e3f9a018c2c91d7a3cec02c82c51f2600c47068fe5053a0cfc0af8fcd1fae226c45190c1109622dc7f3870d082e14c208bc15d079a0b2476a82c5069e0cfc794879b123e0e0c1c2806f04aa016c14e8f53025e180438690890aca04bc05b8247048a074c1088117268118067a981a7208e0d547be86010e3e1c94382479b82ba0b141a78bf505ce0cfc98481711745180652c881b14bd0d3e0ae83cd0c02247c1c1831520060d3c0378f52869f0d3c357460182ca2fd21e6c15d05920b141e6891f07060e143cd878f0c020cfc541805b00de1a8a42dc70d15311a8e19f878f02ba0a746058247048a074c10886a31f863cdc77f870d211202dc09793410aca045e08b885b10891a8e35181c503a609543c7815d053a00c479e891b1146212c04784ed0b96307c386874b221615dc4098bfb0caa46b4003862a983f4a9c0978f5498171e6c14e851f1f7e246c0e98246950735646ad8ed31dae1c3488590890aee091c12281c5102618ac32a8bfa8c0305741e6891f070a0e0c16482c5062a01bc3004759870a0e0c2bc85cb0e522fea300c79b02ba0a74300805b0eae1c343ac8fab150637bc7de8f371f3200cc84c8845082d2a0e02d80311e7a226c451884b082e36bc84c8000923700c46a18f3c9103295c03f8a2e8eb340047a88fbf2132226c79e4757863e1aba300ceb91d523b0476990991f56226c12f8ed08a3f147c793812f1ea1147e09e81371dd5105e63a8247048a074c10f808f09da172c2e685750aee153c28f43cd82ba0b1417383cd067e1e3c98493be879b0b9c0ae82c50f361e3c1e6948b05ce105c30082f4879b057416282c90f1e2a0c3ab875905ce0a7460582551692031c5d181a71f8640e40b48fab15fe00c43d890411f1207641e694311146246c260888109da412c2e586f30b0e1c4492a923f0e0a30da605c15d058a1e6c20b816917eb12a45aac2e707212a0e5418b491dad18060b485790c012d3609a933e88032fd42004345868a4b5a481cb55063120e6022938480fb01f47a2415d969a057403588391696310c9a1858f1872307c32888d101aa240c88991a706ca1ecc2448ba703ee236c60e8e4d0b5e2b2411b8a4a907320e45a6c15d169a2d767e9879d1fc92d365a682a518452d360ae8c0b16ba405c2008b3f169910062009016853f0a7c7cf4c0b82ba302c5afcfd316be3af2629cbd7198a23345904c2ba16a039a605c15d16eb302c1538b7498173b1c154900e96bb057414f8b5d1f3d0a7e150829f201d2b2e1568c0b1f3d1c560228b3f0a1a172c0568acb270115762c385ca82bb12a40ae45319fca1e6c7f14243a1461e248858dfd0e2905766298c2b0cfe2fec29883930aba42ac18986af02ba1c0c3f181150d422e8c4c184fd298e088c121415d8b7e057461c831e893f19ac24f455d872614c45fd867f1856314c2ae8ca70b7e30e49214ca78cd6487a298c531193f05c41c9453197f6310c6158c5311c214c4869923b298a1abc142827f231a3f8a641c26315c930ae1c98c4302e230aa0aac155175d314e0b28c5298e30c7c3c64c5389520e4a625c07121e9172662485032582199c33885610b9131262e593810b990a161428cba988730344128c1c98831c5c14b80170f1530f68d3865118731bdc4c14c37a8aa2c82619cc3328a634c2619c817103e34ca618ce7d0f1e3a0243dd46d1cc5142e243887a882b1c4c4ba8d6d0a1644040388ad3082a0efc1f98c9e8e93)) (q (ReplayFast.packedGroup 6 0xbfc6c3410180621bc4859803e815b02b4080901517de3b4a080c13d027e3b1a056cf1517de3a8201fc031007e04040ab80ad248619dc33587e30dfa0b1c9e98dad2226142470593230e2a156a0adc729015502b601f803102ae2b3c02282c70a8e018c0a980ad0a1a153a0abc10102b600c401f86fd07ce1a84921866b0cf622b40ab8489063e0d2c2c787e3022208dc888850706ca2d1c5d38e3115910d2e0ad81012486200c01887410cee055c244803f04a20d2c4c98e00869700c401f810102b61bf41f386a1248619ac33d88ad06660b9c18f8507069e2f9c30389dd0276292a0adc5650696151c0ad854e8a8f0d143c6434b8b220a742b2803f00620d2c17383330a620d3c3cb854686971594018891f0ad20d2c3c645698ad21d9a2c8c5650a0e4d0a2b2c4a902ad14c654a841790362a421a7cfd31fe2406476393ed1e29055e0808031007e1bf412884170aca01141a7867f0a621a841f387e32486382c33586770cf622b419982c727a616c40ab85810ab64bfc2848591015d16c6921804504a20b1c05687150b024bfa2cec3330186484a2b2c031007e1bf4080867f24861d0420b85648b1f099408845658cfe200c12885650e3e38622b2c50718850d46809852f20290c7e19386fd0d420f9c921866b0cf622b2080c31f02020d4460d815306890d4618f8c1b184e0dc41a8434997ca38f2080c31f0202159460d834502b60d22080c1010aca306c4ee86070276309a2b2c31f06a2306a080c03f063e00c4199810118360dc461341018aca04042a890148a8f2e84795451f9dea3c942f48f2c8a0f2dd45af43b597563b1c78a813d20290d2e1a889dd05da0d2a18fc06f063e306a1a4c5650a3d00fe1a483b505ae4d5401f434b9f9a0d2c802403f876a0b5c1a4829d0062141c2a384890596052c2c785510aaa00fa2a3c5070a8e490c40180310e820ed416b834917e227242a885811c01151e28383b505ae00c45fd859d0a8e154460d834501861224274459d876a141c5fd82d718360d140618489213d141e1da82d7069219fc283878c8b1f4c9c808803f8aca00fa2b4c5510a9f153c2b2c7950f4240622a7d0150a3f1e5c8224507868a0d445f4814b05950ed60378349082e0e0c1da83e70d4200c418f8c1b248619ac33d9182876b01bc63841758b5a16bc635403f8a0e3f8c7df9001208a3d4481e90350e0e1cec6bf805f017e12bc01f86ef1152397c4a6882d07620ed43d18175075a40aa200c21f04890d262a7840105ae0d2428f8be68a9f10041a48be70a9e0d422aec5511391153e5f38371149510061a4856917cd0d261a484010f2e0a7a1a4c34902d62eba1a4c031175e0a8420083490f2a30a21a4c6f10c3e0d242868bb5068e44ec38781f0854338346f782a11cc514c6031834e853f0a7c7e9451f829a0d121a8cfd31fe20d4480c42ad95960ab47e9441780de1d5a1a4c6f10c3e0d2220ac07f074d10067f38fc3054240e21a4cab50a1a15042ae43478a1a4752149c14d0525057e37b815d882a35b202cc31b1b4d00c60ae805900622d2c200815f057630e42dc91db02ce23420afc0591811057602c803102ba23440af92448557121c4b6415f96960aec620415d8062057415d815f00b20aaa17ac34713cd0576018815f05ea1844243803102be1c5c14b89cf2676057217ac03102be184433f848b04890a4e0368225275d057e02c8b4a80cf243c0338e3c816f2d440af8ec680b300c415f805880d7147c586405980620164620803100b202dc73d8e7d05ea0d241c3829300d61056389897500e6312a1a4c03100b20c564ba8d6d002e508433f42f5816e39ec73e803100b2158c1c78393062a1c4c45389751ada01cc038848721ea2e8c37985c91892105430a9162816f00c402c8c41016e00c402c89751ada005ca1082f5070e19fa17ac03100b235b44ba8017284201c445380b7062a158c3c78c31174639fc2e48c490fce105208cc78f1dad02de018805912ea005c16e406b8d861b14467829680b302dc73d8e7d0062016419f82b70e261ae435f865100d618444ba87e700e22b4a05bc03100b20cfc15b81190e2e4cec308829700e601c417a82e7082e31d435f834909da04546d78d871cea188c05b812f005a14cc61544178062016419f82b702321c5c14b807100e618449e28d5b1ab20d2637b90f485eb00c402c833f056e046438b8297001a09dc1c68c2f22e9074658c8f4e8233016419f803100d7094c38986f71b760adc4ba8d6d00e601c46ba90f480b3059401882bf006201640e8839280b30164823900300d60b9c73d8e7d00621c4c4538f5306a625d408c8d6d00e601c44e79381208643d42e58723183501ae01882bf071d0166018805900d6074615f88a70c2225d43a48169139e121c0aed1750f1241b44c1406b80b200c415f88a700d6247c1c389751ada01c42438c330f1e30c45d187e71cfe4b04624406b9d2e1e3c17a405980620afc0b28392806300c45ae803102ba01ac92282c700620d24298841702ba01640188349046208dc03588d10dfe05cc5a5871f0e9631d4844910b0b6a15d42bb88350fc6121c3c58017003e008c0e88e01044e176c34980ce882f00c4035924502ba0b1c0188349082e14c60ad8400882f00c4035815d069223440b98b4b0e1a42542dc9088869300c4035924511a2) (q (ReplayFast.packedGroup 6 0x94c018806b0536306c00b93bb05e901ae3788704808f00dc01887170e7e1bc4998876301ee1e1c2da82c102e500fe01b8031214200fc33f878d05ea1d1441b8105046208dc3898c33006e094c01886f122ae1b8460b867f06ca30cc61b8047227206cc358819503262db2023c3bf07e6515c5b68e31177100fe129873f0e2e45d442386e0806f02b40448037072600c405680370112310c01f8dad12220a7a01fc03f006200dc89e873f0e1a0224056810117f62fc409880470f0e15e40354047808e143408b40ad811200dc6218031007e1cfc38694db227a4c5405683270172055483640ad807e00c401b913d0e7e536c044870d18861e1c83681530a0d01ae3f1873f0e1a44f401d87870ca215fc8e980cb0d662f7411482d724e6143a01bc031007e1cfc01b806b065a452a035c031026202245fd803700d61574080803f262a1ca419086af023610547bf406b806e00c401f873f29b603dc98a4037806e01bc01b8089006200fc056817502020b2403541758e7e0e148a540ad807e04c40448bfb006e00c405689c90a9a1abc1c8831715e215043508811080219f2080ca81104a2a42056c73f070a040201bc03f006e060401f8031262a0b9c39f94db0a4a02245fd87290d5e05d45f8829d106e0b1c05682e283034d4416b4175806e00c401f873f0af21be201bc031007e4c540c08047026202245f8829d006200fc39f82e709fe1c34a6d86af0f0e0d1417f8519063a00dc2a98174830300c401f873f229600c4098808917f627242a0854d007e1cfc3af86af068a05d437c8bf10f0228da0bac5db03e9046e5fe9014811312a404441018ece1d8c2da93e6811300fc01880890202046c98581750aaa1cfc386913d0f0e41b42bf87090d6505d60c082d702ea046c04481310d4200fc018881326a21e2c0238a4b055a0a8489e850103e252820c0c031023636b40ba8089026200fc39f848924e60604985870d0a1d060628383b5149505d60ba811b02020224018803f0e7e08dc0c080f72295060601f82d726a21e2c0b98c190e1a0dba0bac11b006200fc98582370262121c01f8813091200c437e811b04a2022439f8c3d02ea141c022815304f202bc386913882eb1f445a38ba722222b247188364829722ac0ff411b82020224098803f006205d460d811b184e0c7c0c082cb0af612240a582d6830300c439f86fd0ec60ccc16380ac8237046c165870d27a1046e39f86fd0ec609941338837068a09443508813102208dc0a9870d007642543c38519094a1f4c1b281b305be12cc27e85450302046a0bac29d0202022409886a1006200fc39f87e30e521bc4244876305ce097c93982f305961c343c385190482389c32a81ef03da0d0ca3b862b02ea43441a2831f1b7e07d42a9830c86874dcc89c4175890e297424482410f5a07bc62a81751ec50bce01886f1007e1cfc04481010ec620dc199825104be0b9c394829d0a4a0b1c1da82e314b9097e01886f1007e1cfc098808902021d8c17384870fc60a74096823701ee14fc17982cb05ae1c3401d809b02a61d3c0fa878b0d22154c00f81b12692097c186c2ff006f00dc78a42ff8f420c347f142f380621bc401f873f02620224080876304ca20dc07b853f025a0b9c3f18729053a149438682c704be0b8e09887e3007e00c427f82ff182e3f4c7f88ec71e2a405486180bb005a016c45782e284bf03dc29f823713ae2b1c60b836503660bcc12f431f868a36fc02342ff8f422ff2179c2f3148a065454e42df8eaa2ec41a18fff1eda17a480341f58d4220440674089807e00c4044873f0e1a440c9e787870a1a15e42dc906d05961d9499292bf068a045c52e4089806200fc39f86f10e1a1e1c2bc8089144a44ea044c2df007e00c439f870d0f0e15dc2ba85790262162435087290b9a20d42a8854d03ea0b5c04480ce83eb04c42438031007e1cfc38687870de21f8c3508251058e00ec08b8a2723020d140fa89d714aa0f3452c926d038238ec60b8c7685bf00fc018873f0e1a1e1c37885b50ec1097e7b987a11f0904c601888c9007d0406018803f01631bc49984047808e0c7c17f40af896a12dc43f404784be3baa01fc031007e424401f80310e8a04c40808255034e240c02386f122e620544018e011835011e0808903034e00fc01887450262011c16f831d07ce1a8412a86f11836490c97f880305ca2f9c00b800f055a02bc11b80b0808f00fc0188837006200fc8488131006200fc3a28255034e011c5fd92430697200c7004047834e040409883e70d4200c401f874504aa310c5fd94db055a1f8c92186f122964bfc335867722aa0c843888587069605b4388855b03e2011c2be8065015d0d2e5c380470b96156a17fcf450266405212fcf1502723c9a098c03f006220dc01886f1007e1d1412a82ff020236fc1a5857b034e097c61987290e3e3804098816d0a9d04c601f857b034e00c43a282551866455c2a785410b96161c30987f922721eac1a7853106a204c4a2b8ca086a33c543cb8f2a869f07bc626413191a604c41e0434b85fe0d2c0b681010a9d0d2e018803f05fe040412f854f0a1a15042e5913b0e2215ec2c3425f80621bc49ce803e8163455c37087110e3a07c405840379f3e0d447a29013006e097c96a9480863f04fc0988f5085ff04041658101055a4d0a0abcdef1c7a) (ReplayFast.packedGroup 6 0x1fc37d40db81b619343f387f907c20fb412c81c90b3e472212cc0db0c9a08a422f8629298a01fc12f8d00833b067454f841d1541085e0178b4e83e302340e481f107da148a106caf5150107c63f387f90f6624820cec42708662d920a2c5df00fe064c641413183661f4c12c4073a74601ca06dc4a7032901ee5c8807180e208e411d807b03e201fc540407b80e207c403f823b0c9e4c1c67e831503e201fc038864f260e073434786ab0b1208ec0e9845f02621f8c0a281f7021a512c44182bf0b2a04441d88317052a27440d787fb0ce6036c08681f70d3a455495e8937042e06e48bb8895296a116422d93b312761dbc8ff865709621454106820b05b203640bb88b910e220c40ce807b0c62548a18bc07f19a90afe0f8807f20ce01c411d8cf0826301c411d8131057e07c218ac07104760c36117849285ff1f9c0e4841a85e713cc90a8dec85c701fc5e641f180e2193c983823b0472419c0a281f117022e145078b7b052a2d5a0f8c071047228ec038864f260e2e4c34780710c9e1aac2c481f1028a0dfc11d9307039a04c416087e312de419c23e92cb0f8a26f45c78b7f010a07ec5a384730b2907c60a2868f00e2193c3558589260e08ec11c906703e22e045c28a0f171a296c26e8571127a22644cc414580e208bc11d82a0826304c403f8071047608e45408145026201fc038864f260e08ec8338cfd00fe04346788cd5052a31a20a2c13100fe01c4117823b1799036e08681f701b646440a24131904201c411d8b8a80e301c4098823d05bf2ab4163c07f162501c60988a410c9a08f403882c197360afe03f8d0680e304c411e82331482193422f85c123c624cc150807124320ab64108b8a80e324cc41087f300e22e2a155cb9300fe33f2150cbcd00fe2cca14dcc9712fe326a0f6c1ed16450a563ec921524f904c6253813084f31084a8b4131826208fc13c82951626117c23e911305362a3c51a8a8902510a6e23e91130c9a4c1c833845f05360a8467e8083053e31740fc82ab037a04fc63142ab8916316214fc371053d0a865c28a4f16ae0a7e3bd91ae853711f4326845f1702332c0fc91a722261ecc57b8cec852b01fc5568295052f01fc51d429584f208fc245906708be0dfc14981a700fe2de2149c07f171d09e623e8279155a01fc148c629162909e6098822900fe1a3c32686ab0b124c1c8338a8119fa3424678877709ba18fc04182791a02538c3e594c50312444465d88c70fb606f449c865d241d09e603f8a8119e2020c22f825f197606f401f813e84bf01fc3f387f919aa1ecc73c4229971607c640e8b9c83db205c5924131894e04c20e8c81717b5069e21381bd2a4904c6347906708be069c0e885b30a32478c499847f026212e45c58b13032617b44a28949124a1ad444694ed03f2237c53741d1847e069c58981a71a0e06540d39067150233f467885ad1182249c35a92010bcd069e03f88211735065655e8d09157a205c6834185a43a4822034c0691f1d06069ab8df9164d019632190cf00ca02aa0bad2bb083501960328069211505a606e8ccc82ab18d40c981de827f18d4a7681931d7504f62cd911c8263156419a855a825329bc03f8a3282372f1c03f8b2c822f3254a2e8b12820b2bbc57440cb83a6255c2158cb881630abca2740ad8b822a02038cb1300e22f32044c2cb0522110a039d19b0596140c389812880e306ec0fb8689032645148b64067827204fc74e4047827a3b9a01fc1f919a900de4ab86e88063189c38c4017806e005c4538031006e2f8c00b4031802e00dc0188293007e424416b403f857600da00bc037002e293401b82c1002f00dc018803f21da00fc0238017006e306c6198bfb05560bd201fc067008e069c00b803f006e00c41c7832d062e0c9c03893430f1a14c441180b1055e0742033c047034e005c01f80370062019c038c0ad2485019e3c680670a61011e00b80312616005c01b87170c2200c439f803f008e3a8c1c94017806e0afc01880171b7e01cc17a8c1b006201cc0d3803704a601c401880171b7e01cc17a878c80e700c400b803f0e7e011c61380b70aa2536a023c037006200fc03980470fc61c5c39f82530de2122424391ed003a1b842ed88f30caa0902039c0370e2e00c439f878480e3490c3a0834a802f045c01f8101006200dc08b803f0a62121c38982bb05360b5c00b93ba80cf045c6df82f4808f00fc018867f020202dc2ae8116807f00c401b803f0112011c0b481610e261bc44ba872f21da01cc35985552711011e018803f011236b401b8dbf008e0bd45f38c1b0e261bc44ba8d6d0e5e01c43f3865100cd02b612987130de24bfc3974089808e00fc01b8031011202b40658bfb2486069c12992ff0de253ea065c3e70d420e1c243850b052a19ac33d86c3115902b6056867e81633f0c79b83531f3102b60448387008e00fc01b80310de2259c056878d26861d8c0c286cd22120a5c411800d00e601c415782771bde37c487a40ad807e35b401b4089808e00fc04486af05ea0c5401b4089811200fc01b80310de23f540564089808e00c49cd80890f1a1bc49ce82f4815b05cc2df9166808f00dc38b8031007e02e414b80470b6a2d62023c0b1006100fe01f82bf006d00fe02381a7007e00dc1298031015a2fec389806a815b00dc01f80470e26022624381a7006e)))) (q (q (ReplayFast.packedGroup 6 0x3eb21a2c00b15cd0cd62ee882e863b177444742ad8fca46aa14ac2fb203d097e005929284b3002c91e42258a661d42105c68d07b9069e03f81a683e32b1c1a04179801606240c983f90f960d9203dc1790d0a247c1188c37186614c440d85af23be25744af907b22b2121466481bd24e23084132807b00160fe43948189185a345a0bcc00b002e11ac6f1416d88d6005a0a3c81b19910426089829481b718bc31d8aa881b3342403f8b9c81af2ccc0c98ab880f71ecc3e5807a8137026c3dd4097a2220d9201fc39b02f1002e005801b094e19fa005c00b00fe126400d83a68017129c00d8d0529a600fc04b81c90fde002c06b91ad07da0f84a3790f281af1fbc00d82590caa2cd204fcf75203a17a48104097891a002e2458cd5007e07c432a81c50036002c632822b012e0e4c5578c6514fa0dc43f186a11ada380c95e82251e72043c67d91d310a1025e01f81c5003616341158a7d143605b401f87e30e4a006c4fd871f0e5233bc31891ad0e0a1f141f6876d146e43cc67d807713c1002e01f81f1038a1f8c50d816d0d0218bc32a86a108be002c6068cbb171631a4115827f03f20dac1c98a810b5e4a2c4ae895f12ca22144918867041606248798077173e26bc7018cfd0c56474c26d84f919e1002e01f81f1038a286c0b686810d2a174423f82e70caa074c06d845f07620a74132822b0e4a027c50189ff19762e2c6348a8103f216bc1b885a52516393467b895b12ba259406b80d911ea22144338801041606240c690f32472025c03b822519e2135c0a38109021e20a40058cfd113623ac434851927864ce422489051f223ecc3ff8283097d09661f691ac82db006c0b4d46319fd00fe253801b02da00fc06d8d03161e05a45e58b890036117c71894c519fd05b601f845f02d2534c5898b8b054253147188d0082d3122c01fc01b007e341209fd309138d00fe58981f1027e117c15f8cbb171606f48898d01007e05a209fc13f090e05b20f8c0db0036108a0b6c13f01b6006c0b68d0313f627f45878cd30e3e1ca4392870522aa33bc24581f118ca2f2c51b81bb1f4e33ea0b6c13f29a61ca4a628cd528c6122c589801b08be0e9c0b68883110a2a144ae80b3235216a45e341f18f8a0e920f0c5a9131504fe253813f0036341209fc4a7027e33520e3c5a91c7504fea6981c71626444c00d845f0e5232eca3183a7037a05b40fc813f1106221c4428a851286257491785ed251613c45e341c7a9a62c4c889801b038e1ecc1d3845f03f22bdca3141c7a226006c22f91a70e52518c1d3861302da22144ae928b14ee33ac08f8ce8834b2a8c57e8ab10baa2bb20b6c1f91329046e08d8d0481b71fc406d4169a2da450c4ca411b80fe2e6206dc4a700362fea03dd30d06c9006e253801a80e301fc5598bd51792381408d401b88fa05a411c81690c9e05b403d807f01b601c434e845f038e08440fb81e10fc6444c96581af0f8a0c5400d81a5151e07c44fc89f7236e49b444183e724861c14542867726f646aa0d2d2cb0f6607dc03f8a8100fe46dc44389430d0e33c200dd2cb04221c740d291ef20de1dfc830801b227106963f181f700fe07340d289a514f64bfc5118a56834b069415541e183ee01fc67a8a7f01ba169c8db888910ca4e8463341c782d201ec03f822f179905a60e3807b02d205b403f80db08be0784589952b2431078603f8e31162105a60b4807b00fe0ab20b4c169042208fa0b4c169038f05b403d807f01b60b048898d0082d305a40b6807b00fe117c15082c116262a041a2819319aa32ec12c81f9037a1ca415f87bc82d305b403d807f01b601c45848cf52226346ca95816882db01ec3f881e11266478c2c4868d00e20fa40e3807f04be08e428e85bb02e205b40398b1319e20aac60686410376110441541e183c208e412fc25f038e01ec22f81f700fe2a0406e91b70b4e222443293a118d1078603d81c708be01fc7188b12838f1fc403d807f038e24cc5e680db091608cc117807b08be097c346807f19aa2c4c5408cbb03f246dc443888922b224c490081e119e206249f785f10bee0aaa0e3c07b00fe071c156c2331799071e03d807f179a08bc12f80db091601ec03f81c71625097e12f807a838f01ec03f8cd503f232ec0e38a808263074c2ef813083e32f5403f831c838f06f421787bc80f7129c03d847c834f10f42128429168901ee0e3823d047207c406d9113034e01ec0d792cb0f661f144de89bf155a2dfc5ca8b63037607ec05993cb11220aac83d926d0d0e47bc5c741f1838e08f419a41c7894e071c0d3821100f6036c11f864f066a1f8c88991ad0f6628ec5c78b7f172a07c434381fb25022de20e3c4a7034e084406d823f066a1f8c39491ad07da071c06d87e3235a0f840d3821112ea1234a63841a834f069c119823d0541069e0d382ad094e2caa156c0db09122e2a0d3c2ad166608bc0d343458916036a0d3c0db2226117c51d8b95155a18d41bf848b16f2109c0d384a3171e242c394915903ca2d1a156cb331736036c24482ac866b0ab4160432d8b12478c1b240db894e036a190cb91197e32644728cda81b708a403f80db1a110c7e3018c68863b243454740db88fa036c247431580fe33da16cc729057f30342158cba84bf01fc0388cf682d34c344a4888d032601fc22f8af7040e07e40b4812884b3) (ReplayFast.packedGroup 6 0x31cc4d64055846e015203dc02500aa1a9456b8237184d01560a481bf0d0a015453a8a2b097a299202ac055160a322c31d81911036339c243827919650156012869100f211243508111252a121c19c84490222121ca0a81f7004a1a1484b87e3248649ac448888500aa461472889b115be062484d83dd162e49b45618b1c80ab2bac4ef8c550c7621d4a2885a91936325c02a807a88931a14a2b84bd28a905260df80250d4a0f540a48c27222614c21eac44d2226378a0a4c0250d4a05b448f83d5088e207c3488b2310ea165c2d48d2702923452223c4790bae191c84b87cb0be60f7430b92bd230e0fca1ead4c50743121c61941bf80f22f1404d80d7090e069204dc02500f2026c88981a48293191426384d0807f06fc01f4025888e05241d8802506ca11241ea87b9089a514c24383a087ab0d94012814908921ecc31783d50caa469c8b1840688930664a42444786ca05240cc802500f21a142d7928b0ade2f120c6c18d1075101e03c8407034910ce1be928e8293052403c8bbd004a0d943179457090e16bca9d8c84880f21040a341498866052401283650c5e101c4208cb2880f10cc0a481f7004a0d942038c5b0b5e251a219c487029200941b286a50f1a378c203d43b150a256c223414987aa1a94005801700f206945d9814909a50da61b48aba829301e44e089c3004a0d9431786851c4e52cc3f187b30f8a16bc1b8928b080e25941028867244a0524083810f0c4e2f4c41a93d887ab009418bc6a500f204b4120422b9a52148468b41a590362f6a051cb1700fa2c6a012c0a3089a028c18b802506ca10cc243862f034a389c3d98c8b14a2070465941a583ee18bc03c844903324d2c57681a515b6070482c87292a7644545288893157e1e841e583d5116208aa224c62f18fe2b8ca9d88cd0b522fac3948c888867028c03c8bc481470c5c012848706ca028c04d83a1886a14d40cc8469250d028e0518317004a0d9471387b30c5e3afc11b8a6481470c5c01280a3090e0ce640f8339086a14d432c8b22867301e45dd8ab720ea2efa051c025062e0d94243862f00f21a1435280d7282a49ac05188910b5222148bb811d189e2bac64b88cd0e521f4208ecaf9230a321206bc079177a0e8455c4025862e0d943178025089a01e45e2848713de32cca9d89f10b2e16a466e80ef19b10096352831706ca18bc0128237184e01e424389a9147e26ac536953b0b2e16a454680ef150d0096352816d123e0c5c1b28025090e026c3528c270a6a0e1c917889322b218bca0a80a30b1214d440f85970b462c8c6938d1f032623340ef8519023a035ca4c409b80f2134a012c6a502da247c18b83650c5e01e43428025090e026ca0a80a30b2e16a419c8a8d150e26ac0774339870e18bca0a80a30b1201e43f186a10b2e168c2d483390ca2469ca9487b301de236c58e4339a82a49ac4499159197a2c5c6878d0d119a064c0ef8519023a303c06bc07722bd026e1b28ab91782035c51f809b179e194439491a7244e2e9a04dc00b06ca16a486e8407174e1ecc132809b15a10ace40d82b2862f1a9440d82b318661a9418b82370a610c5e1b2862f0d4a0c5c3288c37032644bc43a81bb11b6224444985890f6641ec8ac87f90bda077c31284b900ee1aca18bc81b28aa21d42d48d16856701e45ed422b84fe0aca03cc07908460c5a0c7d137089101e603c84230d4a0e14005894f002d01e63528423070a063c352842300f2068c5fd418f8d4a108c0c78384838b40343ce9032831f063c3f8842317ed063e11584230d4a002c00b8eab00f201fc160818f0caa2814096800b0d4a392497f91a70e52122c921911f0f8a44e435683931f9e310c14284ff0e960dc413f83391f95063e03f84231a020afc0c7896510ce16ac03c86550d4a002c00b8423038a01fc72491a70f661ab42038371029108ae211807900fe08ac540442983561f2c5a98ad7218a0f02213c25704a20ed2211c22d00f110763f284e287db16bc8ef416d87da05b203dc5d70dc501e603c848900f501e603c86a5070b01fc1cd8017122a047e2348cd480f701fc724848528aa01e4a2b881b199241d4673407980f61a945fd807b023e108c24587e30d4a01fc3428b1319aa10f4080863b03f206f44ff85af235225744af9111110a41ec8ac94630bda064c2f79071007e30b40ef86eb00f24a7208fc11f00f62fda16cc07f1a010afe03f8cf0823f10cc214841d00f61f8c08f911128c5047e03f848b197606f40c9811f19ee168c44f915b05b233c208fc07f023e16a42cb8cf122d2518208fc0f7032601fc352848b197606f40058a0517e2101c8ad87b3057e469c1328385084e1c7c30982d700d6047c844443d80fe32ea219c07b084510a603d82c6884f002ca0f403f831a00fa0f8c0f703e1108e03f8e48883b01fc03d8c3b00161a9400b840180fe11ac66a43f9872e0f3203dc4890d4a01ea0afc2bb02bd052e062814a87eb18c48d2431d8cde0c721f9c00b264107f60059348807f07f401f419d80fe0672065c43b01950416570810487e305442ce43c7878e291a1f6c00b12250fa600d894087c3002c9d84025801600921eec7e1182d0f3600583f48783002c1fc43b580160fca1d3c00b07e10e9600584808737002c23e439180164b321a9d48911150d460058774869f002c849434b8016)) (q (ReplayFast.packedGroup 6 0x21943b991ef1636238c58b41a5824e08d411d869d012e06940f1864d25963f3c3d984a903ca020410c83650d12064c46d912717810866326868d2226478c90383471d6e10dc2158c8483cb29b452e836b08bd078e0f1808103ca2f045d98bd906fa06f4215827f186a11b415a41e583c602040fb847f09f9078e54984f314ea28fc5368a5d0fba07e420541a5824e08d411d8097157228ac56f840320ce093c58b418d831a08ec11a81a50c9a1a7421581e306ca13e410c81e5176612a41b441e5810210ac0fb912f112645640f281dd0bfe06441434219947e2a547d78a5c834b2be455c8a2b164a086456f418d978229b462d80810659049e0938241090a025c093824108462c846628a91010210ac1be84a918a23b1413f8a4d1fa1051e2588240824f049c04b814700aa30cc298822d0f1a10d4253801708924ca41b285d10d12338c6998bd71426285c0fc87fd0ef2198c301869926e212b4085835b110a24b444a889905a60b44225819723122674435835d101a0a04305818d1061051e0938531045a025c0a381a517ad051e3c68c33028e34cc66282198ef213120a3c025028e101c0d185ff28ae107c8c54127901208b404b849904321fc4253848700aa005c6b68435088e2a44662911306ca1744344812703f22f5c82c869b104e31e444888950c06267c13f810b231251cc1ab94d50ee2113c16885171259049e21a8c5f178627ac4f684d304fe324c44a84a910ca462479c9473024e1e54077843319ad08661168097090e09e460d82191926224c47394750945086602a8bd6812f025c11a823b155a28ec5998b63010206ec9418895043221945c7928920ce169c5c8409789a2121c2168097047612a43268fcf07f22ab45bc84d52a4d11f63b989c888bf10ac55d4097890e26e421686551f9e08b43f183f9147612a45bf8b3317322de426a81fb03823f442d7841f1c76025c5b6442d9032121c12d823504761a84254842d08fa02045bf83f908be2ddc5b08b31085609fc0858a1f0c5a547223ecaa315562a8454e847d152d13f61968c7a8623020463e8bdb062234d227cc7cb22221f94894432d8376042c8fd8893112a45644328155065a4a22279c441085629aa216ca33145a28c45178a3903f610b2278c1bb112645640aa44e3a5be2a4a188c1f70216110418844d784fe4adca7594d489a7317c539810b1785134625f8b988997121c25f44c5918a324a25fc81b173912f624388188963122461944a5983a01545a344a380aa34c2216c7dd0859124e5eb8025166512066988ce325b6331223fc1bb186a418c10a447da8ea042c474426f8d0609ba239c65917ad0c5e64b8d1711ca32f2137c5a31315078e31a8193062e493c0f141ad84de003c00d86430d1a06b40df446d916621f222fca3b155a2de459981c115a911666718d33198a32844728b208893005c223cce308d2328221ac36b06fa29621fcc36b06fa28ba19cd19f20c647ea0f1ca3f17822ecc04081bd131a4a5c0f14317999223345ed43118c824192159c54913010a1e2058c5484f314d4662425b84b62e6a0e8c1d117b107165928adf14562c5c1798b1c837f132c19b411da0c2428206bd4d1130d028e39f833c80ab01f403c84d3103e028c03e80551a3e08dc3d78a928147035c051807d00aa14d49178a8512b6207c68f89d91645035e40f807d1036121c69a40a3889a01f602a80250bae01e435286470136444c08887e32486121c03e8bd11382270c5e08bc5177a2ecc06b839929661eb41ee911f24da272447985a30622521c48f8ba707061ca42e281c480fb01f404d802522260444243924300aa1a9405194b307ba04740fb81110672490c3f189e3062e288c62a411d8eda326465f8a09141631b4143922f24da197c44a8d1912761efa051c07d004a026c889848700aa1a14a0a926b1122221408e81bf0b461a1404d80252226121c03e941524d62244442811d150a256c44988e700aa01e435288750d4e028c56f8aeb0bfe1ca4a5787d0837f326432c8b1a80fb07dc012809b2226121c02a8cdb1916318465981c120b201f44498cd911ce1ca460085a3083e09fc8ca953a8137378c012805501360acc0df81a303f2515c0a38469245e0a1c11b88910ffa2a5444291b71a4106fe159809b037e515c0a3865928a906fe159809b004a1a943e5911102da0f743ed891f07e60994a0a86a5028e51549a1922f0856224c89888e703120fe4204409b9036015469086a50566026c11b8a950c061e3204dc025298a112202ac05504f2113202ac279037e026c02a80250d2201e484b84350d42044492192950eda16644f78cdd0b5e49b443a87c31c4e2c1221ac2791bc50f560dd89d284f30f540df809b00aa00943428279086a121c234853525b648bc0e08a85222a256c0c4846c87ab009484b81bf0136015434880790d4a0f7413c86a10222490c94a876d0b320c5c19cc469029109e604d945708d200940df80550d0a1a9413c81bf00aa1a94a2f856d0f190c5e4ef92f684f3426c0c484c50f1906fe03c8bc5013601e45de84690d4a052625380168137002c02a80250d4a005c04d83d508d6247c03d83170356426c60d856d103e345203dd4c5088d015602a807b004a1a4403c86a5184e14c484b86a10222121c1ee929524861db451f89a914da07dc9369059151a) (q (ReplayFast.packedGroup 6 0x35e044814703ca051c04b808904ca11e41c186430d1a07ac06b8605050d052611d81478742051c08e80970112099423c822d00aa338c6988cc517ae07049178891112641ec47381490bae19240d583e103fa1f340e19239278105263ee826507060d943448633068a0e5c206827d26c607bc1a7411d812e28ec5bf811d029208ec11a817d155905260a4818b890e13420a4cb99023a28ec044809716f205241208489097d05265bf872908522e3c1b285ab045a4c4c599411d897a096c5cd8b7f012e02241328b790fba04745568641085e06f411a8b3303f602cc9638893031204c64739171074d047611d825a814712141204089812e05240988089047608d40518aeb14ca322c5de81f90e52325c1098c548147052404b8383011208d411d81310036028c3948487034a064408e8a3f178a2f3c5d9846901060dc47638c4d1ee504760988149012e0e0c044823b046a028c00d8487034a064408e864d031647e4a3b87290fce1c7c34e81f703764d2c89782b306ca2244449868d07ba22148bb9159037e11a48c287fd117a116c103868b072e0b3406a828f0a7e0cf43708ac7219a1cfc636821d05e906fe53a83d519b1028e0a48089046a08ec3268131003608640518ab917822f14234838081470524044823b026207dca0a81bf042a22444499159039e06449a583d524fe0d9405182b30642419c18b8cd8839f45dc4428149011208ec0988af9160a313c8dc836501462c92044c1310292025c1c181cf0416121415a8aeb194a322c5de84872076022215ac097070605241058485039e04c41688bd9178a07e415a42d1812e0e0c0a4820b090a073c09882d1090e4d2c044c08906c90b4609881f7012e0e0c0a4820b090a073c5918b05056b11a49818365090e0222105c1cf026205241058aeb190a32945328c8b056a08d45de42b583f21904217922f249e224c963836522b2062490085f1175a325a105c20b046a2ae45e08bd9178a06440de897c841750540df926b1126456415a819107aa49fc229820a856b2be459192db160906fe5158a6d0cb229d2098c149012e28ec5bf823b155a04c411a817d966607ec3948b8f04262d8a098cb7f012e0e0c0a48a3b047604c42428b3303f62db45568b9b0872190400d8b6306e205f4963900f06ca06241e981bf1f3904c65b68aad173610e45bf8b7902620e641b2905318224022159d26b1126456454a8b2503220f5493f8d1720ce3482134c1910c8210e419c420b9a3e419c68a41cf847605260e7820b02922e62105c055097d073e243820b039e09a402a84d084d311645cc41cf8416025c0e784890e5209a402a8ca1198a338c2398b2084d328ec5bc8b9916da2dfc5568b6316662e3c31d8421021625ea105c20b04d201546508cc519c634cc8dc88f711f644646498bd70ef23142134c4d10417025c1c18111039e122492187ad041601540a4c4470291082e51d8b7917322db45bf8b3316c616bc1cc810b06e23d0c8be900c839f082c24481ce84cf015422341cf839e12045eb41cf80aa073a105cb6d00aa32820e7cb7917362db459992db16fd07165cc934b164106b65b68025194101ce8f194c504ca190c2eb869d035a035c83384cf00e607149e081cf241907162eb83c121364e8c05581cf2781022632185f90d1a1b748f185d700361a74044826904ce06fc21894790396071434e9067278106fe13391e30c86175c10590d90d9e1b543f587a90c1a0a3c28281bf0d3a419c98384192129022600d80d701120acc2f841c5a09e261c19e85fb05c906fe0df85b723e50226346864301ae071462680888533025c1c1823b04ca4e4423d825927064c6c833920d2745010e1e083b50e7a104c208840f00862c020f5c097070608d48f186430bae099400d869d01ae419c26782b3233609941c193c103d64e8a143c5d704ca0e9c0fe909b03064f02140c383187e1ca49064279802200641c1815b187d079604b8265070608ec1a7931b187e4834021906703c9093e34d88ff0165079604b826507060d449c3938307e5028e04b83830476546c346871f046a1a7408892cb24861ca47bd80a30be250cc2c540a3a3c6006c7d580a303c908661d4941d21e107968f186430f0e4c1c2db90c501ad06fe34686430bae006c34e820b21b21b543d4938714220fdc19e40d78d1a190c00d80d7001e06fa0e2c5d700361a7484d85f308624e5c92d949b05ca415c74840d78d1a006c34e846501ae0cda0c6c1352569049e00881fc812f025c5a38a4b024e08ec11a8ac9174e2f9c4b58603181e419c609412780aa307204bc1270036063411a823b0d3a025c24381a5038a074451f8bb317b619348fc87e701021de43d98bc50ffa078c1b29069298a0a645de843708d23b320f1c68903264c348f28991127d071604b8127047608d40c68487034a1a740e2864d23f21f9c0c587b303c6020489583650bae1a34a628299240e05742548eb7086e0cb462a41e3a3f21ecc0dd8a9514ba1de49358891112a226483d893b133a4c341b2868d298a478c5328589086e50ac2fe85ff0c7e2034543865f27de15ac54641c589c60c44040881709f906960f68a2b15722b7c32681f70c062c6c8339307038906360938097034a079411a818d03c5079611a823b03da28ac5828af915722c9491784ad0ffa266c44a8b1d0eda) (ReplayFast.packedGroup 6 0x1ec18183051e5e3cc42f48ef68087235402187550a3e0bb47b685e91ffd01ee04f830f1de5010e021807b1de507963aa851f060e3e1c81f85e9209103c63a58196802b00540784181802a0602035c01500d5078e00a834283c3005459341dd802a1c120e9c015158d073e00a9156839b005429c41cb802a4bfa079c01501e5071600a81ca837f005439341ad802a49b20d5c0152271069600a9154832f00543704029802a00a20c7d3fb1721048600f891f002e096c235812082db096c0b681208317007c94c417d9f8a3f241828fa4805b007c016891e82f30c2c1878efc82b737d419f414981be0e6a0a3ce41239a371a098c01521ee1d8c36c873f0e0904862268ce2823b007c3b3410b8fc61f9c247401d803a03fe500807f137903ee07e833e8147028c52440ef84aa094429f82d4803b007406fc01f074900764ef801d003e247c00b847113790076254801f123e095412880130042007496740af8d864bc2054c0151c01009e64a802380fe2db200ac023002a073436892ed0c86478c34685b70885008e0858a05003e009c97686d70d92008a013c0a91356009c502801f123e1b6c00a86c90f9e1b5c3b48a0b01fe037c90b8f308153281411e92ec804f2814976823d1356281400f891f002a287497686d70d921d8c8df9217141603fc06f87f31e45008e3b191be803b08f407d4015802a28349768015039a1b5c364801b0b7602bc2c08761029a05649a888d0802b03bc4da8023003a00544df8189096601fc0c9819113f251a44ed401d934601fc4d34015804603bc0e684b3002a1b44364801d023a02a401389bb136e10ec04081dd22b2257c09093e50e5d048650c853707d9009e00e801501de047405480230dae1b6c36f86d10d9201fc4e28081004d04760778015003a056c01186d70db61b7c36886c9137e01fc78f80279c32008c07781cd09660054013951b27ca06c44f98eaf0b5a27d42d98eb08047008c00f82dd002a03ec36b86c90ec604841d2811d058a0e3a090c01f123e005436488d105d2002c13d410b80fe26fa077c10b01de08ec97640ef81de091208ec6d700460b8419f40ef81de19540e684b70dae12d401186d10d92007400d811d024249cc2c3906b0d521e143f185d310a24ef43b081310d7e099417088d0826312dc2ec81f5067d04760e684b3096e4992077c655039a005401180fb01fa007c077810b8db608bc97340efa60e0912073c5512219036e6688ccb09763332060d1e31946294a05ecbed018201fc05e40d78b2e196a060cb3d08c22cea05ec46917fd01ee1758ef10bd23c32021c30305ee3dac2f48ff2807f0154265402d9e8e369c47840259e8e441c478401f894e00fc1188043007e08dc11e801f004a00b400b8bd71a3a2c8434d81f7225e22442238ce300f634cc3fe809b06ca531424b409ba0f6221483885290bd901f60fb922b225d01ee50c8a1518f202cc461848711223494662907b0cb2328488980ef06ca2734689402d80aa009601f823d1732007c01f823716fe2ccc556826f1721007e01f823d046e010c3f8812d05ce12642928025076201f404d801f17ae338c6998b2103ee02cc3fe8891110a41ec03d83650ba21a2431a924f018241c498685ed049e00b405e86eb01ce214c47789170982021c2778ac50889007e01f80f7070e444c1b28487003e09946298c1c803f035c00f931d03f9026e02a807d807e08f45cc803f047a1344012803f070e03dc29f823d046e010c889836501b6121c3408b7f155a2ca424989bf16c651444c58b930b5203bc5c74025807e08f4021809b004a00fc07b823d046e010c1c387e30222205438f8729021601f41b28b990d022dfc556849303c22e3a085c53f13d20f748878ac71ef60cf2012c043004a00fc11b89e9021608f404d410b8d22191c01f838701ee14fc08891a707ba0ca488f81f08137026c2684025807e08f4021802500fb01f42244025807e08f40c5803f047a08dc0218387094a00943f18111102a18445b18b7906d609fca938aac804b0d9401f823d046e134401281ad038a124a06bcb390681026e04d8448818313c48974043807e030411b823d1866096c2438055198a306c6988ce317ae2c843ee81c1085e48bc0fc86412a2e102c449818900861292060c03f047a005c133825a81473ddc1e383c907663d7204bc661265d022632490d325e64e14a834073a5e64b941a0404384ca04c201fc09701120474021803f00e608ec24291f9298a1ca43d9848706ca069446d8a3f178a2f6c5d98bcf0ffa1de404181e280e700fc021811d012e0224132838300aa338c54880a303f2002c9948485090e1ca42498d331a2616b463c810b06e21de49ed835b01aa0b3416b403f80e6025c0218235011200fc24b8265222609e40fe931b050101ce08e8055007e010c04b808904ca338c6628a91164206f40bc89b91a661ff43ef824118a21de4406899722b230b43948d12807f010c3f8811d012e022413283b1053a12640e9872908520d9401285d10d1208ec6628d131522284c50b863119c607e4392871f045a124c34d81c120b22244449888522ee41ec473803f032e0d141cb80731a661ff43ef8ac5125a117420484df0182063a039ca19142a1f8c71391550b2a1c1489c877f1a49010e04b80d70112002c0a4814704ca0e0c03982990085))))) (q (q (q (ReplayFast.packedGroup 6 0x206fc0df04c624040488247061e364a131c5d71729037e2eb80bd048e0d9406f42479202024418781db9ae217a46c440df8bae0b62045d3d3011502f66ed8d93040a3a0a045c1490116007c05e408b8dee0af406f808b0006176c2eb831b002a1ca400087d5264a01ec49940bd8dee51dc15e861d20fa052413180bd16da04160828ddb079239ca082c3cb07ae373205ec08b01be0af40a482470c1e13b42eb861b00fe02f40ed87f926c902f603f82bd0c3a41f413185d70342000405e82bb0e524a4408293651ce5098e2eb890110f62c7a05ec07f0bb6175c2ee83ad017a098c1f68c91072e064c2258dca84c701fc2eb846904c62bec21b8dcc849f502430442478bae371c71e8d7d028e393c1eb820516d5076e6ed8d6f1d16364c74c8e83040a2ea20c6cd711b260f146c040df8c32183c9e98511060e0b1400f8c9e8117076c74b92bf0096000c12886190c1e4f4c288948f0dee0aec39482e1049e022c0a880ed00e9022e97d85d70bb61f54045879d0bae3a646db818d1acd022e2eb8dc71c7a051c72783d71939000e001824701161bdc170408b848e000c1f885bd0ce2199c2b08287060e1ca404580df17f5091e00183f10b7a16fc3388667048e0bb42b0800b04a219cc2eb861b0c3a540401d808b058a0e5441b801706ca205400082f7070635c49dc84d121e6064c61b408b802a022a176c00b00060fc42df85512a0a0b1417642019cf6080471e42ed85e2069a123c00b00060fc412382ed0aa23a5c0d342ed848e00041f180030502002c33886670ac2005437e8310848f000c1f885bf0ce2199c178856107a600ce39080e2802b00546c382eb1af9005617b82ed1c79000e33886670006158412885db03a6007c1f885bd0e3a2fea001c52509da09442ee861d002a091c04c907d003e08dc000824f046209bc2eb85dd0c32186c30e860f248e0f8c13083f30006390c73a8d5d0066399a001c6e700050fce7238e6d1ace39ec019c2b10289000e39c836b12e225cc86089170982000c01982db1ab2112c6a94247803e0fc42de85bf048d0fc633886190cce183c2ac855b051614421f6c02315c90bf60ab8d7d05fa35ca1f0c2d7003e4bd4029804f00860d9209bc13718e628fa1eac3e327590b5616a867c80eb187430c85dd00e90f4e37e804f044105e60bc8978878f1a742eb868d05a50f06a068d8710f628820bcc1791e460c247db42d384f20b4c87d8214877f1d141cc429b95d629945de829b19490ede76591f70a750a3635b828c80cb1a34032438d900a0e321dad32b0c71085e1db821684a7541400f406d84a601b2055c25501550e7602583f08733084c00f425784ae1eac0cb4311884e0c420f1c00b03c50db603f849917222ab45c9814316c6044c1b68c8085df1a3400d85f124c647cc8628f4700e5043e62e810f199d05ee0bd82aa834f00040c2c18505d60be472341859c7a0bbc73d417f893605141cc84410581051624d8c0c819723441938638806f1ba40d3803701962c42031c5190d1e018a0a1c2bf171d04de096884918e6372203ac075005104ce00d83d1077e06cc0bf92e88187030c6f28df7060a37ba061c0c305fa0c2c72340c39cf60c0471e406783662da45318c91191e323448481450b423e32023c0470286019c0998ea6808f04dc0234009a18220cc1ce839f00121aec16d406d818601b4014406780ce22740a140f59cb60edc6eb40f19a7a34fc33e4067913a019a055c70d01e101a62ba80f480c7018c0c280aa80c7018c034413d827a217c542893520f10e36350907f248504ce09c81331d3d04de09b838c808f3bb40a080468753069433e43a58d3e4ff21d0c54d22350e6e06f839b001632521cdc07f00162db21ccc2c715490e5e5b3807f190d0e3e23b807f08e90e3644e8eed025e3c621c3c6f7060e0b8446843838dfa43fa1bac01706bb10041ae43718dfa0d6a1b5c6e71db90d761ae8b8a86d311ac671435d88c62dfa173c2a91fa50586173816083cb0b9c0f2415b85ce056a1adc2e70a5504c6173813086a3159c48f407380e6247a012c2e70049005600a891e803f007c48f413f85ce04fa1a7c2e712b10d2e17390f684870b9c121434785ce258a1a2c2e71aa10d0e1738d9a82970b9c0a5434185ce2bfa19ec2e70f61029e17380a683a7074c48f433985ce22b219bc8f9123d0cce329891e865f0b9c7da432d85ce2282193c2e725410c9617388ca86470b9c4554321a1ce247a0f3c2e703cd09ce173827286370b9c896414f85ce053a18bc2e721010c4e17391e086230b9c1a5430785ce52e213ac2e704e90ba617394c885c30b9c93d42dd85ce4cd216ac2e720510b4e173947a85a30b9ca4542b585ce0dd2079c0f3123d0ace173930885330b9c92c428785ce4c02140c2e7256109f617390ca84f70b9c855427985ce428a13bc75d123d09be199891e84cf0c9c48f426585ce09ea12dc323123d093e197891e846f0c6c48f4231864a247a116c313123d08861738276843b0b9c1c6421985ce0e3a10ac2e705b9084e17382e084171d7c48f40ed81da247a103d0670c9a006c34e85b727de47bc83784e10cce088476c9175083a4cc4394910b072623420f8c907066e247a07bc0f7123d05860b090bc813f027c02a8b9a83d71c4c39641e58e62419c637409f99c211ac5cb407b83ca) (ReplayFast.packedGroup 6 0x186022804f0116002c001825100c23a5c0d3924b018e04bc0a8816300ea0aeca824061808a0f4c162804507a6022c1f183ef001609442ed80611cea3a0c71e8e55095e1bac3d29501007606fc15d8d591cfe1cd470686b70249018602283d301160f8c00182510c32186c30e860f2a02474401d82bb0a224c941ce800105d638d47258e0329d23694225835518ad0116045800b0006186c30e806d0e020f9404a804520fa018404c80bd02063a5c1a18001034e38e471a82bb0e520474a24844b08362c0c21f8afa817b026403080950116002c00180bd1afa00541878001264a391a05ec60f0c32011428882c500c205c410c40b585f20bdc6c6409980c2022c30e804520fa183c30c8511012a002c0018e3d02e20f02030c08b012a002c27680611cea38f4118822d04ce361c0008e7b0e720892030c08b04c2007c036861d008a41f404a83e507620184081938f000238e46e38e351a9e51242258afb157e01fc2128139042d018630e804520fa02540018061045a068471c8dc71c82391c6be94490a66081455340618cce19d40458261003e01b430e804520fa02541f283b109da19cc338800100c2099c0b78d811b0635c4078844b005e0764163814680c338e46e38e351afa512422582051545011604a808b00da0f9400583b1008a2b3c71c8dc71c8238f471a803d2a0209840d0826f000235f402ec44b040a051a022c09500da1c04045800b008a0c5c71e8e47034e0c3c0818d7c808b0254045806d07ca002c1d8800309da007c13080bd008a000411681031c72371c7208e351c8e35f410280350a66188c5a08b83123210ec439819a808b13b4045800b00da025413080bd008a0f943d983b1000609442e7824d01324e3ca0b8e391b8e34e47208e351c8e36940bb803d095e112c37380bf206222e446b8917106225541d184c30982018402e83ff0f4e17942f085270cca080c0a3409980160b3400f83b109da23440b78d811b0635c46c48d8d089600f40a3807f0406333404c816b025102662eb801f00fe33442ee932f15f6026401480b510ad051e00f814682df007c1d880bb02de37447438e671cae081401a873908960b6c5bd8b3b117210ec241416f8016007c1d88039026a0bb46eb8e6d1cb6112c0a3cb7b167610ec212819b0273002443641358dce14cc14a8622817b007c71e816b07250256045806d001613b412885dd06be02f409a8001028e505c1458185012a143409c8dcf1cea36bc73d8e77007a1b9c7ad852d188e22e209cc08b001600041af8185003e0f94001816f0896395c72d8da91cb2394c2968139093629e20b7c08b001600041af818504c2007c001816f0936399c73493f51cda14b4538416f97fe0df45374147811601b41f2800b026a000405e800506be000c2eb861b0c3a36046c182f11ae2234400a844b093604741308cd116f62ffc0c9831b15f6106c04c8974826b02f4045800500da1c040818135077a363209ac5db01561e4c6c740bd811600141af80030cea19cc338861d0cce41f405e81031b060bc46b880f10562126c0ec93251b1a0c1400f8261158102f6045861d20fa183c30c8511000a0d7c005800304a202f46c3887b026a069c08e803b073a0bd415a8adc826b002c6ac8e63056221ec30e907d003e09842508ac0817b19cc33a808b00da0f94000861d20fa0014338866705d6098405e8d811b0635c4078844b0562076455f40bd8116002c00082eb04de0984175801f06be02963ce83f280db029403680bd02060004727808b00163a0c1758261003e376c30e81351ade41f473982b103b2126c5604135814a01b474580bd02060004727808b00163a0c175826f1d321b9c6ed803d09da0944a0b8dbd1eb622e448b84c10a5a143474940a59d2e02f2036c0bd0206022c005800309da01b40a38dc71c823b3c01e891d109a04d40d3940d1b5a04b4097829d014a05446a793371b4904d600f8dc70762175c68088210f8101b605e81030002022c005825100da39d4175801f04c205bc079d36d03b60df4606406d817a022c005806d120203cc0b3812f84a2177430c860f0a22540404a40f38bae2a3c081808b0016000c07981a706e60d8c08e8c6281e7022c2eb801f04c204ba036c0bd02060004025808b04a20bac00f826f04c203cc04885e902de01b4a0b8d951eb622fc4bb836b0a5a14346e9406d8bba35140ed81351b2a01b46e182a726da30320edca4b06f62a020b7c5dd0c32183c04a81670a21040e001810281e7022c130816e812b0254079416f803e175c16c824e825f0df41bf8c06817b02f42eb836505b22e5205ec6f70116000c276824703b613b4001808b0c1e186405e86f70a2205bc0a3800b1202098c06f8091045a000439c8171044a37446ae8205147604bc0378db2848f05bc0a3800b1202364c13180df048e0242131ce3704ce0bdc000416f86be0af205ec08b02de2b3c05e8263028e0af615e80051b2502f6045816f159e000c08e800b0bae02f415e82d8863700146c182a51a9235da178c00b06910af60a3800503b505be045800b0006175c06f801f057a01fc05e8d0119ee076c2eb807f1a0200140a380dd00ae05bc54042ed9b1a39ec1028dd6857b175c5ca808b0016037c2768091048e076c0018b91050f143402b42479d16364c31186e70a66001414a8147045a)) (q (ReplayFast.packedGroup 6 0x266c9830f1d31000e0a48002800b503ca678a808007175c001923b0e0609442ed861d000a14242818015003e00243eb87cf07de098438e90f303a60294015401580061c0c2ed827b00660b1400a80ab040200bc05e8e46805f0c1403040098bae48ec33886670dca08c42af4005800a00242eb8003247609442ed85dd0c1e14241ea83ad239200dc37284d900760bc4019801f04c200bc0e9802b00021c4c38e817f025d00ce00186e5006609ea01bc003022a016400181151d2e199c30785dd0012176c00283ad0bae14241ea91c90a0648ec33881a7003e09841a880f3005738e4a2482de800b00242eb80030c3a51641f1850920fa00ac00f8261000a022c03640058bae000c91d8261003e1874284907d04a2176c002805b09b2074c6c1871d006d016e00185d724760984281805a80db38e4a248ac915f21094589405b8cce19c41a8801f01e500be11b81a1022900ae004945907c6187400185d70a1241f428185db0e0613b4128827b053a1ca415d81bf0e420b1439a806d005e0054071802a802b175c00081a709b20052017c5d71b8e393c7018d4f2892092c02d802f011e2c8c57c89b3163e21143db87b50d820a0c56f406d9c72398c2eb8305013213647364045997610bc589400980120d7c036804501d6068400085d7000648ec12885db03a609dc26c8509007606fc389812121a503ae2eb8003247601b402282510bb6074c30d861d0e26106a022c0eb00da007c7318e53024a08dc022800100fe0542092c115000503ae00181150bae000c91d806d003e002402985dd0a9608dc07b800101d6126c5408b8b19aa11a422589151cb20f340a081b103de354a075c5d7000648ec2a58009024a39ea036c00906be000c2eb923b01d601b403083051b0e152c092c79f1ced03ae001827b00120d7c019c5d70065026673183031b050186001835f0bae48ec38185db034e01b46c6854b005702ac01540098006018400483130132000c030800904f6175c723803389b2005401980008013007c0458e4f1c7238f471a8e4707960684000844b191633541c7826111fa3004212800881171b94045406180061d4c0308e390116000c04c831280c3000c0308313013202f600187530bae48ec38185db034e01b46be854b1c8a02ac3c88e4a80c31d4c030801f000602f471e8e35022a08dc0a88000817b022c00140618ea6000c030808b84620452030c49d1c79011611b800108962dfa001c4ed0006022c1d8800b008a0f8c030801f04c202f4092813b01d6390471e8e35027214cc6be82370002112c66a8c01071e109400488fc827333dc03f8b9081d713b4001808b0762002c02283e300c2098405e81250276007c0758237000204e4606807f168d04e600f82b1028a33dc0b181391cae354c296850d1cb1058e73a8d590a5a143473b4145893651046ac40eb89da051403f849b1cea361c29983d901d505163a98cf7181a0ac40a28d89050e35720a2c52d0a66362c2868d3c8277007c7318e391cce394c09c8001046e360c2998cf7182601fc1bc80ea8273007c2258cd518020e3c1b3883f11f9049603081390002068404580450c3618741f18125083609846208e9503d602f4030813900020684723808b008a39b40058e7b09360f8c092861b0c3a106c130801f0e3a2f8c15c8db71ace0d341588be08273022c02283e3024a0fec05e806107de002c1d88251027604e47318e731cda394c3d2844b073e00ec46c8e71117645ea09dce3d1c6a112c00488fd071d04e6045804507c6002c092806104c2013c2768251027639ec13782cd0c36187420d86750ce2177401d871321c6034c0c081388277013c128849b028a396c13782cd0c36187420d86750ce2177401d87131cba438c39d80d3030204ea0a2c49b003e0542092c0bd0116018400f804507c6002c0a28001024a09bc73d8e471cda396c24d8151889633520a2c0bd01160184130801f008a0f8c00581a11cf6391c7368e5b093635b41e78e14824b0944001808b008a0fbc1f1806104c202f46b681248277354c6d482b1169904e673a8d871ab239fc6d7803901760ac42558d65065504961668951003e00ec090850d024a360c71c8e671ce6394c7048e71017612bc37587a50e76311445f84aa824b002c0928145027204ec6bb41459c6a53a4225843d16dd04ee24d81391c0e3844709844b0a5e333209cc2a50289049671e8e7f0f3239da090c00b025e048471e8d871c1a35640928e7e825f360c71c8e091aaa39c4092c0bb054e368a090c01f024a04846c041258896049403f849b29d22dba092cbff195653a41fe82b11a95048671a8d531c0e397409d849b07bd02f604580610512098400f804507c6002c00184ed04a2186c30e8231045a099c0008121083602f473d8e6d1cb6363470a844b07fa32bc5f98057055214346b341218c32183c3898dbb278a0cec1c940bd803e186c30e841b017a39d47318e551b0e383437380bb0a660ff456680bf80fe32d205ec61b0c3a106c05e8103026a360405f8d768207395c70880bf8896092205ecd83026a399a030c08b008a0f8c1f7806101331bdc188409580da361c6c683051af901b603681d71c7901b6181830f1c8d0186045800b00c200540008045009e176c2eb85dd0dee02ac1108729036201b411d812080db19cc5fd822f2831) (q (ReplayFast.packedGroup 6 0x290496587b300261a8401c807f007a19ac339880502220cc40d582ad037200d402b926b1f720b6202bc07117a100f601c807f179a01fc3268a4125961ecc01e8d1b11b62c2201ec1f700fe1f8c01e912f112a3ee449d8c63279a33e201ecadd14462c2a01ccaad0c9a290401c86ab0cd62ccc3f181bb17220aac5b1818f036d00e62e1864d14824b2c3d98bdf06da2cbc5e88b2d01262f5201bc64d1482272496580130fc6193400d86a102e2478c355823d02b2059411986670cd219ac3369243006e4c6423780af0fae1ca40ae80ab043a034c19f9161033e0784246403782e21934355866b2486059411e82392596004c00d81af0e1a260c35f8405067e0b740bc874b0356067408b4035963e2c245838093161500ce3a5873f0c7100be5b6802318aa323c5318603176d00ae111823e804f1a8411183b5257a1bdc0ee401590de3acc3c78eb48017002c0948bff18ba33346558ccf021e135a005c0051f96005405b800b0b4e3fd4225900c802b29a4521827f1101004e00d825104aa005483389c9067e18e40b28012802b0954128864d0036005407786390043039c4e440158c9a006c00a80fe8027095412880130042272407d4015803a1b6412a825100421b4c36587e3003e469c098885103c60cfc1c4833c80170c545c140098012202410640099012002400584e280130024515400b882e08d420b800b0c9a28ec5328a3f002a478ca6287cb0b1229b48cd8c93097203042638893260e2a1c4918a8d0c7e13d200aca3b0c9a2a3c2e88635002a4c1c8338a8d150e13745628c2514d9005651d8a8f03261a2400f94f500f9002e0058417046a28fa005c2110012007c120801b0c9a002c51d930708e20fac08e940d0029002e10880090482006c00f8a3b151a11c40058a8720ce0474a0694f5002b2614545400b8eee28ec0fb81bb0b264a7c52e40098476105a000c5d700020d9474b85d70006430c00080090cce19c42b08d1b001600540b885c6802b00542eb80032186000400482c50ce2199c2b08d1b001616ec1c940158bae000c8618001001219c433385611a36002c30c85cd0b8a056401b85868017015c6c48d8d0a5a362a004c26700060d2c35f400180120004005830704cd0026000826709520024333860f0d560dd2004c4a90002099c0b88b548003175c2ee8009002a00242eb8003218619c43338035004e0f9448080010ac2037c00f802b1b1237447338205217d00ae0a1941109760c52000c0350bae000c8618009004e0f94480802b04a2012c11882f90002158c063802f062e00ca017c0c70ac608c402582510d8a09f40b08074804f00d401585d70006430c0138231005e0b8448086c505f22d0c00040278bae000c8618035004e4584004402781be240400f8105004d00d6004800b04b900ae00485d70006430c0159161012100be19682308057175c2ee8015809e0f8c0da4009805639b472d80090736096c07a83b905023a62004c02b1cb639b42eb800321863a1c33886671d2e158430d861d1cf600540008563083638541fe800905da50b45b840098ac63854736822d0bae000c8618e87095e0a0400486eb0f4a0ff415982d11d2a36dc383835500be0a3439a8bf8802b39ec72d8e6d0bae000c8618e870ce2199c2b080150896007c24e80da805719c433385d70006430c74b856100560adc2b18001005e005401a80bb00721ce473a8e571cce112c1d982db13960e3a01cc01f0a6604e201ac5d70006430c01c402f8736096c13991f505f60632015c5d70bba00ac027802f001606d2017c6710cce175c00190c31d2e158401a822d000200bc01ccd891b0e360422593dc805f08b4000861b0c3a106c33886670bae000c8618561005e39d40818e66805f00e4299802e806f0b1461c40358c36187420d86710cce175c00190c31d2e158401b805b00c20ff401a830f1cea14cc65f40358bae000c8618d89197e12ec65e402f803e0c54074885912ee0daa015c6710cce175c00190c31d2e15840368391058600ac3808839068a43241d88001005e362473a8dd11cae399c01a805c805f007c30d861d083600f4299802f1cc63954706808707fa02fa017c61b0c3a106c0458dcd1ca60814017408b810e01fc1028cb51b860ff46e5408796822e0c2128b72807b007c2eb8d831b0e35c46c0803d0896036c03f814680db19c433385d70006430c74b85610cea19cca1c806d045a096c00080871b12360c6c38d711b0203c422581d911d9021e74b86710cce175c00190c30ac201b412d802b0f6608b4000861b0c3a106c04580871ba235740ec8e66810f08b4000801f0a6604d416285d7011e2d045c18b73010e10946aa408f80fe1dac0c98cb5224e300a045c667003e50e433885d70006430c2b0808b07da09840478533154e01fc584408f9cea395c6ae8e111cce112c1548abe81171c041d8947680db01b4005830680db50e430d861d083619d433986710cce00dc02d806107fa01b443d830f1ae20764078406d8bae000c8618aa115e61df40708d8880c3360c1878e6280b739541878d80806f38341878d768067053c03a402b8cce175c00190c30ce2158406f801f045a00ac000402f88962df2015c5d70006430c017807f19ee340466a83c3005500be2eb800321862e54a088b7f005724042258e56802b02d473d82fb1b0d) (ReplayFast.packedGroup 6 0x175c326801b0d3a008c01480a9032e022438e92bd0b8e07240f481a9000d00a63668023045e06543e587c30f8e478c2eb864d0d3a1fd4014885d044e1cbc19a84eb075a0a3c2484029845e07242484023832a006411f8023032a1f0c01487cb003a1f1c8f185d70c9a1a740158761032e0e8410d92bc80571a342eb869d043e1d0a014c741100d008e03f819505221f2c64a846900322a040fc802320ce26842f180278e523032011c023032a1f0c403874700fe1f2c64a8291003211a4540801b19e2020c013810b00c9009e08c8ed4804701fc0ca82910f9632542348019150200743e187c723c6006c011802719e2171c041851b039e065c0328ed50f1e1c3476b40278f861f2c346864d00361a7483383f701a20cfc39483288047065400c823f0d1a175c34e924080433b844a540198f861f2c8f1868d0bae193400d869d0472147452085bb02e2059c0f890c525e639bca3c898711a227544a940138cee19ac22b8ca6800f0f4400394671f02426c00c81832959000e00080030fda004c08e9067279d004e009801b095200b2009c00300261a3c11e861b003e006c35082d30952203c46890550195004e001801f047a50343f48001003608ec25488d1042a0c941e389890025000e11e84a90042006c00186c500461b1c00f80010d4218e446881a7090e08ec38083270e060c8c1d7940d2336004c347811120a9008e5fc801e80431bc4001400b9dce3bac1758ee48007007c00d86a1000612a411e8487047600b400582b3102223440d380cb281a1a3c82a400b8002006c40a83470cd6200c08888d10196503419183af0016004e98e825e8017190c8f1854b0be9000e87f835b100a2052000c003095219343f1800300520e4c16280130002002c921877f25961e040d5930700361a840d781ad04ae51dc39483dd21d2009c010862b09b6008c0038189036608bc015807f05260a5c5c8807f0b424c3c5ca402b8056016451a402b800e062402c8b81170618242d3930e8047008c033822f005d009e3f1864d002600a400183930016490c00081af260e4b2c3bf8781035651dc12b82c500360e94010c223005607a4017800781463dda000c64d002600a400183930016490c23780af16aa4b2c3f1801b0d42008411780010446001c333868f0d1a016c315870d0fae0e2c8448261139e0cfa010c3930592123411f91c9039251947ef400b9006201405440018c9a000c24592cb00261f8c00d86a12486088c10f80af08de49e4000944328ee02ac01d83a728e20cfa003c02900061ca41c9400380524b2c009801b0d4200dc01080030cce19ac347868d2486001c3e287c9035a00f48b080330e36057c468804b281a2d6c07e8261004e08bc24594a1007201fc354800a807323445ad8a4f02f6135479c4033852e2a02003c0030cd6490c01092cb0036001c0198275270a0ccc007878a806719343f1800727a6000c010866b24861c3433380370052006c350803311a24224024803900fe2a04023c6a9008d016603f82a118d233dc3018a8080730084001866b24861a3400d80330052001c01b92cb149e00e2024c57f019a1af201ccb6d11a245843c588a511a500ce00382bb0e52000c346868f0052001c02580fd114a4b2c8b0801b006e009c117800511a6008c5b683ed191a298c6478b371921009e24682ff047d001e01080030cd6490c00d803c80070084326801b0d56000c00392450c72031c013803300d207d2019c0270042006c0038639248a000c32686ab0a8607d2013c0210036001c31c9245018e490c40282e4800f4b2c38080030c9a1aac010802900261f8c00d86a1000e1c7c39481dd034a009c468804b20aa00cc2e385430cfa087c18e81fe80674c1c07e40278e3615d40fa4007800e4b2c38080130c9a1aac01087e300360ca413a83370d9e0774428871b10b641ba003d2cb00261c043e2801b0c9a00a401b80210d56000c1f78007032e1c3401386a1257a531c11f40078d9a20141c681dd043e2cfc05588d1009608fc0e681f28007008496580130036176c1f386f3000e02aca3b8033034e09840018c38804311f401c864d004100e600d803900ba012402c864d00b61aac01b802900261a8402f85c70a8207d4921806b257a088c088823f140e070c0f481fc80bf004c350906703960344067924280bb0164326805b00721f8c378803700524b2c009801b0d4201744018805034a072c0548713257a0ca499681b90446067c5c3823f2392017c6068a8106fa01840368b2b170a2e04042813c80db0afc0428ead040a3a7a030cec705ce403a02fc07f26da0a5c5a3807f00be10945bc405f9d8a02140a1405da23e02e4921405b8cd611549214059a596004c1f3870d04e1015e17e815706060c246f24037803e00dc01cc6f1026100de00f8013027e122401492cb00361a8401688d1034e032c3808253281a052c064871f0d1e0ea2014c037047a00a201bc64d1482272401b92cb00361a8434691e30f96147411c80390b7604441f482ef11a2490c039874b06a500a61198028807b00cc1da40398c9a00d60b386aa8053193452089c9006e4b2c00987e3003600d411c85bb0d5619a4335866d27aa490c3c0877f035606cc24683b522c200e4468804b065a03b401481c5030d00e61da836f00b24d440b985830c4e05d201ac2390c9a)))) (q (q (ReplayFast.packedGroup 6 0x7fc02d80470011016e0f3803105a90166307833880af24ac19740558d1e4c1c2d985190c864922016c1490059002e0a4800a80a3052402b40498292030a021c149008501060a4807a807f05240ad403d829207c201dc14911a100e60a49244806f052416b4033829218e2018c1490129005e0a48017006200cc5bf4031829200dc00b801f08d6119c5b68b99168e00fc5bc803909122ccc5b184d5245e0b3c1b08893112a2a14473918912b651d41ab83590062041c089876d22262e4c9218b950cee279494540398292005c00f846b09a100de0a48017003e11ac2338b99007e2de45b6816d09a212248898b33172a1ca40fd81c1038e2e3a019c01f00aa0da2018c09f003d009e48a820f004d00ae33f8bf117f6046c3f1924301ca00841c280250f961f143e49463035a18bc15580d70d5d009608d80e5004219fc5fd87e3004a21d48d682c6804b046c5fd867f0b5219e40a1402181ca01e4171401b8292005a00cc019045100260048a94802b007c01580a7002a006c0108025006212a416b402580561a3400f80a70c8608f400d84a900490086015823b047a007c19180212819009601292e5248900ae11d81b3005600cc01b8015003e09940078a29073100de00a801f04ca003c170831306ca006c183801f077e01ea019c015003e00ac13282e1003600cc347830707c2234451483828067007c08e8386805712a400a801f003600cc01b8033023a419c01580e70c9a497a019c02b047a007c00d80250c72003c5148212805708ec0d98235047a007c00d8033004a4914015800d00820134a06868f2382419c9a9803923fa4ad414d8697016d00e600f823d00364914a06868f004a00440078639018608d434e834100721d340ff867c8073006c922818b0c7100ce00a801f003604740198551006f00c416b4033823a419c347823b047a007c00d91fd00660b5c1a781e50e561c4c1654033803e00c63a290fe802b1bdc37886c70d8a1b0c001823d003e006c37a86f323360d9411a823b036600c406a8323281a419c8e0834f0f0600cc8fc872507560eec5b68aeb032600e401b80148073002453340378d12064c03e403386ca000c11e81d103da138c40c912b11ba1fcc0998ca48063006c2549244805f0b4c00f402d805a3b8c18c830f1e0500b678e8f488017002c79f82f71e8900ae9d4817d06160c0480d40299a0a04b45c580790489008e03c88750541007600082c1003a478c0118d00803b0004160801d004616cc2db870b1a01007664a82ab003a340400082c11716464c49f81990b1200a4150802b28962a02015c5c10b8633dc8e28cf0805333541ed85e6803b00041608029045e00041608cd5192a0a8496d8cbb00520a8411c8a8100560074155402b8bae190c0148e6509b61fbc150823915022e2c0fb858902224de200ecb8b0b660072014c0290fe232545c58b130322190421c802b09160a84a8c802d134216cc155402d887219040c8951904d2268408680ac80573254589801b1976414c1c08cd480533254013c11f1715008e3198c950f722e2c75f8cd4803319fc003c00700fe006454081950c9a2904011802704720a4411982e3037634040c9851d0cce170c67b869d0f121cdc014802f00ee00cc06a80e102e6101401584b9247617b454d893f150a47ec016883d289e0abc7b2402d8c9a170c01980d501c205cc2028a4123f21c8c6b6802c80571acc018802a806707dc31a819320e2263c44384b912861acc9868625238d00be0dd81f70c6a064c03f81df10ee0aac6348a851bd900b60dd819300fe05cc10e802b097248ec9628a9b1e6a3d940588eb4805706ec03f802b289e00bc0168a9b1fd60aa476d402f91ba3c1c1548ea4805b14cc297904d1fda3b7c13382a31f8d00ae7ac8f570a5e3bba014c1bb03ee1a6c31a84ed0ba2041c0a98ddf23f617ac4488893112a136c272809b125224ec095865f101615cc1154027803647bc837814d02b2232460288d0804701fc0ca864d00322a045208cf7000e340400d8cf10c6212ec01182390b7608cc14886ab05c6064c2f6866903ee06ec49f8949131e2a1435a80d501c247ec0aa810700ee160c0b9858509ce1afc190402380fe001c68081950c9a00645408a4119ee036415590f909ba24e449183f4803301fc0038d01032a193400c82910326009c678802319ee4c1c155829f18d1009e06c807f000e340400c8291032604b40ca906719ee169c01582ab004e1ecc014879d2a2231a2013c2ab0a261a2403f8027005a05540de91f9197500b606e85a710f221f449788650a7a1e74988402780fe0204013402b832a081c11f401981b208bc03f80188053037431a80968047037459b879d076d001e34681950c9a001c8a491e30036008c28e8a4102e2059c86281f080470654326868d000e45348a4805123c6008c98391e6804701fc0ca800700460b8c117829115021a343269149229a06248f184b90b12193415580290a06050a014c07f0c7e020c26e84f70ff2249c3f386b5197606f46164023842208fc046849480330a8400c801d863e33da00cc1f7032a193403f9067260e33c415582f318d1001e03f8cd500fe06543e58c950d1a193400d8019150211a400393ef260e33c4186829108a203e40418ea101ba33da003c07f032a1f2c64a8019003a1f0c3e391e30d1a) (ReplayFast.packedGroup 5 0x2a02017c003055500b600182a08057000c682402980063402013c00319ed00960018c688023004483740238b761a3c28c910d0c26160c083814d23f6156c3768890802300440a993f08023192c270809d0a22014c02684c9099a1484334925310864cc400880388037000c16040058006006c5c580030036004c0058233150216b40008d070c7a008c0fc800518d208bc589829f01060aac01293070b66184c0318ec900de3e3a012c0030106268467b80dd166e4c44680886110c62214491820927c213ea00dc8210035008e00f807f16fd00860018b12803f000c66a401b80fe005c5cd807f00022e6200bc6a50015004e149800319e1003600186430d1a08fc05089610019003e0018044800f000c003400d8c861a348f1803502e200f2005c00317f6000c005835d0035002e00180250016003c105800d0006005c004811b00f21232006c003002e002433f8bf10056046c40881a5140e1c7400685a9057d003e00780030202005c014400f8006005c004867f001603dc00780130f96007c2c485bf005600344088ca7140e49348618126803f000c00580f7093e00aa009c003004e006a007c003001603dc009802a8017000c470800b002e168c682400b802e002c00740178006105200ac0030785004601f8404801f0024006c003058e008c08d400b800619fc0058003001a05a44708bfb0cfe281c142811b0b4600849898cd4801b000c5fd801b0346009a005c811005500265c58003802e08f400b80090006002c2548032801700240058003003e5034254803880171a7400480030d1e12a400f804905a50026001811d0012005c34e868f0952007c028802f006d002600b811d000615442ab801f002a08ec8fe91e304b20c8ca1140038952002400f86f70442003c00b8235001a09eca80800b07321b3439793e502460efc00180112a0a016a005c017006200b4004801f0dfa04c4110800f001a0dc408e8253046a2b6409184a9001500c60048253095200ea016c01f0012541400b801f001209ec1978365005a12a413d803b07a60ba4021402d8012007c13d8017065e08ec41b84a906ca007c13d802d003e1c049c88221001e0e6401d402d808200ec027931d04421b141cc4009802e00b400f869d002a09b4193940d018a1a3c004805901cd0026001801f005a0b14a06801504da012c02b9067053208d40ea878900121d6c09b83771e9500b61628003003e00c400b8015005a419c1358055046a51f4005c83700120ddc09b800a8007000c00b4031823a005c016c01f007609e4018869d05a61aa411a82432a020aec02e8047005a297202ec0cd09d1016e01d82790d3a)) (q (ReplayFast.packedGroup 3 0xb4001807f0012006411c80210376004c00e800d0052007c011802f1f4e0092000c0090032192c5208009003208cc00480190472000c03f8027005a0084000802f11860092000c00300fe002400c8001003a0034008400980360024016800300fe0094301800e80370024016800300fe0094009896b0042007c3018109004e4c7c017400fa0ce009a004c00300fe1884117800300fe00840de83fb0002006c0078005003e07e483380270f7a24cc34693ef005e215401240038016002441080030035004628e85c320ce192c00840038002000a00cc29700610036346851d0019000e0018018803b000c00e40318006) (q (ReplayFast.packedGroup 1 0x64001807f003a003c11c800c801f000c03f8001001e009c002802d0012006400a801104720082008c07f005217b449f8a850166007a007c001000a) (ReplayFast.packedGroup 0 0x601fc00b802b000e002c00080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h80 h87 h92 h93 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3125 45),Z7599,(R u1 Z3 1)⟩,⟨Z676,(R (R Z4582 u62 62) u126 126),Z676,Z676⟩,⟨Z1368,(R (R (R Z5371 u62 62) u93 93) u126 126),Z1368,Z1368⟩,⟨(R u43 Z2214 43),Z6352,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z942,(R (R Z4866 u62 62) u126 126),Z942,Z942⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),Z5588,(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u45 Z2330 45),Z6592,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3602,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,(R Z5006 u93 93),Z1108,Z1108⟩,⟨(R u116 Z1873 116),(R (R Z5777 u62 62) u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u113 Z2557 113),Z6942,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3845,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1222,(R Z5148 u78 78),Z1222,Z1222⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨Z2830,(R Z7251 u92 92),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z3282 56) 64),Z7683,(R u65 Z29 65)⟩,⟨(R u80 Z755 80),(R Z4733 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1416,(R (R Z5417 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2236 107),Z6406,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z184,Z3493,Z184,Z184⟩,⟨Z991,(R Z4909 u78 78),Z991,Z991⟩,⟨(R u64 Z1643 64),(R (R Z5645 u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6722,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3653,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1131,(R (R Z5049 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R (R Z5837 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u116 Z2664 116),(R Z6992 u92 92),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z485,(R (R Z3966 u62 62) u126 126),Z485,Z485⟩,⟨Z1278,Z5199,Z1278,Z1278⟩,⟨Z2062,Z6118,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7428,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,Z7779,(R u65 Z62 65)⟩,⟨(R u80 (R Z825 u78 78) 80),(R Z4785 u87 87),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1433,Z5482,Z1433,Z1433⟩,⟨(R u43 Z2252 43),Z6466,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3527,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u116 Z1025 116),Z4942,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1754,(R (R Z5691 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,Z3708,Z372,Z372⟩,⟨Z1147,(R Z5080 u78 78),Z1147,Z1147⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u113 Z2712 113),Z7098,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4246 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1315,(R (R Z5256 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2090,Z6174,Z2090,Z2090⟩,⟨(R Z2972 u62 62),Z7457,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z907,Z4826,Z907,Z907⟩,⟨Z1520,(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),Z1520,Z1520⟩,⟨(R u45 Z2310 45),Z6526,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z267,Z3569,Z267,Z267⟩,⟨(R Z1091 u87 87),Z4979,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5744 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6872,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z391,Z3761,Z391,Z391⟩,⟨Z1202,(R (R Z5112 u78 78) u87 87),Z1202,Z1202⟩,⟨Z1994,Z6006,Z1994,Z1994⟩,⟨(R (R Z2781 u120 120) u126 126),Z7193,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4463 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1340,(R Z5330 u87 87),Z1340,Z1340⟩,⟨Z2170,Z6298,Z2170,Z2170⟩,⟨(R u107 Z3028 107),Z7532,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,(R Z7633 u92 92),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R (R Z4642 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1383 u31 31),Z5377,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2223 43),(R Z6362 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z162,Z3455,Z162,Z162⟩,⟨Z959,Z4876,Z959,Z959⟩,⟨(R u95 Z1608 95),(R Z5599 u93 93),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 Z2336 45),Z6642,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z306,Z3615,Z306,Z306⟩,⟨Z1112,Z5013,Z1112,Z1112⟩,⟨(R u116 Z1879 116),(R (R Z5788 u62 62) u126 126),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u49 Z2590 49),Z6959,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1244,(R Z5152 u78 78),Z1244,Z1244⟩,⟨Z2049,Z6074,Z2049,Z2049⟩,⟨(R (R Z2837 u87 87) u120 120),Z7262,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7695 u92 92),(R u65 Z34 65)⟩,⟨(R u95 Z767 95),Z4743,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1420,(R Z5423 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z188,Z3500,Z188,Z188⟩,⟨Z997,(R Z4915 u78 78),Z997,Z997⟩,⟨(R u95 (R u80 Z1659 80) 95),(R (R Z5652 u62 62) u126 126),(R u95 (R u80 Z1659 80) 95),(R u95 (R u80 Z1659 80) 95)⟩,⟨(R u80 Z2476 80),Z6739,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z351 u87 87),Z3663,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1135,(R Z5061 u78 78),Z1135,Z1135⟩,⟨Z1950,(R (R Z5852 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u116 Z2674 116),Z7005,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z500,(R (R Z4042 u62 62) u126 126),Z500,Z500⟩,⟨(R Z1302 u93 93),Z5207,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u56 Z2066 56),Z6126,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2924 113),Z7435,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z7792,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1439,Z5496,Z1439,Z1439⟩,⟨(R u107 Z2272 107),Z6480,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3545,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u116 Z1034 116),(R (R Z4950 u62 62) u126 126),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1770,(R (R Z5707 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6823,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3715,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1154,(R (R Z5088 u78 78) u87 87),Z1154,Z1154⟩,⟨Z1981,Z5972,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7114,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4308 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1319,Z5270,Z1319,Z1319⟩,⟨(R Z2099 u120 120),Z6188,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2987,Z7484,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3403,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,Z4839,Z922,Z922⟩,⟨Z1525,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1525,Z1525⟩,⟨(R u109 Z2315 109),(R Z6546 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z272,Z3578,Z272,Z272⟩,⟨Z1096,Z4988,Z1096,Z1096⟩,⟨(R u107 Z1828 107),Z5753,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z6891 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3767,Z395,Z395⟩,⟨Z1207,(R Z5117 u78 78),Z1207,Z1207⟩,⟨Z2006,Z6016,Z2006,Z2006⟩,⟨(R Z2785 u126 126),Z7206,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z592 80),Z4512,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1350,(R Z5339 u87 87),Z1350,Z1350⟩,⟨Z2175,Z6306,Z2175,Z2175⟩,⟨(R u107 Z3037 107),Z7537,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u95 Z3252 95),(R Z7646 u92 92),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4688 u62 62) u126 126),Z724,Z724⟩,⟨(R u95 Z1398 95),Z5391,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2227 107),Z6374,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z166,Z3462,Z166,Z166⟩,⟨Z971,(R (R Z4896 u62 62) u126 126),Z971,Z971⟩,⟨(R u95 (R Z1621 u93 93) 95),Z5611,(R u95 (R Z1621 u93 93) 95),(R u95 (R Z1621 u93 93) 95)⟩,⟨(R u109 Z2360 109),Z6664,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z318,Z3619,Z318,Z318⟩,⟨Z1119,Z5018,Z1119,Z1119⟩,⟨Z1885,(R (R Z5805 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6969,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5170 u62 62) u78 78) u126 126),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2053,Z6092,Z2053,Z2053⟩,⟨(R u56 Z2843 56),(R Z7401 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,Z7703,(R u1 Z38 1)⟩,⟨(R u80 Z811 80),(R Z4756 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1424,(R (R Z5441 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u43 Z2244 43),Z6440,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z192,Z3510,Z192,Z192⟩,⟨Z1006,(R Z4926 u93 93),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5657 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2492 49),Z6758,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z356,Z3675,Z356,Z356⟩,⟨Z1139,(R Z5070 u78 78),Z1139,Z1139⟩,⟨Z1959,(R (R Z5866 u62 62) u126 126),Z1959,Z1959⟩,⟨(R (R u116 Z2679 116) u120 120),Z7032,(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4114 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R (R Z5220 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2076,Z6136,Z2076,Z2076⟩,⟨Z2942,(R Z7444 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4802 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1483,(R (R Z5508 u62 62) u126 126),Z1483,Z1483⟩,⟨(R u107 Z2276 107),Z6488,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1056,Z4958,Z1056,Z1056⟩,⟨Z1775,(R Z5711 u93 93),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z6849,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z383,Z3724,Z383,Z383⟩,⟨Z1161,(R Z5094 u78 78),Z1161,Z1161⟩,⟨Z1985,Z5984,Z1985,Z1985⟩,⟨Z2731,Z7139,Z2731,Z2731⟩⟩,⟨⟨Z559,(R Z4382 u87 87),Z559,Z559⟩,⟨Z1323,(R (R Z5290 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6206,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2994 u126 126),(R Z7502 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z927,(R Z4851 u93 93),Z927,Z927⟩,⟨Z1536,(R Z5569 u87 87),Z1536,Z1536⟩,⟨(R u109 Z2322 109),(R Z6558 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3585,Z283,Z283⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨Z1850,(R (R Z5759 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6904,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u80 Z399 80),Z3810,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u56 Z1211 56),(R Z5129 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2021,Z6034,Z2021,Z2021⟩,⟨(R u56 Z2791 56),(R Z7228 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 Z609 80),(R (R (R Z4548 u62 62) u93 93) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1354 u92 92),(R (R Z5350 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2201,Z6316,Z2201,Z2201⟩,⟨Z3052,Z7569,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3270 64),Z7657,(R u65 Z25 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4704 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1404 95),Z5402,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2232 107),Z6392,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z176,Z3467,Z176,Z176⟩,⟨Z986,(R Z4905 u78 78),Z986,Z986⟩,⟨Z1625,(R (R Z5630 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6694,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z323,Z3637,Z323,Z323⟩,⟨Z1126,Z5030,Z1126,Z1126⟩,⟨(R u109 Z1918 109),(R (R Z5821 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6976,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1255,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1255,Z1255⟩,⟨Z2058,Z6110,Z2058,Z2058⟩,⟨(R u56 Z2850 56),Z7414,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R Z7738 u92 92),(R u1 Z42 1)⟩,⟨(R u80 Z821 80),(R Z4765 u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1429,(R (R (R Z5462 u62 62) u93 93) u126 126),Z1429,Z1429⟩,⟨(R u43 Z2248 43),(R Z6454 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3521,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1018,(R (R Z4935 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1731,Z5669,Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z6784,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z363,Z3683,Z363,Z363⟩,⟨Z1143,(R Z5076 u78 78),Z1143,Z1143⟩,⟨Z1965,Z5907,Z1965,Z1965⟩,⟨(R u49 Z2688 49),Z7083,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,(R Z4143 u78 78),Z512,Z512⟩,⟨Z1311,Z5242,Z1311,Z1311⟩,⟨Z2082,Z6158,Z2082,Z2082⟩,⟨Z2962,(R Z7450 u92 92),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z4821 u87 87),Z883,Z883⟩,⟨(R Z1489 u31 31),(R Z5522 u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2300 45),Z6510,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z258,Z3559,Z258,Z258⟩,⟨Z1065,(R Z4966 u87 87),Z1065,Z1065⟩,⟨Z1782,(R (R (R Z5723 u62 62) u93 93) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3756,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1170 u31 31),(R (R Z5106 u78 78) u87 87),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1990,Z5994,Z1990,Z1990⟩,⟨(R u56 Z2750 56),Z7160,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨Z1327,(R (R Z5310 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6222,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2998 u126 126),(R Z7512 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z146,Z3433,Z146,Z146⟩,⟨Z933,Z4860,Z933,Z933⟩,⟨(R Z1545 u62 62),(R (R (R Z5579 u62 62) u87 87) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2326 109),Z6580,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z292,Z3593,Z292,Z292⟩,⟨Z1104,(R (R Z5000 u62 62) u126 126),Z1104,Z1104⟩,⟨(R Z1862 u52 52),Z5768,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2553 113),Z6933,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨Z1218,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z2032,Z6050,Z2032,Z2032⟩,⟨(R u56 Z2796 56),Z7239,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4568,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1359 u92 92),Z5357,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2205,Z6336,Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u128 128),Z7576,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3143 109),Z7601,(R u1 Z4 1)⟩,⟨Z677,(R (R Z4583 u62 62) u126 126),Z677,Z677⟩,⟨Z1369,Z5374,Z1369,Z1369⟩,⟨(R u43 Z2216 43),Z6354,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z159,Z3451,Z159,Z159⟩,⟨Z954,Z4868,Z954,Z954⟩,⟨(R (R Z1571 u78 78) u126 126),Z5595,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2331 45),Z6594,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3603,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1109,(R Z5009 u93 93),Z1109,Z1109⟩,⟨(R u116 Z1875 116),Z5780,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u113 Z2558 113),Z6947,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1238,(R Z5149 u78 78),Z1238,Z1238⟩,⟨Z2044,(R Z6062 u92 92),Z2044,Z2044⟩,⟨(R Z2834 u120 120),(R Z7255 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3283 64),(R Z7688 u92 92),(R u65 Z30 65)⟩,⟨(R u95 (R u80 Z756 80) 95),Z4736,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1417,(R Z5419 u87 87),Z1417,Z1417⟩,⟨(R u107 Z2237 107),(R Z6410 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z185,Z3495,Z185,Z185⟩,⟨Z992,(R (R Z4910 u78 78) u93 93),Z992,Z992⟩,⟨(R (R Z1646 u16 16) u31 31),Z5646,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6725,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z348,Z3654,Z348,Z348⟩,⟨Z1132,(R (R Z5054 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1939,(R (R Z5841 u62 62) u126 126),Z1939,Z1939⟩,⟨(R u116 Z2668 116),(R Z6997 u92 92),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z489,(R Z3980 u78 78),Z489,Z489⟩,⟨Z1279,Z5201,Z1279,Z1279⟩,⟨(R u56 Z2063 56),Z6120,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2893,Z7430,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,Z7783,(R u65 Z63 65)⟩,⟨(R u80 (R Z826 u78 78) 80),Z4789,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1434,(R (R Z5486 u62 62) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2269 107),Z6468,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1027,Z4944,Z1027,Z1027⟩,⟨Z1755,(R (R Z5696 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3710,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1149,(R Z5082 u78 78),Z1149,Z1149⟩,⟨Z1973,Z5960,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z7107,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4248 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1316,(R Z5263 u93 93),Z1316,Z1316⟩,⟨Z2093,Z6178,Z2093,Z2093⟩,⟨Z2975,Z7458,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,Z4828,Z908,Z908⟩,⟨Z1521,(R Z5545 u87 87),Z1521,Z1521⟩,⟨(R u45 Z2311 45),(R Z6534 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z268,Z3572,Z268,Z268⟩,⟨(R Z1093 u93 93),(R Z4980 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z1818 107),(R (R (R Z5745 u62 62) u93 93) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6887,Z2522,Z2522⟩⟩,⟨⟨Z392,Z3763,Z392,Z392⟩,⟨Z1204,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1204,Z1204⟩,⟨Z1995,Z6007,Z1995,Z1995⟩,⟨(R (R Z2782 u120 120) u126 126),Z7196,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z589,(R (R Z4464 u62 62) u126 126),Z589,Z589⟩,⟨Z1341,(R Z5333 u87 87),Z1341,Z1341⟩,⟨Z2172,Z6300,Z2172,Z2172⟩,⟨(R u107 Z3031 107),Z7533,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3212 64),Z7634,(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R Z4644 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1385 u31 31),Z5379,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2224 43),(R Z6364 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z163,Z3456,Z163,Z163⟩,⟨Z960,(R (R Z4881 u62 62) u126 126),Z960,Z960⟩,⟨(R u95 Z1617 95),(R (R (R Z5606 u62 62) u93 93) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 Z2338 45),Z6646,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z308,Z3616,Z308,Z308⟩,⟨Z1113,Z5014,Z1113,Z1113⟩,⟨(R u116 Z1880 116),Z5789,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u49 Z2591 49),Z6962,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨(R Z1248 u87 87),(R (R (R Z5155 u62 62) u78 78) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2050,Z6078,Z2050,Z2050⟩,⟨(R (R Z2838 u87 87) u120 120),Z7263,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7699,Z35⟩,⟨(R u80 Z808 80),(R (R Z4749 u62 62) u126 126),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1421,(R Z5425 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z6426,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z1000,(R Z4918 u78 78),Z1000,Z1000⟩,⟨(R u80 Z1665 80),(R Z5653 u93 93),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R Z2482 u128 128),Z6742,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z352 u87 87),Z3665,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1136,(R Z5063 u78 78),Z1136,Z1136⟩,⟨Z1953,(R (R Z5855 u62 62) u126 126),Z1953,Z1953⟩,⟨(R (R u116 Z2675 116) u120 120),Z7006,(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z501,(R (R Z4044 u62 62) u126 126),Z501,Z501⟩,⟨Z1304,(R Z5208 u87 87),Z1304,Z1304⟩,⟨Z2067,(R Z6130 u92 92),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z7438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,Z7794,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4797 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,(R (R Z5497 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2273 107),Z6482,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3546,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1036 u92 92),(R Z4952 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1772,(R Z5708 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1155,(R Z5089 u78 78),Z1155,Z1155⟩,⟨Z1982,Z5974,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z7115,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4338,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1320,Z5272,Z1320,Z1320⟩,⟨(R Z2100 u120 120),Z6190,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2988,Z7489,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3405,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4846,Z923,Z923⟩,⟨Z1527,(R Z5554 u87 87),Z1527,Z1527⟩,⟨(R u109 Z2316 109),(R Z6548 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z273,Z3581,Z273,Z273⟩,⟨Z1097,(R (R Z4989 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6892,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3769,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u56 Z1208 56),(R Z5121 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2017,Z6018,Z2017,Z2017⟩,⟨(R (R Z2786 u120 120) u126 126),Z7215,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z593,(R Z4534 u93 93),Z593,Z593⟩,⟨Z1351,(R Z5341 u93 93),Z1351,Z1351⟩,⟨Z2176,(R Z6310 u92 92),Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7549,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u95 Z3255 95),Z7653,(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4701 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1399 95),(R (R Z5395 u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2228 107),Z6378,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z167,Z3463,Z167,Z167⟩,⟨(R Z983 u87 87),(R (R Z4901 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u95 (R (R Z1622 u87 87) u93 93) 95),Z5614,(R u95 (R (R Z1622 u87 87) u93 93) 95),(R u95 (R (R Z1622 u87 87) u93 93) 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6666,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,⟨Z1122,(R (R Z5019 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u45 Z1892 45),(R (R Z5809 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6972 u92 92),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2055 56),Z6094,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),Z7402,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,Z7719,(R u1 Z39 1)⟩,⟨(R u80 Z812 80),(R (R Z4757 u78 78) u93 93),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1425,(R Z5443 u93 93),Z1425,Z1425⟩,⟨(R u43 Z2245 43),Z6442,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z193,Z3512,Z193,Z193⟩,⟨(R Z1011 u52 52),Z4927,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5661 u62 62) u93 93) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2493 49),Z6760,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z357,Z3677,Z357,Z357⟩,⟨Z1140,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1140,Z1140⟩,⟨Z1962,(R (R Z5868 u62 62) u126 126),Z1962,Z1962⟩,⟨(R (R u116 Z2680 116) u120 120),Z7044,(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4115 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1308,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1308,Z1308⟩,⟨Z2077,Z6142,Z2077,Z2077⟩,⟨Z2946,(R Z7446 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4811 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1484,(R Z5515 u87 87),Z1484,Z1484⟩,⟨(R u107 Z2277 107),(R Z6494 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z244,Z3553,Z244,Z244⟩,⟨Z1057,Z4960,Z1057,Z1057⟩,⟨Z1778,(R Z5712 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3733,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1164,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1986,Z5986,Z1986,Z1986⟩,⟨Z2734,Z7141,Z2734,Z2734⟩⟩,⟨⟨Z565,(R Z4383 u87 87),Z565,Z565⟩,⟨Z1324,(R (R Z5296 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6210,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2995 u126 126),Z7503,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,(R Z4854 u93 93),Z930,Z930⟩,⟨Z1540,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1540,Z1540⟩,⟨(R u109 Z2323 109),(R Z6562 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z285,Z3587,Z285,Z285⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z1852,Z5762,Z1852,Z1852⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6905,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z402,Z3813,Z402,Z402⟩,⟨Z1215,(R Z5130 u78 78),Z1215,Z1215⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R u56 Z2793 56),Z7229,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z615 u92 92),Z4556,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R Z5352 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2202,Z6322,Z2202,Z2202⟩,⟨(R u64 Z3065 64),Z7571,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3272 56) 64),Z7658,(R u65 Z26 65)⟩,⟨(R u80 Z751 80),Z4708,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1410 u92 92),(R (R Z5406 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2233 107),Z6394,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z179,Z3488,Z179,Z179⟩,⟨(R Z988 u87 87),(R Z4906 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R (R Z5636 u62 62) u126 126),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6702,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z330,Z3639,Z330,Z330⟩,⟨Z1127,(R (R Z5034 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u109 Z1924 109),(R (R Z5826 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6978,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1266,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨(R u56 Z2059 56),Z6112,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7419,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z7739 u92 92),(R u1 Z43 1)⟩,⟨(R u80 Z822 80),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1430,(R (R Z5471 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u43 Z2249 43),(R Z6456 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u116 Z1019 116),Z4939,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1742,(R (R Z5670 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2499 49),(R Z6796 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z365,Z3684,Z365,Z365⟩,⟨Z1144,(R (R Z5077 u78 78) u93 93),Z1144,Z1144⟩,⟨Z1966,Z5943,Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z7086,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4152 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1312,Z5244,Z1312,Z1312⟩,⟨Z2084,Z6160,Z2084,Z2084⟩,⟨(R Z2968 u62 62),(R Z7451 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,(R Z4823 u87 87),Z904,Z904⟩,⟨(R Z1490 u31 31),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2301 45),Z6518,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z261,Z3560,Z261,Z261⟩,⟨Z1067,(R (R Z4968 u87 87) u93 93),Z1067,Z1067⟩,⟨Z1784,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z6866,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3758,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1172 u31 31),(R (R Z5107 u78 78) u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1991,Z5996,Z1991,Z1991⟩,⟨(R Z2759 u62 62),Z7167,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z581,Z4432,Z581,Z581⟩,⟨Z1330,(R (R Z5312 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6226,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,Z7513,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z148,Z3434,Z148,Z148⟩,⟨Z934,Z4861,Z934,Z934⟩,⟨Z1556,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1556,Z1556⟩,⟨(R u109 Z2327 109),Z6586,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3595,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R Z5002 u93 93),Z1105,Z1105⟩,⟨(R Z1863 u52 52),Z5769,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2554 113),Z6934,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1219 56),(R (R Z5138 u78 78) u93 93),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2034,Z6052,Z2034,Z2034⟩,⟨(R u56 Z2797 56),Z7242,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4570,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1360,Z5360,Z1360,Z1360⟩,⟨Z2206,Z6338,Z2206,Z2206⟩,⟨Z3105,Z7579,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3145 109),Z7602,(R u1 Z8 1)⟩,⟨Z688,(R (R Z4584 u62 62) u126 126),Z688,Z688⟩,⟨(R Z1381 u31 31),Z5375,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2218 43),Z6356,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z160,Z3452,Z160,Z160⟩,⟨Z957,Z4869,Z957,Z957⟩,⟨(R u95 Z1604 95),(R (R Z5596 u62 62) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 Z2333 45),Z6630,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3613,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1110,(R (R (R Z5010 u62 62) u93 93) u126 126),Z1110,Z1110⟩,⟨Z1876,(R (R Z5781 u62 62) u126 126),Z1876,Z1876⟩,⟨Z2575,Z6950,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1239,(R Z5150 u78 78),Z1239,Z1239⟩,⟨Z2046,(R Z6064 u92 92),Z2046,Z2046⟩,⟨(R (R Z2835 u87 87) u120 120),Z7259,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u56 Z3284 56) 64),(R Z7691 u92 92),(R u65 Z31 65)⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z4737 u87 87),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1418,(R (R Z5420 u87 87) u93 93),Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z6414,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z186,Z3496,Z186,Z186⟩,⟨Z994,(R Z4911 u78 78),Z994,Z994⟩,⟨(R u95 Z1653 95),(R (R Z5650 u62 62) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨Z2435,Z6728,Z2435,Z2435⟩⟩,⟨⟨(R Z349 u87 87),Z3656,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1133,(R (R Z5056 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1943,(R (R Z5845 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u116 Z2669 116),Z7002,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,⟨Z1284,Z5203,Z1284,Z1284⟩,⟨Z2064,Z6122,Z2064,Z2064⟩,⟨(R u49 Z2902 49),Z7432,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,Z7784,(R u65 Z64 65)⟩,⟨(R u80 (R Z827 u78 78) 80),Z4790,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1435,(R (R Z5492 u62 62) u126 126),Z1435,Z1435⟩,⟨(R u107 Z2270 107),Z6470,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u116 Z1028 116),Z4946,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1756,(R (R Z5700 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6819 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3712,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1151,(R Z5085 u78 78),Z1151,Z1151⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7109,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4276,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1317,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1317,Z1317⟩,⟨(R Z2096 u120 120),Z6182,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2976,Z7459,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R (R Z4836 u62 62) u126 126),Z920,Z920⟩,⟨Z1522,(R Z5546 u87 87),Z1522,Z1522⟩,⟨(R u45 Z2312 45),(R Z6536 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z269,Z3574,Z269,Z269⟩,⟨(R (R Z1094 u87 87) u93 93),Z4981,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z1819 107),(R (R (R Z5750 u62 62) u93 93) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6888,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3764,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u56 Z1205 56),(R Z5115 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R Z2783 u120 120),Z7199,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4506 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1342,(R Z5335 u87 87),Z1342,Z1342⟩,⟨Z2173,Z6302,Z2173,Z2173⟩,⟨(R u107 Z3033 107),Z7535,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3237 u31 31),Z7637,(R u65 Z19 65)⟩,⟨(R Z695 u16 16),(R (R Z4668 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1386 u31 31),(R (R Z5380 u62 62) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2225 43),Z6366,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z164,Z3458,Z164,Z164⟩,⟨Z962,(R (R Z4887 u62 62) u126 126),Z962,Z962⟩,⟨(R u95 (R (R Z1619 u87 87) u93 93) 95),Z5608,(R u95 (R (R Z1619 u87 87) u93 93) 95),(R u95 (R (R Z1619 u87 87) u93 93) 95)⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z309,Z3617,Z309,Z309⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u116 Z1882 116),(R (R Z5794 u62 62) u126 126),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6964,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5156 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2051,Z6086,Z2051,Z2051⟩,⟨(R Z2839 u87 87),Z7272,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7701,(R u1 Z36 1)⟩,⟨(R u80 Z809 80),(R Z4751 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1422,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1422,Z1422⟩,⟨Z2242,Z6434,Z2242,Z2242⟩⟩,⟨⟨Z190,Z3503,Z190,Z190⟩,⟨Z1001,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨Z1678,(R Z5654 u93 93),Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z6752,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z353,Z3670,Z353,Z353⟩,⟨Z1137,(R Z5064 u78 78),Z1137,Z1137⟩,⟨Z1955,(R (R Z5860 u62 62) u126 126),Z1955,Z1955⟩,⟨(R (R u116 Z2676 116) u120 120),Z7007,(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨Z505,Z4059,Z505,Z505⟩,⟨(R Z1305 u93 93),(R Z5211 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u56 Z2068 56),(R Z6132 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2934 113),Z7441,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,Z7837,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4799 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1474,(R (R Z5501 u62 62) u126 126),Z1474,Z1474⟩,⟨(R u107 Z2274 107),Z6484,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1773,(R Z5709 u93 93),Z1773,Z1773⟩,⟨(R u113 Z2511 113),(R Z6839 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3719,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1158,(R Z5090 u78 78),Z1158,Z1158⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨(R u113 Z2725 113),Z7119,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4362 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1321,(R (R Z5275 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2101 u120 120),(R Z6194 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2992,Z7492,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,(R (R Z4847 u62 62) u126 126),Z924,Z924⟩,⟨Z1531,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1531,Z1531⟩,⟨(R u109 Z2317 109),(R Z6554 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z276,Z3582,Z276,Z276⟩,⟨Z1098,(R Z4991 u93 93),Z1098,Z1098⟩,⟨Z1837,Z5755,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6895,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3773,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1209,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1209,Z1209⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨Z2787,Z7218,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z596 80),(R Z4536 u93 93),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1352,Z5342,Z1352,Z1352⟩,⟨Z2177,(R Z6312 u92 92),Z2177,Z2177⟩,⟨(R u107 Z3042 107),Z7554,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3258 u128 128),Z7654,(R u65 Z23 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z4702 u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1401,Z5398,Z1401,Z1401⟩,⟨(R u107 Z2229 107),Z6386,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z174,Z3464,Z174,Z174⟩,⟨(R Z984 u87 87),(R (R Z4903 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R Z5615 u62 62) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6690,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z321,Z3632,Z321,Z321⟩,⟨Z1124,Z5020,Z1124,Z1124⟩,⟨(R u45 Z1905 45),(R (R Z5814 u62 62) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),Z6973,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨(R Z1253 u120 120),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2056,Z6102,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7405,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,(R Z7735 u92 92),(R u1 Z40 1)⟩,⟨(R u80 Z813 80),(R Z4758 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1426,Z5446,Z1426,Z1426⟩,⟨(R u43 Z2246 43),Z6450,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z194,Z3517,Z194,Z194⟩,⟨(R Z1014 u52 52),Z4928,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5664,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2494 49),Z6761,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z359,Z3680,Z359,Z359⟩,⟨Z1141,(R (R Z5074 u78 78) u87 87),Z1141,Z1141⟩,⟨Z1963,(R (R Z5872 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2681,Z7050,Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4116 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R Z5234 u87 87),Z1309,Z1309⟩,⟨Z2079,Z6148,Z2079,Z2079⟩,⟨Z2949,(R Z7447 u92 92),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z87,Z3376,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4814 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1487 u31 31),(R (R (R Z5519 u62 62) u87 87) u126 126),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u107 Z2278 107),Z6498,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z247,Z3555,Z247,Z247⟩,⟨Z1063,Z4961,Z1063,Z1063⟩,⟨Z1780,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z6852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z385,Z3735,Z385,Z385⟩,⟨Z1167,(R (R Z5102 u78 78) u87 87),Z1167,Z1167⟩,⟨Z1988,(R Z5990 u92 92),Z1988,Z1988⟩,⟨(R u56 Z2746 56),Z7142,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z568,(R (R (R Z4414 u62 62) u87 87) u126 126),Z568,Z568⟩,⟨Z1325,(R (R Z5301 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6212,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2996,Z7506,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z139,Z3420,Z139,Z139⟩,⟨Z931,(R (R (R Z4857 u62 62) u93 93) u126 126),Z931,Z931⟩,⟨(R Z1541 u62 62),(R Z5571 u87 87),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z286,Z3589,Z286,Z286⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R Z1858 u52 52),Z5765,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6908,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨(R u56 Z1216 56),(R Z5132 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2025,Z6044,Z2025,Z2025⟩,⟨(R u56 Z2794 56),Z7234,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R Z1356 u92 92),Z5353,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2203,Z6328,Z2203,Z2203⟩,⟨(R u116 Z3080 116),Z7572,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u56 Z3273 56) 64),Z7669,(R u65 Z27 65)⟩,⟨(R u80 Z752 80),(R (R Z4724 u62 62) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1414,(R (R Z5410 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2234 107),Z6402,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z180,Z3489,Z180,Z180⟩,⟨Z989,(R (R Z4907 u78 78) u87 87),Z989,Z989⟩,⟨(R u64 Z1638 64),(R (R Z5641 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6713,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z333,Z3641,Z333,Z333⟩,⟨Z1128,(R (R Z5040 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R (R Z5830 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u116 Z2662 116),Z6979,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1275,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨Z2060,Z6114,Z2060,Z2060⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7424 u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7776,(R u1 Z44 1)⟩,⟨(R u80 Z823 80),(R Z4770 u87 87),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1431,Z5475,Z1431,Z1431⟩,⟨(R u43 Z2250 43),Z6458,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1021,Z4940,Z1021,Z1021⟩,⟨Z1743,(R (R Z5678 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u49 Z2500 49),Z6797,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z366,Z3688,Z366,Z366⟩,⟨Z1145,(R Z5078 u78 78),Z1145,Z1145⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R u49 Z2700 49),Z7091,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1313,(R (R Z5245 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2086,Z6162,Z2086,Z2086⟩,⟨Z2970,Z7454,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z905,(R (R (R Z4824 u62 62) u87 87) u126 126),Z905,Z905⟩,⟨(R Z1492 u31 31),(R (R Z5532 u87 87) u93 93),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2306 45),Z6522,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z262,Z3561,Z262,Z262⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4969 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z1789 43),(R (R (R Z5736 u62 62) u93 93) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z389,Z3759,Z389,Z389⟩,⟨(R Z1173 u31 31),(R (R Z5108 u78 78) u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1992,Z6002,Z1992,Z1992⟩,⟨Z2770,Z7191,Z2770,Z2770⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4461 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1338,(R (R Z5325 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6294,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7522 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z149,Z3436,Z149,Z149⟩,⟨Z936,Z4863,Z936,Z936⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z5586 u62 62) u87 87) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3598,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1106,(R Z5003 u93 93),Z1106,Z1106⟩,⟨(R u116 Z1866 116),(R (R Z5772 u62 62) u126 126),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u113 Z2555 113),(R Z6936 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1220 56),(R (R Z5140 u78 78) u93 93),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨Z2807,Z7246,Z2807,Z2807⟩⟩,⟨⟨(R u45 Z637 45),Z4572,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1362,(R (R Z5361 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6340,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),(R Z7588 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3153 u93 93) u126 126),Z7603,(R u1 Z9 1)⟩,⟨(R Z692 u16 16),(R (R Z4616 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1382 u31 31),Z5376,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2222 43),Z6358,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z161,Z3454,Z161,Z161⟩,⟨Z958,(R (R Z4874 u62 62) u126 126),Z958,Z958⟩,⟨(R u95 Z1605 95),(R Z5598 u93 93),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1111,Z5012,Z1111,Z1111⟩,⟨(R u116 Z1877 116),(R (R Z5786 u62 62) u126 126),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u49 Z2588 49),Z6956,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1241,(R Z5151 u78 78),Z1241,Z1241⟩,⟨Z2048,Z6066,Z2048,Z2048⟩,⟨(R (R Z2836 u87 87) u120 120),Z7261,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R Z3287 u62 62) 64),(R Z7694 u92 92),(R u65 Z32 65)⟩,⟨(R u95 Z764 95),Z4741,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1419,(R Z5421 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z6416,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z187,Z3498,Z187,Z187⟩,⟨Z995,(R Z4913 u78 78),Z995,Z995⟩,⟨(R u95 (R u80 Z1654 80) 95),Z5651,(R u95 (R u80 Z1654 80) 95),(R u95 (R u80 Z1654 80) 95)⟩,⟨(R Z2457 u16 16),Z6736,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z350 u87 87),Z3660,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1134,(R (R Z5059 u78 78) u87 87),Z1134,Z1134⟩,⟨Z1949,(R (R Z5850 u62 62) u126 126),Z1949,Z1949⟩,⟨(R u116 Z2670 116),Z7003,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,⟨(R Z1301 u93 93),(R (R Z5206 u62 62) u126 126),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u56 Z2065 56),Z6124,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2911 49),(R Z7434 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,Z7791,(R u65 Z65 65)⟩,⟨(R u80 (R Z829 u78 78) 80),Z4792,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1437,Z5494,Z1437,Z1437⟩,⟨(R u107 Z2271 107),Z6478,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u116 Z1031 116),Z4949,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1768,(R (R Z5705 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6820,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3713,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1152,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1152,Z1152⟩,⟨Z1979,Z5970,Z1979,Z1979⟩,⟨(R u113 Z2718 113),Z7112,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4306 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1318,Z5268,Z1318,Z1318⟩,⟨(R Z2098 u120 120),Z6186,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2986,Z7476,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,Z4837,Z921,Z921⟩,⟨Z1524,(R Z5548 u87 87),Z1524,Z1524⟩,⟨(R u109 Z2314 109),(R Z6542 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z270,Z3575,Z270,Z270⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R (R (R Z5752 u62 62) u93 93) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6889,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3765,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1206,(R (R Z5116 u78 78) u93 93),Z1206,Z1206⟩,⟨Z2000,Z6014,Z2000,Z2000⟩,⟨(R (R Z2784 u120 120) u126 126),Z7200,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4508 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1343,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1343,Z1343⟩,⟨Z2174,Z6304,Z2174,Z2174⟩,⟨(R u107 Z3035 107),Z7536,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u95 Z3250 95),(R Z7643 u92 92),(R u65 Z20 65)⟩,⟨(R Z697 u16 16),(R (R Z4686 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u95 Z1397 95),(R (R Z5388 u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2226 107),Z6368,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z165,Z3460,Z165,Z165⟩,⟨Z970,(R (R Z4892 u62 62) u126 126),Z970,Z970⟩,⟨(R u95 (R (R Z1620 u87 87) u93 93) 95),Z5609,(R u95 (R (R Z1620 u87 87) u93 93) 95),(R u95 (R (R Z1620 u87 87) u93 93) 95)⟩,⟨(R u109 Z2357 109),Z6662,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z310,Z3618,Z310,Z310⟩,⟨Z1115,Z5016,Z1115,Z1115⟩,⟨(R u116 Z1883 116),(R (R Z5800 u62 62) u126 126),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6967,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R Z5163 u62 62) u78 78) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),Z6090,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7398,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7702,(R u1 Z37 1)⟩,⟨(R u80 Z810 80),(R (R Z4754 u78 78) u87 87),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1423,Z5435,Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z6438,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z191,Z3506,Z191,Z191⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5655 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z6757,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z354,Z3672,Z354,Z354⟩,⟨Z1138,(R Z5066 u78 78),Z1138,Z1138⟩,⟨Z1956,(R (R Z5862 u62 62) u126 126),Z1956,Z1956⟩,⟨(R (R u116 Z2677 116) u120 120),Z7018,(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4084,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1306 u93 93),Z5217,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2069 56),Z6134,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2937 113),Z7442,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1475,(R (R Z5506 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u107 Z2275 107),Z6486,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3548,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1044,Z4954,Z1044,Z1044⟩,⟨Z1774,(R Z5710 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z6842 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z382,Z3721,Z382,Z382⟩,⟨Z1160,(R (R Z5091 u78 78) u93 93),Z1160,Z1160⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R u113 Z2726 113),(R Z7128 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4364 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1322,(R (R Z5283 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2102,Z6198,Z2102,Z2102⟩,⟨(R Z2993 u126 126),Z7501,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z926,(R Z4849 u93 93),Z926,Z926⟩,⟨Z1533,(R Z5567 u87 87),Z1533,Z1533⟩,⟨(R u109 Z2321 109),(R Z6556 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z277,Z3583,Z277,Z277⟩,⟨Z1099,Z4992,Z1099,Z1099⟩,⟨Z1841,Z5756,Z1841,Z1841⟩,⟨(R u49 Z2532 49),Z6898,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z398,Z3774,Z398,Z398⟩,⟨(R u56 Z1210 56),(R (R Z5127 u78 78) u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2020,Z6022,Z2020,Z2020⟩,⟨(R u56 Z2790 56),Z7227,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z602 80),(R (R (R Z4546 u62 62) u93 93) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1353,Z5346,Z1353,Z1353⟩,⟨Z2178,Z6314,Z2178,Z2178⟩,⟨(R u107 Z3044 107),Z7561,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u56 Z3269 56) 64),Z7656,(R u65 Z24 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z4703 u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1403 95),(R (R Z5401 u62 62) u126 126),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2230 107),Z6390,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z175,Z3465,Z175,Z175⟩,⟨(R Z985 u87 87),(R Z4904 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u95 (R (R Z1624 u87 87) u93 93) 95),(R (R Z5623 u62 62) u126 126),(R u95 (R (R Z1624 u87 87) u93 93) 95),(R u95 (R (R Z1624 u87 87) u93 93) 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6692,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z322,Z3635,Z322,Z322⟩,⟨Z1125,(R (R Z5027 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1913,(R (R Z5816 u62 62) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z6975,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨Z1254,(R Z5184 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2057 56),Z6104,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7411,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R Z7737 u92 92),(R u1 Z41 1)⟩,⟨(R u80 Z820 80),(R Z4763 u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1427,(R (R Z5452 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2247 43),Z6452,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1016,Z4934,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5667,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6783 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z360,Z3682,Z360,Z360⟩,⟨Z1142,(R Z5075 u78 78),Z1142,Z1142⟩,⟨Z1964,Z5903,Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z7073,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4128 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2080,Z6154,Z2080,Z2080⟩,⟨Z2960,(R Z7449 u92 92),Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4816 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1488 u31 31),(R (R Z5521 u87 87) u93 93),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z249,Z3557,Z249,Z249⟩,⟨Z1064,(R (R Z4964 u62 62) u126 126),Z1064,Z1064⟩,⟨Z1781,(R Z5720 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z6853,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z386,Z3737,Z386,Z386⟩,⟨(R Z1169 u31 31),(R (R Z5105 u78 78) u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1989,(R Z5992 u92 92),Z1989,Z1989⟩,⟨(R u56 Z2747 56),Z7155,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z573,(R (R (R Z4416 u62 62) u87 87) u126 126),Z573,Z573⟩,⟨Z1326,(R (R Z5305 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6218,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2997 u126 126),Z7508,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z932,Z4859,Z932,Z932⟩,⟨(R Z1544 u62 62),(R (R (R Z5575 u62 62) u87 87) u126 126),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 Z2325 109),Z6578,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z289,Z3591,Z289,Z289⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨Z1859,(R (R Z5766 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6913,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1217 56),(R Z5135 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2028,Z6046,Z2028,Z2028⟩,⟨(R u56 Z2795 56),(R Z7238 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4566,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1357 u92 92),Z5355,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2204,Z6334,Z2204,Z2204⟩,⟨(R u116 Z3092 116),Z7574,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3281 56) 64),Z7682,(R u65 Z28 65)⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R Z4732 u62 62) u126 126),(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,⟨Z1415,(R (R Z5415 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u107 Z2235 107),Z6404,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z181,Z3491,Z181,Z181⟩,⟨Z990,(R Z4908 u78 78),Z990,Z990⟩,⟨(R u64 Z1640 64),Z5644,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6719,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z335,Z3652,Z335,Z335⟩,⟨Z1130,(R (R Z5045 u62 62) u126 126),Z1130,Z1130⟩,⟨(R u109 Z1930 109),(R (R Z5835 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u116 Z2663 116),Z6980,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z484,Z3888,Z484,Z484⟩,⟨Z1276,(R Z5194 u87 87),Z1276,Z1276⟩,⟨(R u56 Z2061 56),Z6116,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2856 56),Z7425,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,Z7778,(R u1 Z45 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4782 u62 62) u126 126),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1432,(R (R Z5479 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u43 Z2251 43),Z6460,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3525,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 Z1022 116),(R Z4941 u93 93),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1745,(R (R Z5685 u62 62) u126 126),Z1745,Z1745⟩,⟨(R u49 Z2502 49),Z6800,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z369,Z3707,Z369,Z369⟩,⟨Z1146,(R Z5079 u78 78),Z1146,Z1146⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7095,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1314,Z5255,Z1314,Z1314⟩,⟨Z2088,Z6164,Z2088,Z2088⟩,⟨(R Z2971 u62 62),Z7455,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z906,(R Z4825 u87 87),Z906,Z906⟩,⟨Z1519,(R (R Z5537 u87 87) u93 93),Z1519,Z1519⟩,⟨(R u45 Z2309 45),Z6524,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z263,Z3563,Z263,Z263⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4977 u62 62) u87 87) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u43 Z1793 43),(R (R (R Z5741 u62 62) u93 93) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2520 113),Z6871,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3760,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1201,(R (R Z5109 u78 78) u87 87),Z1201,Z1201⟩,⟨Z1993,Z6005,Z1993,Z1993⟩,⟨Z2779,(R Z7192 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4462 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,(R (R Z5329 u87 87) u93 93),Z1339,Z1339⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R Z7525 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z151,Z3437,Z151,Z151⟩,⟨Z941,Z4865,Z941,Z941⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5587 u93 93),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩⟩,⟨⟨Z296,Z3601,Z296,Z296⟩,⟨Z1107,(R Z5004 u93 93),Z1107,Z1107⟩,⟨(R u116 Z1869 116),Z5774,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u113 Z2556 113),Z6937,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2041,Z6056,Z2041,Z2041⟩,⟨Z2827,(R Z7248 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4581 u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1364,(R Z5363 u93 93),Z1364,Z1364⟩,⟨(R u43 Z2213 43),Z6350,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3124 45),Z7598,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
