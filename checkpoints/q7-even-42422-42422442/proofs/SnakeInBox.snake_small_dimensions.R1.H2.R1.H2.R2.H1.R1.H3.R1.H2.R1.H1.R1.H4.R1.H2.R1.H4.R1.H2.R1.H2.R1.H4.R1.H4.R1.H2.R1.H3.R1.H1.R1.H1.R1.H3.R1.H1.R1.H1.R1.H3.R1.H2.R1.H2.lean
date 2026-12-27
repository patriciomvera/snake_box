import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39245 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 8781695128555888640080) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9150404799263056248856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 138551887888456) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742763) (lf 846773496364531724) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228210703) (lf 1135006070465789980) (lf 4228210703) (lf 4228210703)) (node (lf 131955422773448) (lf 1117002666804346952) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695761) (lf 882786895388934164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190509587) (lf 1135014318682636312) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 7084360464600666636328) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 116012436684880) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 96768029491236) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10805797007) (lf 17047249022) (lf 10805797007) (lf 10805797007)) (node (lf 106115691421873) (lf 7600923348458071916596) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 7674476113383164837896) (lf 15906709733) (lf 15906709733)) (node (lf 1139544861982818492) (lf 882808892869345328) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 8265006119719660945432) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 131955623329876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 134149814779916) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446953) (lf 14227767324) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 1117024657037197388) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 90170691354660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 116559507521576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 1098994318696153126) (lf 16980386013) (lf 16980386013)) (node (lf 17114783975) (lf 114360215797796) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 954876381639639118) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 8855446060660679245876) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 882793497022201864) (lf 16577798375) (lf 16577798375)) (node (lf 3252619) (lf 127555160834096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 15906201765) (lf 9371873814539030609944) (lf 15906201765) (lf 15906201765)) (node (lf 1071971074416656582) (lf 7822320312737077985344) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135039063399416036) (lf 8781451897892126474254) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 647183) (lf 3539321) (lf 647183) (lf 647183)) (node (lf 1089971177462849698) (lf 927851479636181020) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023623) (lf 116007603994632) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 11812470832) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 9371846801737359360040) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101198496) (lf 127557509644344) (lf 15101198496) (lf 15101198496)) (node (lf 136905708437736) (lf 1044938478783889446) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 99517145063557) (lf 954846689523630104) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 864791189114060854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 936852085713534984) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490065) (lf 1540152) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965000844) (lf 92364077334556) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 53331750395977) (lf 9371873836529263165504) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 6567779561946705330196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090457404407816) (lf 3539327) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 103915996995733) (lf 1144027563506122780) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007709) (lf 116008006647822) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 13959954512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87971199107208) (lf 15033720928) (lf 87971199107208) (lf 87971199107208)) (node (lf 69823350956087) (lf 7600878312461798129716) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 14161576004) (lf 1925315) (lf 1925315)) (node (lf 1711436586065756268) (lf 104465013653546) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1035927981061849222) (lf 98966247473176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 9372062982216054931510) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 7674485122781442850828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178789) (lf 13154877508) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 130855843250256) (lf 1335429)) (node (lf 57728185999369) (lf 10201169944) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 15033172044) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 103363488710668) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 3178857) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600039) (lf 900819985864507420) (lf 7449600039) (lf 7449600039)) (node (lf 696403) (lf 9371873840927309676616) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 855787293226024980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46731190509573) (lf 1335324) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 9371756729744811786280) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 950350791846445092) (lf 1810525) (lf 1810525)) (node (lf 8121147447) (lf 97867541135396) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819112079) (lf 105558217089088) (lf 12819112079) (lf 12819112079)) (node (lf 869299194305052832) (lf 9150449850652492824628) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443613413) (lf 846754804398145544) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 1098981674983522352) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 9371810764144247308312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100948774286038799349235726) (lf 131956428636256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630988) (lf 792721504877281294) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 16174686377) (lf 16912449564) (lf 16174686377) (lf 16174686377)) (node (lf 1098995421161226388) (lf 9298113889528636407886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919390896) (lf 792724804620124198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1677910023) (lf 139648916504604) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1040479) (lf 116011094638640) (lf 1040479) (lf 1040479)) (node (lf 2039929) (lf 792724797640802342) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 9372080995515052818484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 134152230699056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539277) (lf 1105927) (lf 1105927)) (node (lf 12685025445) (lf 9150593950447406153752) (lf 12685025445) (lf 12685025445)) (node (lf 1071970524325265550) (lf 9298059838636526469184) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523751535) (lf 855787292823371790) (lf 8523751535) (lf 8523751535))) (node (node (lf 1006739465) (lf 3391869) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 1135017065582231580) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 14161084424) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 12617777208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428896601853558792) (lf 1135007172595253302) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 1144006672785178664) (lf 66524816023577) (lf 66524816023577)) (node (lf 876611) (lf 1728568) (lf 876611) (lf 876611)) (node (lf 8523849851) (lf 8707800042780114944038) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526037914533249156) (lf 1134990677302804504) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 8855301946572114755638) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 104462731952136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 13959299128) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899020807) (lf 3359067) (lf 4899020807) (lf 4899020807)) (node (lf 4228259883) (lf 1080956277062172700) (lf 4228259883) (lf 4228259883)) (node (lf 6510223437) (lf 9298113881832055013440) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788374758) (lf 90169885884436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 810737553325326360) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1144030862041055260) (lf 134702322573461) (lf 134702322573461)) (node (lf 679963) (lf 116009215361044) (lf 679963) (lf 679963)) (node (lf 139104933028021) (lf 16375873652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946378251) (lf 16107044931) (lf 1946378251) (lf 1946378251)) (node (lf 140200686117047) (lf 9371765743541136310324) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 15570985064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1711436585663037532) (lf 129753781469226) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 22542605918217) (lf 7600869289869380583448) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 113262583201856) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 792721504743063564) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326245) (lf 15839232108) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 130857453863016) (lf 1335431)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 17046683724) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 936852085981970444) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502148) (lf 3178861) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1450033) (lf 1008906378532012060) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9298276015816687157320) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 7674728321559367811092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235091) (lf 107215269134364) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 819747496258879528) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321693) (lf 1044951123033391140) (lf 6510321693) (lf 6510321693)) (node (lf 8523800631) (lf 1098968476816965668) (lf 8523800631) (lf 8523800631))) (node (node (lf 104464343318670) (lf 1008911876090257472) (lf 104464343318670) (lf 104464343318670)) (node (lf 106115489988768) (lf 8265042163909842763828) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547813) (lf 666607515399782408) (lf 16443547813) (lf 16443547813)) (node (lf 140204578889919) (lf 8707746005082144538672) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 9298059816646293913624) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967755) (lf 136355548954736) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358860) (lf 10738581518) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1946263557) (lf 3342709) (lf 1946263557) (lf 1946263557)) (node (lf 1466419) (lf 927847081589604380) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 9372081013107238862932) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 11141382182) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 900827139132686376) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 7822284270745919422504) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585320401457348696) (lf 950367285460631602) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543863466164280) (lf 801731996895559718) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 756688302966538264) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 113261912113206) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266164902) (lf 96766150443016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 12617924658) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 4765048839) (lf 4765048839)) (node (lf 15906349233) (lf 9298275989428408090648) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434573) (lf 1080969471202000960) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 104463134605326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435940873) (lf 3506557) (lf 5435940873) (lf 5435940873)) (node (lf 29140480991253) (lf 131948912148508) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 116011094343692) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 1310776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560988168) (lf 13087801408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94300641405253634983526424) (lf 9371954888128416448552) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1925349) (lf 1540179) (lf 1925349) (lf 1925349)) (node (lf 8523833451) (lf 96768432144426) (lf 8523833451) (lf 8523833451))) (node (node (lf 88859811120682653817520134) (lf 92369177608216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9371846809433940754486) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 114358336749576) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522841) (lf 16375513144) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899151881) (lf 3408225) (lf 4899151881) (lf 4899151881)) (node (lf 3288653839) (lf 819754091852234780) (lf 3288653839) (lf 3288653839)) (node (lf 7583965257) (lf 9150666030031676768320) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983758) (lf 7674638249566820237332) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 10939990040) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1144037459110920220) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 116011094409236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 846768000416923684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944730714125) (lf 16643981379) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1099009165123027054) (lf 7047258181) (lf 7047258181)) (node (lf 139104664527069) (lf 97868346441776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174537) (lf 9297969744653746339864) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 136352327729216) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 1071944681640542220) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457321) (lf 114361960628286) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 134156391448686) (lf 1597579)) (node (lf 128104447402121) (lf 7379562404179991855128) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 532529) (lf 12885426204) (lf 532529) (lf 532529)) (node (lf 102762974726248130400632900) (lf 1117005965339246668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 129752305074196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 13086851100) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 9371765736944066543656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369933) (lf 14161313828) (lf 8389369933) (lf 8389369933)) (node (lf 16712130791) (lf 1098981674178215972) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813465) (lf 1144021520621748288) (lf 15100813465) (lf 15100813465)) (node (lf 1630403) (lf 1144013269854945332) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167)) (node (lf 140204511707326) (lf 8781587024572645507120) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 11879669901) (lf 1134990677303197720) (lf 11879669901) (lf 11879669901)) (node (lf 131405532717255) (lf 139654620758136) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091621) (lf 792711603501269006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9463480452) (lf 3424633) (lf 9463480452) (lf 9463480452)) (node (lf 100617462112403) (lf 1116998268757737500) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038938879508502) (lf 950336496316022792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 96767761121328) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237139) (lf 13087703092) (lf 1237139) (lf 1237139)) (node (lf 35737953542185) (lf 9298023796645367906344) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101296848) (lf 14161428530) (lf 15101296848) (lf 15101296848)) (node (lf 13872496542763149099064) (lf 855775192826708006) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10773348927598900822020) (lf 864774695634042904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 136351656640566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755017) (lf 855758700152291336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 134152364916786) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 15906152589) (lf 819747494782369820) (lf 15906152589) (lf 15906152589)) (node (lf 5436465225) (lf 7822347334334842257472) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735787) (lf 130851414065166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219405) (lf 3408255) (lf 5436219405) (lf 5436219405)) (node (lf 64325255864357) (lf 954876376337989660) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 1098994316951322636) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 12751994942) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520954912905) (lf 1597516) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091061) (lf 9372080988917983051816) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 14161526846) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 855777391849963562) (lf 17114816755) (lf 17114816755))) (node (node (lf 819747502366670982) (lf 8264898033328603856920) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 720654015100207116) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440925) (lf 1098982775300456510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449485327) (lf 98961147199516) (lf 7449485327) (lf 7449485327)) (node (lf 132506252353743) (lf 9372081002112122585152) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 9002812830075578630164) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 900809545872900120) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 1135043453861691420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 1071972719723921428) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 93469494558756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1279072873654468620) (lf 16913031292) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028280) (lf 138550545711156) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 720652915320127496) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054703804) (lf 1044931877552980016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 26940786647049) (lf 7379517368183718068248) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 116561655005256) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 91268860657676) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1106053) (lf 3277107) (lf 127557308317776) (lf 1106053)) (node (lf 31339370061833) (lf 9297978751853001097240) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044949476249731208) (lf 139651399532616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960523) (lf 7674638245168773726220) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261111941) (lf 3260771) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449600043) (lf 1144013269854748700) (lf 7449600043) (lf 7449600043)) (node (lf 131956429430990) (lf 1144024264971223112) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695729) (lf 1044916484390191124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004497941) (lf 100066497314844) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930791) (lf 7379508369780556333096) (lf 34638441930791) (lf 34638441930791)) (node (lf 1663131) (lf 129756533358700) (lf 1663131) (lf 1663131)) (node (lf 9298276040562678857908) (lf 801730897383931940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819112091) (lf 900825489529700416) (lf 12819112091) (lf 12819112091)) (node (lf 106115691421857) (lf 7822284277342989189172) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 936852088397889584) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 8855301930079440338968) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114897932) (lf 136353669906516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662989) (lf 666610813934665742) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 15033171996) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653364932) (lf 1135043453861691468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 103365100175396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954862087250813060) (lf 131954482479132) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 14161330214) (lf 16980353237) (lf 16980353237)) (node (lf 17114783927) (lf 127554355527716) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 1008919572671742019) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 9371954894725486215220) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257863) (lf 10738532360) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 8781713125362212110384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (node (lf 12684976269) (lf 8265096191712208519192) (lf 12684976269) (lf 12684976269)) (node (lf 936862535504150670) (lf 8265042170506912530496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 936826793187803150) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 954873077803057180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 116011094310920) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 97867272749106) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 1008898681950797864) (lf 66524279119897) (lf 66524279119897)) (node (lf 876645) (lf 129756532932664) (lf 876645) (lf 876645)) (node (lf 16712122600) (lf 12617826342) (lf 16712122600) (lf 16712122600))) (node (node (lf 125906229469349) (lf 1008889885857382424) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 7600923349557583544374) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 1044938476770623496) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522833) (lf 1062953972912341048) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877562298508) (lf 927833887449874460) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843418185) (lf 8265096213702441074752) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485263) (lf 738671706507608084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023082331226124) (lf 89620398440472) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134702859460787) (lf 1080980466318344220) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 1044951121556996110) (lf 761883) (lf 761883)) (node (lf 134706483601589) (lf 15570567272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87971199090824) (lf 15033983072) (lf 87971199090824) (lf 87971199090824)) (node (lf 8523358271) (lf 8264961099116549947444) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1062965524495695952) (lf 1925283) (lf 1925283)) (node (lf 1711436586065756252) (lf 107763548586026) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9372080996614564446262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 78074720927756) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227941) (lf 1044949475376562256) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 134154378182736) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 113259898847256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893197963) (lf 16107044940) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 855760899175546892) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3211625) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449403407) (lf 100060658843676) (lf 7449403407) (lf 7449403407)) (node (lf 1745107) (lf 9298113886230101524552) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 1098981673104474132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801187861) (lf 548892) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 100066832859176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 950357388916310052) (lf 6510321749) (lf 6510321749)) (node (lf 8523800691) (lf 103365099323428) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819030159) (lf 954868685058244672) (lf 12819030159) (lf 12819030159)) (node (lf 106115624304816) (lf 9298023803242437673012) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933)) (node (lf 14093884494345342271550) (lf 12617908272) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 7822320290746845429784) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929465358) (lf 136354475212896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 103364831592462) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 17046683676) (lf 16174817457) (lf 16174817457)) (node (lf 9003002017000365523092) (lf 8855446074954330406990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 91270202982438) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3691192343) (lf 139651063988252) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 139649252048936) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 14161412144) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 846773498109362214) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 105565330604086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 846773496096096264) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 1098976173398360114) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 11879620749) (lf 9371954879332323426328) (lf 11879620749) (lf 11879620749)) (node (lf 1712209) (lf 9371846814931498893376) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 936852086116188174) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288457229) (lf 3416479) (lf 3288457229) (lf 3288457229)) (node (lf 31339638579237) (lf 1144024264971190300) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 950340894631034892) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 104464342564920) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573011789929414664) (lf 12885426211) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 8855446054063609479208) (lf 66524279021593) (lf 66524279021593)) (node (lf 942147) (lf 116011631607876) (lf 942147) (lf 942147)) (node (lf 8389615731) (lf 114360350015526) (lf 8389615731) (lf 8389615731))) (node (node (lf 1368103) (lf 1143997876691763224) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 9150449851752004452406) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 7674728314962298044424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424537) (lf 15570108472) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3440987) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288686607) (lf 1116985074618007580) (lf 3288686607) (lf 3288686607)) (node (lf 7583965261) (lf 9371900858127027437632) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796814) (lf 93468420816916) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 819738698689306648) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1080987063388209180) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007691) (lf 950349691261059092) (lf 1007691) (lf 1007691)) (node (lf 136905641205973) (lf 6494001601647080685604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1270030489893355530) (lf 16107724912) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 17114341567) (lf 105565196386356) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1071986467847127148) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 130853293113386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 87970325921804) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 15973449838) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 134155988795496) (lf 1597575)) (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 116562057658446) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 12617613324) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3195245) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 1116992771199516700) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 107762072190996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516071190661) (lf 109962102112284) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 8264961092519480180776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1062965521542905892) (lf 6241820749) (lf 6241820749)) (node (lf 7986798647) (lf 11006312484) (lf 7986798647) (lf 7986798647))) (node (node (lf 104464343285902) (lf 1080971125838446656) (lf 104464343285902) (lf 104464343285902)) (node (lf 565315) (lf 9371846808334429126708) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 846758102933078024) (lf 15369543845) (lf 15369543845)) (node (lf 140204578824383) (lf 107763951239216) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 128654337392778) (lf 9371846792941266337816) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967751) (lf 138554572243056) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 8781397854696597929998) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5167620109) (lf 3252619) (lf 5167620109) (lf 5167620109)) (node (lf 11289650596080848748562) (lf 954868679756480540) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 974919) (lf 9372026976508780085344) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 792727003643379754) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253527) (lf 12080021539) (lf 1253527) (lf 1253527)) (node (lf 31339772715033) (lf 8265006128515753967656) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401457348688) (lf 950373882530496562) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496543863466033208) (lf 7674647266661679644710) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773132748219717271556) (lf 810731499300290584) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 954873085387358340) (lf 116560447045686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 801715504221143048) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 7674701316454277955634) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9597689991) (lf 9597689991)) (node (lf 15906250893) (lf 9372062965723380514840) (lf 15906250893) (lf 15906250893)) (node (lf 5436465229) (lf 1116998268757835840) (lf 5436465229) (lf 5436465229)) (node (lf 8523735143) (lf 8707800029585975410702) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219407) (lf 3539325) (lf 5436219407) (lf 5436219407)) (node (lf 64324987412517) (lf 136347495530524) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967257) (lf 950367282910494732) (lf 8120967257) (lf 8120967257)) (node (lf 64328208916533) (lf 114361827065936) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10330573028832560971784) (lf 13423108168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 9298239969427482083368) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1728700) (lf 1990885) (lf 1990885)) (node (lf 17114833147) (lf 7674647268860702900266) (lf 17114833147) (lf 17114833147))) (node (node (lf 100616656707719) (lf 7084306412609045069848) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 1135007169977614390) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293467) (lf 1044939579771912254) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4899282953) (lf 3440993) (lf 4899282953) (lf 4899282953)) (node (lf 7449485351) (lf 12080021532) (lf 7449485351) (lf 7449485351)) (node (lf 7584096337) (lf 9298239982621621616704) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 8781442893991406600212) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (node (lf 846776247694688404) (lf 1117024657037197340) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 950367283447365652) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 8560036937906308562980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279038238836817932) (lf 16644595832) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356228145) (lf 123157382692916) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 15973638254) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527037) (lf 103365904629808) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999399) (lf 9371756720948718764056) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 138551351017536) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 10738565132) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162411) (lf 127556100358206) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 864774696439644184) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 138552290541646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 114358605185036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3162479) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 13422362652) (lf 7583834161) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 1135020364117164108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 130851816718356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810731505810817156) (lf 113260637044764) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161190) (lf 105564391079976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241755165) (lf 950357389050527782) (lf 6241755165) (lf 6241755165)) (node (lf 16712130743) (lf 12617809956) (lf 16712130743) (lf 16712130743))) (node (node (lf 15101075617) (lf 109956263641123) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 8265069185507607035956) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 792721504474628104) (lf 7047274535) (lf 7047274535)) (node (lf 140204243271870) (lf 114361021104176) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 15906250923) (lf 1143997876692156440) (lf 15906250923) (lf 15906250923)) (node (lf 113813078204559) (lf 139654889193596) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177957) (lf 846773496498749454) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 1135012667535654940) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 950337595827666952) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 936845490254381104) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 1008905283517022260) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 9371810772940340330536) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709823778976) (lf 14161510456) (lf 123709823778976) (lf 123709823778976)) (node (lf 136905775554793) (lf 1044926379994841126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12148088997) (lf 900803493189877784) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1044909887320424456) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408145) (lf 104466221613112) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 846773498378748044) (lf 11274616860) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192783) (lf 8855365002464456196160) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 87970862792724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219401) (lf 3441023) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864341) (lf 1080977167783411740) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901657) (lf 14161117196) (lf 8120901657) (lf 8120901657)) (node (lf 136905641320661) (lf 936856485370658884) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 720660063086346376) (lf 13826023502) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138551351550132) (lf 100067638165556) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990887) (lf 950373883738456132) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 11408965674) (lf 17114816747) (lf 17114816747))) (node (node (lf 1035927981128999074) (lf 9150341748868272947224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 6493893502061884063756) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473693) (lf 12752224318) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228210727) (lf 927840484519739420) (lf 4228210727) (lf 4228210727)) (node (lf 132506252353737) (lf 927851479636213832) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 97866467393556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 89620398833688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 1144050653250650140) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728715) (lf 1098994317488193556) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513076) (lf 792723698129174564) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164980977407000588) (lf 17046683683) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 139650057355316) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 6493884492663606050824) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054572732) (lf 1071953475719856176) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57727649128485) (lf 819738700165857304) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747652) (lf 123158724870216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 7674611223571009454092) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 130855037943876) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1138821) (lf 3309875) (lf 8781713142954398154832) (lf 1138821)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 13825065036) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 3309923) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449436175) (lf 12214255644) (lf 7449436175) (lf 7449436175)) (node (lf 1080987069898670280) (lf 8855365006862502707272) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 1098959680723943444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 107214597963804) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930775) (lf 8264952085320225423400) (lf 34638441930775) (lf 34638441930775)) (node (lf 2056347) (lf 134154579869812) (lf 2056347) (lf 2056347)) (node (lf 2023543) (lf 7010564478907416199204) (lf 2023543) (lf 2023543))) (node (node (lf 10805764239) (lf 105558217064483) (lf 10805764239) (lf 10805764239)) (node (lf 106115691323553) (lf 8265006135112823734324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 720654014831771656) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529118) (lf 1044938479454978096) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 9150449835259330035736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 138552693194836) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 81373390077966) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 7583834161) (lf 16107044892) (lf 7583834161) (lf 7583834161)) (node (lf 990909030104334484) (lf 1144050653250650188) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587536) (lf 1044925284241702948) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 136350381572124) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 14161362986) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 134151425392676) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 9150666023434607001652) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 738665109437841416) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 129754184122416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 15906349227) (lf 9150539907251877609496) (lf 15906349227) (lf 15906349227)) (node (lf 1071971074416656526) (lf 8855337980866691924032) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211047) (lf 1071934784022183950) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3219847) (lf 13892706439) (lf 13892706439)) (node (lf 1089970077883973778) (lf 1080973869248479260) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023575) (lf 1044951121154342920) (lf 2023575) (lf 2023575)) (node (lf 68727329415221) (lf 103366039699506) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301641) (lf 954870335600754742) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 1080956277062467624) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 130856044576824) (lf 942181) (lf 942181)) (node (lf 16712106216) (lf 104464745218086) (lf 16712106216) (lf 16712106216))) (node (node (lf 12148056197) (lf 1080947480969052184) (lf 12148056197) (lf 12148056197)) (node (lf 15503794375) (lf 7822284278442500816950) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 12617580552) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 12751192120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 1062952877964951692) (lf 954855485616750620) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436448841) (lf 8855392024062220468288) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 846766899831537684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023082331226120) (lf 107212584484888) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 99517816152213) (lf 1117009263874179100) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 1071972719321268238) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 15839002732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 9150404814656219037748) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 14161674320) (lf 1990851) (lf 1990851)) (node (lf 1711436586065690716) (lf 8707800044979138199594) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 26940786663461) (lf 7379508360984463310872) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 109964048269376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 720657313635139596) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 13960183888) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 8781713156148537688168) (lf 1138823)) (node (lf 89464347826477860678582280) (lf 116558433779736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15772246155) (lf 16643981388) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 936825693676175372) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 3309929) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449600015) (lf 927841584031383580) (lf 7449600015) (lf 7449600015)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 111225344864161882050265136) (lf 12617678868) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 83417800140907063963435012) (lf 1597468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 7084369471799921393704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 116009483042852) (lf 6510321741) (lf 6510321741)) (node (lf 7986896951) (lf 855774093315080228) (lf 7986896951) (lf 7986896951))) (node (node (lf 87971266216078) (lf 954870336271843392) (lf 87971266216078) (lf 87971266216078)) (node (lf 106115624304800) (lf 9371810779537410097204) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676901) (lf 6272559592575707807752) (lf 15906676901) (lf 15906676901)) (node (lf 115457101795695841518534718) (lf 8707718983484380266544) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 8265042148516679974936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929432590) (lf 138553498501216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 936836692953399310) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 900825483422728220) (lf 132504104607913) (lf 132504104607913)) (node (lf 729159) (lf 9298276019115222040654) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 1044926383753330726) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3691175955) (lf 11275624488) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558569) (lf 7379562412976084877352) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738600517712) (lf 116010422566962) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077753) (lf 8560081975002093977638) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 1144046259834699888) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 109963377180726) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 7010555456314998652936) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 11945836594) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 15906250917) (lf 9150666008041444212760) (lf 15906250917) (lf 15906250917)) (node (lf 44535523156041) (lf 927847081589702720) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 1071960074937548814) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435940877) (lf 3441021) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579221) (lf 113254932774940) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901717) (lf 116009215295500) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 127554087092280) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028832560988180) (lf 12886237248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94298575369917379513745432) (lf 9150593959243499175976) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 106994141370981130044981282) (lf 130856045215854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615723) (lf 129753513033766) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691323431) (lf 6641584554839210524696) (lf 3691323431) (lf 3691323431)) (node (lf 8486430125394151096454) (lf 9298023804341949300790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 8707745983091911983112) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473689) (lf 15838576696) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1677795333) (lf 3318163) (lf 1677795333) (lf 1677795333)) (node (lf 7449485355) (lf 1134999473395925020) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192777) (lf 8855446067257749012544) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 792714902036152340) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3422740499) (lf 819744752580083736) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460773) (lf 1117015860944044060) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 950350790772703252) (lf 614427) (lf 614427)) (node (lf 136905641205941) (lf 6567788577942053109796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269907) (lf 16643981347) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 109963242962996) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 1099008065611399276) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245757) (lf 134151828045866) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31339370061863) (lf 8855247886883911794712) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035271) (lf 123158187999296) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 103364831576076) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 16376103028) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 130857722298476) (lf 1204363)) (node (lf 97318121824393) (lf 138548666662936) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 123159127523406) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 7674701295563557027852) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3244397) (lf 1812045835) (lf 1812045835)) (node (lf 401449) (lf 1135007169977434140) (lf 401449) (lf 401449)) (node (lf 64327403610181) (lf 1008919572671742028) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 114359142055956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 109964249595932) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 9150404808059149271080) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369941) (lf 1071972720797663268) (lf 8389369941) (lf 8389369941)) (node (lf 16712130803) (lf 855787294299766820) (lf 16712130803) (lf 16712130803))) (node (node (lf 104463940632718) (lf 1116998268757762112) (lf 104463940632718) (lf 104463940632718)) (node (lf 581699) (lf 1008905279020564532) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 7231790284410349322248) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204511772910) (lf 8560226095687728234544) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 11879669925) (lf 1080947480969445400) (lf 11879669925) (lf 11879669925)) (node (lf 114912858267791) (lf 139654083887216) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177963) (lf 91268994875406) (lf 16175177963) (lf 16175177963))) (node (node (lf 42333143932933) (lf 3375481) (lf 42333143932933) (lf 42333143932933)) (node (lf 11289920813158069854242) (lf 1008911876090232860) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 581655) (lf 9372063014101892137072) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 93469226237994) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 12080930868) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 8855301938875533361192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457315920) (lf 1062965522482430002) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 113643491687329514818043960) (lf 8560090982201348735014) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10773348927599102173218) (lf 819738698689249304) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026930679425286276) (lf 123157516910646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 97865662087176) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 8560145031993947045938) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 12684927117) (lf 9372080980121890029592) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412361) (lf 1135012667535753280) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 8781587005880947834894) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288440841) (lf 3359103) (lf 3288440841) (lf 3288440841)) (node (lf 64324987412501) (lf 138546787221532) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288921) (lf 950373879980359692) (lf 6510288921) (lf 6510288921)) (node (lf 112434676557187077582389300) (lf 134153036365940) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88520954929301) (lf 13423370312) (lf 88520954929301) (lf 88520954929301)) (node (lf 139101174472885) (lf 9372026945722454507560) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876163) (lf 1540191) (lf 1876163) (lf 1876163)) (node (lf 16980599027) (lf 8560090984400371990570) (lf 16980599027) (lf 16980599027))) (node (node (lf 127005875314855) (lf 756688305382555672) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 1144014369366573110) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 134149546344456) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375389) (lf 1062953978281427006) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259855) (lf 864790088797028380) (lf 4228259855) (lf 4228259855)) (node (lf 123709085573321) (lf 9298276011418640646208) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 864780748853870616) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 1135039055815114780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 1044951121959649300) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 91270471270436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164980977407000588) (lf 16912449571) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047669808) (lf 131953475846196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 16376291444) (lf 7852630117) (lf 7852630117)) (node (lf 139104664395965) (lf 855780690384846896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 139650862661696) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579047833768) (lf 90169349013516) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244331) (lf 130854635290686) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 7600923333064909127704) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 139651802185806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 127552744914956) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 925745) (lf 622620) (lf 925745) (lf 925745)) (node (lf 102762974726248130400632852) (lf 1144027563506122828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 134150351650836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954846693886673028) (lf 116559171977244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161174) (lf 109962437656616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369885) (lf 116009617260582) (lf 8389369885) (lf 8389369885)) (node (lf 17114783987) (lf 104464611000356) (lf 17114783987) (lf 17114783987))) (node (node (lf 123708011454617) (lf 954873085252239432) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 87970057486344) (lf 6912794663) (lf 6912794663)) (node (lf 1148555360443678910) (lf 8707908134668730171440) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 11074117765) (lf 11074117765)) (node (lf 12684976293) (lf 9150512885654113337368) (lf 12684976293) (lf 12684976293)) (node (lf 131405532717199) (lf 900825483691229248) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517101) (lf 7674638246268285353998) (lf 16980517101) (lf 16980517101))) (node (node (lf 122891) (lf 3473785) (lf 122891) (lf 122891)) (node (lf 133602945163411) (lf 1144019866924613660) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023635) (lf 950340894362599432) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 1062946279820984368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 12214255651) (lf 1237127) (lf 1237127)) (node (lf 66524816023605) (lf 7822320299542938452008) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101296800) (lf 116011630624824) (lf 15101296800) (lf 15101296800)) (node (lf 136905708437736) (lf 11140530214) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11342749829) (lf 83567984214040) (lf 11342749829) (lf 11342749829)) (node (lf 5302198343) (lf 139650191573046) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 9127264264) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 127555966140472) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965000868) (lf 864783491727163420) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6510223439) (lf 9150512907644345892928) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735783) (lf 103364831641620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225005487863463944) (lf 3473791) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64324987297813) (lf 1117005965339246620) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 950340894765252622) (lf 761939) (lf 761939)) (node (lf 136905641320629) (lf 13154648132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87971199107220) (lf 14228414548) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 855787294702420010) (lf 2072701) (lf 2072701))) (node (node (lf 1035920284480454790) (lf 9297915701458217795608) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 9371954895824997842998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 639588116658765836) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 936856487249707076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111943) (lf 3162467) (lf 110512261111943) (lf 110512261111943)) (node (lf 2886000655) (lf 1080962874132037660) (lf 2886000655) (lf 2886000655)) (node (lf 1080987069898670280) (lf 1008916274136842312) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 103364025581588) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 927831143637172248) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1144052852273938460) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 14161182740) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618382004) (lf 7010555471708161441828) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1279072873654419468) (lf 17046986878) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 7379562419573154644020) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 630578718380752904) (lf 7852564517) (lf 7852564517)) (node (lf 1139548160517701820) (lf 11811618864) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31338833158153) (lf 7600878297068635340824) (lf 31338833158153) (lf 31338833158153)) (node (lf 936859236700815496) (lf 131954818023496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8255283307) (lf 93467883945996) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 134153572876356) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1204357) (lf 3326259) (lf 129756331606096) (lf 1204357)) (node (lf 57727649128457) (lf 109961363914776) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181295691) (lf 14227767372) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 97865930522636) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 3342691) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4228177935) (lf 864791188308672540) (lf 4228177935) (lf 4228177935)) (node (lf 131956429430984) (lf 9150512912042392404040) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129454063665) (lf 9932570644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801155093) (lf 286748) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170178103) (lf 9150395800859894513704) (lf 65425170178103) (lf 65425170178103)) (node (lf 1126020867216195738) (lf 1728672) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 8523817079) (lf 9002812838871671652388) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819112087) (lf 105564055633984) (lf 12819112087) (lf 12819112087)) (node (lf 106115557105825) (lf 8855301945472603127860) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 6493893499862860808200) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 1071960077219250224) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 9298023787849274884120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 139652204838996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 747685508603494414) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 12953460905) (lf 16643981340) (lf 12953460905) (lf 12953460905)) (node (lf 1098999269653364884) (lf 1144052852273938508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587504) (lf 11007164452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910035) (lf 136352529055772) (lf 1677910035) (lf 1677910035)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 116010288349232) (lf 778319) (lf 778319)) (node (lf 9372063017957968363702) (lf 93469628776486) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 1135030259721961507) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9298276004821570879540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 130853695766576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906201741) (lf 8855446045267516456984) (lf 15906201741) (lf 15906201741)) (node (lf 1071971074416623758) (lf 9150485886046581620800) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826572574799) (lf 9529917454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113259295359110) (lf 3375485) (lf 113259295359110) (lf 113259295359110)) (node (lf 1089971177395601554) (lf 1117002666804314140) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135254024700054) (lf 1071972718918615048) (lf 135254024700054) (lf 135254024700054)) (node (lf 68727597867093) (lf 11946688562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 1134999473396219944) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 134154579509304) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 107763280150566) (lf 2056315) (lf 2056315))) (node (node (lf 15369412773) (lf 1116976278524887064) (lf 15369412773) (lf 15369412773)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 7674701293364533772296) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375385) (lf 13153894456) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677795335) (lf 3539287) (lf 1677795335) (lf 1677795335)) (node (lf 3288686631) (lf 1008898681950502940) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192781) (lf 9150539929242110165056) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331209736) (lf 756694357796782104) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322573477) (lf 1135023662652096540) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 14161133582) (lf 1007699) (lf 1007699)) (node (lf 139104933028053) (lf 15973220462) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378259) (lf 16107462768) (lf 1946378259) (lf 1946378259)) (node (lf 12953575607) (lf 9297978767246163886132) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1071984268823871592) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 114360618450986) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174565) (lf 810731500911099928) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 12885524544) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 81373255860236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309861) (lf 15570796648) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 129757942218856) (lf 1204359)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576127045770) (lf 16912449612) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 9395699724) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502150) (lf 3342697) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567661928462) (lf 954863182198259740) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1990867) (lf 9372026963314640552008) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 104463537258516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 105564055535644) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7379517376979811090472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 950373881590972452) (lf 8389402717) (lf 8389402717)) (node (lf 8523800679) (lf 1044925280483213348) (lf 8523800679) (lf 8523800679))) (node (node (lf 104464343318678) (lf 1008911876090232867) (lf 104464343318678) (lf 104464343318678)) (node (lf 106115624206496) (lf 900818886621462580) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 6493920521460625080328) (lf 16443547845) (lf 16443547845)) (node (lf 140204578889967) (lf 104465416306736) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 8855337958876459368472) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644899552838074382) (lf 139653010145376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590604) (lf 1071944681774759950) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1946263563) (lf 3277173) (lf 1946263563) (lf 1946263563)) (node (lf 131954281685160) (lf 105558217064476) (lf 131954281685160) (lf 131954281685160)) (node (lf 974937) (lf 9150593983432754987092) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 1071947981517602854) (lf 1990771) (lf 1990771))) (node (node (lf 3691175943) (lf 13087604776) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 864783492532666408) (lf 35737953558553) (lf 35737953558553)) (node (lf 12986944728738600517712) (lf 116011094655026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164312) (lf 96768163708966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 1144052852273938467) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 12214435894) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 8707655911099364409352) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 855787295239290930) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 12685025421) (lf 9372026936926361485336) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412365) (lf 1008911876090331200) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735147) (lf 12617629710) (lf 8523735147) (lf 8523735147))) (node (node (lf 3288457225) (lf 3473789) (lf 3288457225) (lf 3288457225)) (node (lf 64325255864371) (lf 123151745384476) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 950357387305697292) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 129753110380600) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84628054252196339615170568) (lf 12885450816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94300641436780481776877608) (lf 9298167911833444024360) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1892581) (lf 134154580099188) (lf 1892581) (lf 1892581)) (node (lf 8523833459) (lf 792726996664057898) (lf 8523833459) (lf 8523833459))) (node (node (lf 6912663591) (lf 6715371531134182948888) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 107761266884616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490073) (lf 15972810808) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751668233) (lf 3375457) (lf 2751668233) (lf 2751668233)) (node (lf 4228259879) (lf 1144006672784883740) (lf 4228259879) (lf 4228259879)) (node (lf 6510223433) (lf 9150593972437638709312) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341966) (lf 846773496901402644) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3422773267) (lf 878301993096364056) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460757) (lf 1135030259721961500) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007643) (lf 116008409301012) (lf 1007643) (lf 1007643)) (node (lf 136905641074869) (lf 747687701855387684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269899) (lf 16644333688) (lf 1269899) (lf 1269899)) (node (lf 139650863194294) (lf 12080218164) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852597349) (lf 15839420524) (lf 7852597349) (lf 7852597349)) (node (lf 139105067180221) (lf 846774598292095024) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727649128487) (lf 9150395792063801491480) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 131954281152576) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063144) (lf 936836692819181580) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424553) (lf 7674728344649111994430) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 134156257230956) (lf 1335435)) (node (lf 128104984289447) (lf 139648178307096) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 131955220676686) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 104463000387596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 1144014369366392860) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 1080977167783411788) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 127553281785876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136316053) (lf 10939367452) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 9297978760649094119464) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 1098994318561935396) (lf 6241820701) (lf 6241820701)) (node (lf 17114800375) (lf 1044938478649671716) (lf 17114800375) (lf 17114800375))) (node (node (lf 12953329817) (lf 1144019869408149568) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 1116991671688069172) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8707529810309797806088) (lf 1892455) (lf 1892455)) (node (lf 140204511772862) (lf 8707800048277673082928) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 12685025451) (lf 1116976278525280280) (lf 12685025451) (lf 12685025451)) (node (lf 131405666967695) (lf 138555109113976) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484331) (lf 93468018163726) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887797112474035109892) (lf 3408249) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920812058490978322) (lf 1080969471201902620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974871) (lf 9372081032898448162936) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 11409817642) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 12080144436) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 9150449844055423057960) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890896033) (lf 1098994319501459506) (lf 123709890896033) (lf 123709890896033)) (node (lf 13872496543862660726840) (lf 103365233541158) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10773348921001831055364) (lf 10200776728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670170696942895236) (lf 131953610063926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 103363220275208) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293453) (lf 104465550524466) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 15906349221) (lf 810740295393411100) (lf 15906349221) (lf 15906349221)) (node (lf 62127843434569) (lf 1144019866924712000) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834702) (lf 114358739402766) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5435924489) (lf 3383707) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 139646433067036) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 1062965519932293132) (lf 8120901705) (lf 8120901705)) (node (lf 112434676543674628493180980) (lf 1540256) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520954929289) (lf 1335372) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980123837) (lf 9372062974519473537064) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 950373883335802942) (lf 1876131) (lf 1876131)) (node (lf 16980599019) (lf 97867943788586) (lf 16980599019) (lf 16980599019))) (node (node (lf 127004935774343) (lf 7822176175558769311768) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 9298086854736732602422) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 5460875833932270125068) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391773) (lf 1071961177536184382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600049) (lf 900818886352863260) (lf 7449600049) (lf 7449600049)) (node (lf 132505178595529) (lf 9372062987713613070400) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 801722101290909716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 878307490654584856) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 1144046255204073500) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 1062965520469164052) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 6567806592340562624548) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873654468628) (lf 16912769148) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 136351522422836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 5239505895649074839560) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 936845484885475376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31339370061861) (lf 7084369463003828371480) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 13422395464) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 7674593209172499939340) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260715) (lf 114362363281476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 7822284261949826400280) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 123159530176596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 129751768203276) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 4362477609) (lf 13825064988) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206549) (lf 1080987063388209228) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 747687708834709540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087250813074) (lf 116561319460892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107986125593821334) (lf 11274911784) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 116011094556710) (lf 15101305045) (lf 15101305045)) (node (lf 16577880247) (lf 8781587017975575740452) (lf 16577880247) (lf 16577880247))) (node (node (lf 123158188531864) (lf 1008916274136809539) (lf 123158188531864) (lf 123158188531864)) (node (lf 46734412161093) (lf 9371873829932193398836) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 103364831543304) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 8781695110963702595632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 11476967565) (lf 9298086838244058185752) (lf 11476967565) (lf 11476967565)) (node (lf 131405532684431) (lf 7600959383852160712768) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 96766553096206) (lf 16980484325) (lf 16980484325))) (node (node (lf 122887) (lf 3506553) (lf 122887) (lf 122887)) (node (lf 819754100241744018) (lf 109956263641116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728663) (lf 950356287525617672) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1071953479075741744) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 12215148598) (lf 1499287) (lf 1499287)) (node (lf 31339638497305) (lf 8265042157312772997160) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709823778976) (lf 116012436029496) (lf 123709823778976) (lf 123709823778976)) (node (lf 16712122612) (lf 855787294433984550) (lf 16712122612) (lf 16712122612))) (node (node (lf 15369314469) (lf 927825091356753944) (lf 15369314469) (lf 15369314469)) (node (lf 6912794631) (lf 7379562420672666271798) (lf 6912794631) (lf 6912794631)) (node (lf 66528037642281) (lf 882808890184990728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 134153036005432) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 1062946280492531852) (lf 900812289282998300) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7583965263) (lf 9298086860234290741312) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 10738630676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023080049508360) (lf 3506559) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11363716797751741415444) (lf 1135020364117164060) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 761931) (lf 950349690858405902) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 1062963872007028816) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122707067016) (lf 14228676692) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592311) (lf 819754093328646196) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1098994320709419076) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 12617859114) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322021408760414342) (lf 6715425574329711493144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 9298276005921082507318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 846754804666581004) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 1044942878306795588) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92919001325701) (lf 3195235) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449436199) (lf 1116991671687872540) (lf 7449436199) (lf 7449436199)) (node (lf 123159329751240) (lf 1080973869248512072) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 855765297222058004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944596496403) (lf 1134996726496591896) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638441930803) (lf 98967321215016) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728667) (lf 116011631378500) (lf 1728667) (lf 1728667)) (node (lf 9150688575524852891828) (lf 8560081973902582349860) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10805797015) (lf 17046683715) (lf 10805797015) (lf 10805797015)) (node (lf 175926222979120) (lf 864790089602433076) (lf 175926222979120) (lf 175926222979120)) (node (lf 6778560549) (lf 846753704886501384) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 855787295105073200) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999397) (lf 8264961083723387158552) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 136352864600136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 792710503989641228) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 8707908152260916215888) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p39245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476e1af8378a3b304140a651d7816637ca8eac6c90e65474e1aa8390a3a3134c2888530a39f1e1c8ad853081db0c3418980ed056d473608b84a6a397135c8e4c5bd0e6d14b6268846d0a59471e80f801ea38b1d543bd51c389660f8a8ddc5d9237615a28e0c10302ed46fe25a814aa37b01c40a551a98a521c448d451bb8c661d5c3bb51b986ce46e40298192a3730d9c8b390f102da007a8dbc4d108de14ba8dac523094d46ce46b88d522ad46c643788d711aa19243c551af8a2245528d6c6490d21435624590d4a3573b2476a82d91d4546a61b28786a34f14143bd480f9176203a8d2c51109aa45540a691a390e6468645d87caa33f1c6438a8568a33b1d248cdc361229e455a880d10111a9466640d8376a30b14a42889184a32f1984220519586d6063c2828796a3271d6c3ac8568a323123c3ac86bc8953122c254518f8916129a8c6c29b06fd462e24584a2a31321e443b518781ea0afa8c2c4d522c214c28c1c17701231f5c3e4408f811e000c04851818a421dea8bfc29906f545f61978378a233176488c517b865e0df28bccfb11e360b2c7e051779116172a8bac07107bd45ce36e86ed0ad145c614d837ca2df1c5c36c86e50ea645aa8b6c10522471224891516b8f2a45a632c865d0ad1459e1b39165827e063a8a5c5292295449e2678489224d20464138810a2c740bc8b0c37922bf21dc43c8822a2bb17943a15129a252215a8adc86f22b3235c46a51578a521c441b08786a2ab135429851538a3e14f28a8c787229f235446b881b06f145363248788a297143c87c912b119212bc46588710a61452638883612255451e388912aa28b0a6c1bd5143878610028a0d0550ec544fe46588c8a27b233442c849ca277217443c88d10ec544e605980711af144de1f2913590ae44ce4658836a2631d8c82a902e90b322ec42c512f8a2e44b624484c9093a417c817512b8a521d2487c8787119244a646588d8a24f12740a6912590ae232c3e45123893a216445d87d902ed44860cb911f8266057288ec59f0f29446e3b1853120ab415446451198e2e17342b4875b0cb21e5288bc13702b9445624586eb0c1a15a2889c4ef0ec5444635f8762a21f1b643728568a21b1c6c39f47d791961f5a885c5210a794426262873ea20f019407251058e66440e43b8879117d440646b881aa1ff04dc87ec723063943ee38b8796a1f31d243b150f785363b0287ac71721e71bbc39f50f182de063a0dbc031036d43be1a484db02a143b620590428b5f16bc2d684c6a1d7184433450e98e461e5a2b1c55f0ac603e416250e7917e1f3e43c87cea1cb1ffc3f050e38b0217ba870c5830bdd42ee2d290baa1af06bc86b50df8b1e1bea86ec60504c5436e2d28217215143662cf8668a1af03d41749084a1ab147c25350d38e3643462f58740a19f0e4c20c83aa905f21b441750cd8fd61f82865c3c50801432607a803b0235431e2d08568a17f19d485f48918cea2242862c097016d430e0d785590abe078400782c6a18306bc006801503c2156c16350bf8bf618aa85ec5830be1418e02184a1024122c602190628f531ea445850bb80b6078285cc3690cd142de2af8668a16b068c18082b4a167184c28350b1916622523ffc8c30ffd1f460a887af8f5e1f42448c5fb0b3218ac3c0c54d1122230c43e47798ef213dc3c043b9872e0ee2857c061098d42b62cf85f0a157167c2f748af913a22ba854c05b03b9429e0ec81db001a156411950a5801e04823f6c54d0fda231443f48998f5222623f5c8c30fd5420e04b8419210608ba851c1a9008a164c0e450a1912218b284fc54d0f52221a84ec39900ba10fc2d483cca1371904304c6070c12141a84cc1410641200e35b86fa856703a415947a38f46200a3d9c7f30f65425e1cb80450b260ed284ac397008a164c1db47f391861fca849c62f212302dc847c8970f6f21b43db508d8f6a422e459882ca11322543f1c8b30fc5421e2bc802d0371421635b82c491031ecc41480b702160eaa3d0c7a111021532841c62d0fe6230c44850818a3e14ea83fc58b0eed41f635b82e70dfd41de83b907d18fe114c642507d88d6117c63d507b868e0cc41a489cea0f30cd41a589f6a0ef11c42328459192d41d60548506a0e71adc2c186f8a0e3028c305823290771c1c39b87ad86fa22e445d881e8f5722f445f87ab0f5a20ec3e783e3096a053a2fbc8a7107517d62fb854f0be941be24584c6a0db0fa4263506b8c2219aa834d03d032a419e0b7801ea0cb0f141e381e0a0c70e5c250858f07711836307860d0a0d418620485070c1a112282fc87120bb232c42b505b90b222ec3ec50598a2205d429790578fae41564658870a0a70cf41ba5051880a1072827c1a9035608a2826c4c70f22141a428c7ad10a1412e23a9043209313d429c5047822e057a822c3c3088d410e1e184750885410635d82c48cdf1844119466d8cde1564336503f8e4a15a281ec13902da065281dc5830bd940e6152846b206f02cc07150358c6e18fc2b45033898202141ff503189b60cdc399502f8a4a13242858530a05b063c815c16d023540a6815902917960ca45c4502b944a280419289eea0530cec1978b64a04f1434234841ca04b149423984d50a69408e286852508d2408626a852ca03f026c04f8506858703d4161501d834206da80dc03b0171) (ReplayFast.packedGroup 6 0x13c2419c86909e112e643284b88fa7219c25c47a790c612e21e0c833078105ae3e9816a80031e9c000479f8f3e0002992c59b03a3068c0e8452d8a4a14b2991c4d50a5f14942975321802a0b1298fc133031d1e2e294878aa0631c2481844a38a46128a8c3c1af230d42ee0d590baa15306ac8545071835a41c283ec59120f942160d79084a0cb06ac8325041835e4102337c1ad0cdd07260d481c887630e5c1d843b7872e0eda35ec48f0d7903ee24880fa83bf06ac0ef41e1835607820eec1ab03b9076e0d581da83b306ac0ec44ab891612aa252c48b0949103e1cd840e87670e5c1d9531d8136406a1dac39707690f361cc83cc846706b411942c5835e0b12163c1af058d0afe0d782be858306bc16042c3835e0b0a98dc13702c14c663a990faa4030da490051918e3a464286dc1ab21b54a9623292a4a62f00e404353158b661d128ddc73f0e8a491438a91baa6271d6c3ac865d223245cc3a25311878a131a987c39f07bd4c363128ee4a61704ac810c4d50a4a05448d190208fa31f4443d53098bca1cf2983d1ef0e654c161b69164a607156c2f7530182560c4a251c48b0de2128a88ec72122394bfe37886df22d14bf63a992a2a537041c94d52fb827e131a97cc63323d94bde1e184c6a5eb1afc3a052f386ca473a978c2db05ba3c2a977c3f1098d4bb609f831ca27b1b4489e52eb88f61502920c52506664902858c2a30d2120b6858882ca2471b4489152e991a2211e43c8846a27b122428e913ca5cf217446852e58d7e1d12899c3bd20a20f7c8998840a5c7161c2f852bf826e057a89ec763021644f28aac7170e7e1d0c36e911890ef44d41ee47cb8a4a455443b887310f222ec45f87cb257d46be29291aea5c30eb42b451fd89b614748fe52bf89b60d2c03a85c3257d448e28e91228a63149429852df866a1c2439952dda306052296dc7070e92147436488c90ec54b6608b91168d1b1cf43bb85b30c321a3296bc46d0d214b561f7808ea5a746840a852d181fa463a967c0fd02b90dde8808376a59b206c1bd52cb8eae1d542b44839917620e2964d1a302914af631c92bca58f13640a852c58f9622ec40f8378a58712bc8a847df904e1f7a960c06f02914afe94a8150a57b18cc2b452bb8a42479a95cc2ef02b9235639b88b511ae14a446a8786a49b0cb492648019166200295bd1030e6d4ad63ec91a102914ace38d92b18dd21cfa8a6c52922994abe38d8742a55b1ba43a2525380e6494a955c33525531c2439b52a7852a073475452a58b8601cc1cf83e4a5470db48744835909620d224dc48909354a860598178a53f040c94ed25f06fd4a6e3669126a533145c94bc105224d4a5625b8736a5271f5c40e52918c0a47b2947c34706f9494e92980e5251b20e445d87bca5170ef41f1528990961ee2907c51b241d4a1e34988b91176228a942c1a905e94a0e3a185a3098d4a06411837ea247042c891527f8e2e1cfa93ec10b02ed49ee16a81768f4b000443687a4a39b1bd48e652798b0215a28dac48b236949de0378150a4eb03f40bb5273891203f424e51978786465a938c51b0166039c0be926f8fae1eea936c5f70f99491e28d924690bb21e442e47c3904e1f0a935d1a10f79499602e80c69097235c42541538a521c1c932414982a612c40a4523186ca48c2934c52124cf066429e52658c921a443c59159113d498e406881aa4c313bc2708176a4bf053492ed1a1103d48e62459238a4b711742888525080a49543dc87bf11ae229c4258875085212b42975259896212bc18952578912133408586cd0a2e127292ac0b308a6038a929c5c309ae01cc1de845907c5494643d924f904a0dfa926c29324970d7c1ba52498a4a47448af920a914b229c4525247816605f2922c7190b9a1cf2921c4c70e7a17941e652418256469291fc5bf0e6d47a629291e889470eb425144a78916148c37a84a6a47b208c91dc29306c60df291bc6e90ef248dc39f52398dce46d28ecc4cf23b147362458523239948de31c8633233d48d632386908ffb209c3fe5233868e48b2443c54d01da221c40c8806a4630734189522f88ee41128f4d1e923a148b6149837ca45723743fdc8a70ff548a6095831103ea0542913c10502ed489624591cca4471c1c3a4836322a12326399831b86362322910d13f1039470628e8103238202440a6520989b6482290fc4db0a3a122408286c7093a48768fc8732a2a314a48a8521b8d7e1dea90cc749242d47f6244810523f9485e364911aa42b16f41f152138986130418e52118a461dfa907c0b302e94416269902f0d9a4412906c113003d482e19e8378a39f14942878749239d215e28a8856a41305348738732a40f042c28b86cd22450c6e46588b686330c64262831aa40b1f7443c88d090af1d243838489099a1b1c42b5203a3861cba900c72323c547fe24491fd8d8e12728d8c4d30a4a14448d88530a3f744041bd516589f2459242bc49d10ae21744658879116e2364468872f0f0a19d43af51f9a0ba22da8fbc6cd0e6547d6383912aa2371494269850f223547ce244839f0931203646b880ca3e322dc39951efa2b222d2430c8d710c212e28f6c71d0e4215a28f5c4ef22ad47a68af837ca3cf11ec29c4825904e20928f2c8dd109f229c42751e38ea61e5a8f0c07102a1477e37a85230ef5477605980711af9)) (q (ReplayFast.packedGroup 6 0x1c1c39954838bae178c2b454818b121bfaa3fc58928fb18142b4547b90ca20bc1d3547780de51dc1a588bf0f9e0542a3cc75b0cd551de1a585bf0e7151d62f58742a8e721cc8d0886f101a04ac0a6815101fa019417b822b0562072c18854718c8e4cbaa37c1f91ef951b603791b8a8d720c43f454699f26125c73a54678cca198c2b45465a31e462c3bb811528c7162c1da5461803e517e0b780c3031951761e684c6a8b7042c746545989324dcc21154578a2641449b98498a8ab12648fcd1f90e5d514e02980c6a8a3163c1d8544f917e51368c48530a8971ad437d544986561ccaa23c3c3088151169fa8870a88721c49b2c7d7227e4d92a20c4eb084150fe4208839267d50f68c48532a87701e409a815ea5f318e497c5439898a056aa1bc03f076550d6a169433898a0572a18c5e7255950be1de932ea85b179c3a1542b8a161324230839f26d94dde9bb849ca853016c0f054278b864aaaa12c0c10851508e0598e0ea143219c85045ff8bfe2062901c0730b86480aa10c7170e851e063c0862ea83f1d4ca0ec7170f29506e30c8776a833130c0af54178e224d9aa0ac5e10ad14e0e41c88412705504e2c983b8a8231c24882540f8c861e6aa06c2f320e60beaa05c4c502c150264278874a80f04cc0b0532b873a4caaa02c5b30e5d500e1e18482a8030d74321879ca7ff015c11253fd873a1afc8c553fba7ea1f229fcd1a326594fde2608448a7eb02cc9e053f382560cdc8ec53f186da063a9f7c3430e654fb62cf866aa26f0e7c289913709354fae90e849c829f04ac194814ea7d34b9c3af53ada75a23729f3d19704594f96262818ea71f11dc9c753e38bce1d129a1d343093946fe1f283e3092e46fa9f0c515020e1b4424e53df827e1c8c1b6831ca72b0e7407e84a48957136435f84ab073a0f949ca83dea7bb1c8c1b6879ca7b702ec0ca53d988424f5e42287daa7ab014c04453d381124f46007811aa79f1afc39f53cd820e449a939c6bf24e54f2e3a48784a7930d0c0a693c7896e1cca9e2d32707fd4f0e2908538a783146c3eb883302ea4efe276841ca77b44940a453bba4ae1b3490e53b98e3e0aec35e53b789d61e129dac5692767102432d8440a763136c1a192daa75f17ec2b685c90c5a21b444553ad909e10aa9d5d3851fed4ea63a493a78e0e1e129d2d05d09314e8e9c690e725514e8601a8088a73f0d943c3539d802a046a9cdc3e5273344d424c535982764d629cbd38d21ce40c29cac4b50e5a05429c9d1ed0f294e463838786a5a31afc968443d8c1a10f420752a9866e4aa29c7c3c30885395632580c11ca94e36095833702a14e2e38391cea7130ef421453878b8e218c445538580720eca9c1c6c7270316f4901537f853a039285fc141217d4df63a4875ea6f7142c363902f26f3417c24c5377a0ba21c42985375a3ca109a9b9c84510b54dc628586cd26a54dbe21691e50f114db624d905d10e214ba43bc513073e21dc24d485190a222a29b5c139003d4da638393678e921e1a9b2d2610ec54d8e312868ea6c3135429a532b8bd64cac1ff535f919a1d8a9aec70526b716cc3a05359857203ea381c58f07691bf638185530df947c626786c70a2a1274893905d096e47c29abc40508514d5628586c726a714bc82f849ca6a304e407d534f8b5607829a6c6190ef14d2e3a98798a4a7146c08291d9073e494a9a4c7a510c94d1e324878aa68b16141da5295a342210426d929523b14d0e892814aa133074c84c533fa67e1cba9a0c51f0a714cde4209337267a0e7435f84aaa67705448d0933aa67f12cc1ee533d8b7a1ce299dc8730a694ce64378534a66f20e442085bd07ba12cc39b53358cc24cce3a98794a6634bfc3ca532f880a109a996c51126454cae2608740a653462c8c7811907694c9e2608742a617010c1da52a58c921e1294fc64906ca1e2a929d125093548c62c283b0a4531c6c3a051d187860fea8dcc333261546de4399322a34b1afc3af5197806a00e4252516d828244c602c84c6a25b192c34751158d7e433e07e84a8a17f04ec00f50a7909620fa843c3332451420e36d911491030e4c440507986764a7a82cc5772105235e22c9252919704fc8dc48c58a1e44c2461c525234922ee28b916c8f5713643d548b98a4a4162459c4cb2549229e3889230913b142c896489b88ee465a449c525236d06de2bf81b6911f147487c48858a4a4742441c1ad214d21fe2b690be90fb15dc8674879868e41e2159c1a70565209e0d090868a6b149429a42b5834e0ad215bc1a7056d08be0d2822e874f0e4c1d343a987260ea21d5c393075506d60d081b4837306840dc44298a4e10a224ec4890939126624484988a67149429947878a521e1a3c4c5290f111e1629487848f1b14a43c6442f8a4e10ba216c5270859109e29384268857149c21541b3834206ca405c82710151f0643c87c08fbb21e43ee483d90f220f23cfc8b30f3d218e462886290572314415486d918a224a422c8a710891efe45387be8fe3229c3f847a791761e9a3f7c8bb0fdd210645d88b8901322ec40448339196210240cc8d710651fe646b87f8878320641e0486b9032223a418c819106105ae436816a8f6321b43d84817913a205a3e2c89d0f89219e461886690d3230c44d454d91061532433c87d0a992196442854c90c721fc2a644f190d6) (q (ReplayFast.packedGroup 6 0x480445c9481298a0d5cada48b986ae255c2908523263230ac55388b916ed520698c91e30e420d5c4ab85210a121c1490094812b6e0cac1a08b0aab6f56cc7de55a7832e063a45ccc0d1172308aa40cb5b16ee2dd457f90e316e54a4605980e6a1c70cd47d5495786ae1d4c3be8957047639e61ab838a92af0d5c8f187530f321df430293192902255c73c81970719255e49a81a9002e0d5c8f187530f321df43029319290241fc2718705240218f405c90e304b656e4153893f12de56dc496929112ae0cac2868faaa1c70d5c98c948123c61d4c3cc877d0c0a41fcad384e302361294900863d0352005c0088721098202e41da825b054e438c043866b080211d449f83570ea61dec35f931912de4a444789549121156ee2de8fe6ab730674885529192c2258c94855b792ce25ac94854c5a98a16fc57f55b596ea2a946148c211172302aa62c5bf16462c2c52d8b2109a65312ad9d4b70bdd22e608588b8a5230d5c8f187530f324c64a40877d20fe4a4273cc7530a4639e483fc5230de241fc8c555b18f92568e3eb81729cf3568c00c8e78ab5f415c0bc55ad85963a9aa78d4f10e6d56ae0e68f3cab5301e400f55a38a461d4c8f686f12b521dda7d5c4d30b7e4adc2984f07839a3aaa781c015024139e627195a723da004cad14e77a3160482730ce771cf23c1c16d8e609cf30b6416b8e789cef3eac73b82dd1e0556a6ab7918b0b16569a903c4cd240d569e00d801d23d950a601d812089c7002400591ec82fb16aca14417382e6138c0be55a58b421c9aad1c11b003e0e5c25255a189a614c2acfc5230c721bc43bb559d8bd25392acdc50d0a5d566628684670a5d565e06280c3003d565601f9593813202e2ac8c09d0171563e26a846f00e214d48d1938cab1b1ab421b86a6ab17010402284a4ab1315742b0866aab0f1544335558583c21c842d5879cab071df4998877aa5a321048d092d0ab03068c0d38310aaff2294347557d8a1e14ba272c4e5085155ee26d814ca91b136ca4652d189b64b44818557989d6109a968d2d1029955de35b85890df555be8c5956f231d55d681a877caae70b0435d86b90f2d55c68c7918b01ea55be021811aaadb1d2439991ef0f09512e965944aaad70f0c21b8400aad3000c05c55678b5e0782ab2c0b308ca037aab1d03d2ac2065483485030796110aab0c4c3027a110c205801eaabf111c22284c30a060652757c2711d5d55762ac85ecaab700ec01f84a4a6eb19541de840526ea1e32998c75325f24cc2833d5410326064409e9066aab347b43cd55578132031a9fcd3f923b1555623b86610d55554e7cd80d51c3555462e4954f90d61fa2aa6c0a30cdd552e26183feaa9340c488191aeaa8f1b3477455458abe1bfaaa1c711239d55060b68139031d54fe368889ca6ef142c9bb553da8d60e9a9a8c16d26a1549e16086bb0d6e1dea18dc73306361da29a6c1032a4d22e6264851708d202cc29788b910e213b4419905d08424d3424e4831816220c2a9dc4370905230e09588c2aa7300cc05c5537889e54d6202842aaa670974a98c2652a5f027411953bb899a4eeaa96c63d0ef954ae3668aa0aa5314043cc55278a2e449aa40d1e30ea61c743bd94810ef94dae09e936aaa4b01c40a455238e121c1c54b53e58a7a13e427b836b27ca54861b58796a43b1b1c90e44b98bee12e2a8fc1051cbd4a5e28b812b252d547626d80712719487690e8498a95b041ca56551b881e141aa2cc513073e5162a8cc6fd1dd1545e28a86c7227744ec24e55158e123762a89c7e30f69544612d907104c9543e31e8264aa1b19247fa550b8b7a054a521c4d31485542631e825caa0f010c1dc5505a3de1cdaa81c4e10a6154063c5915ba2b614ba521c4cd09b6290a1f6c3ed098d168e2d185a1098d53fe285849c945b132426784cb1459291652284d5195d52de2c194b6a9fb3fb47d882d31e3553ee095814ca9f3468c29854f78d9a144c9f554f5873e126a973d2e721f14c1e3a493070f0d53ce39994f1a20614baa77c7070e122f72a76c4db1082468439b84b7029952b628a94aca9d70e7ca2b54e9854e0992a73c81111c1376626686c70a2a4faa5b2cb650d8e2d9a6c2cdd91b0a035471454e5878611dc20054e388e614caa70c0852635537ea5183faa3830ca48e054dd8f2e1e6438e92f922d2536e3798778a953040ca5454d9a3424762a6bc71b22b9417e82f9256a9ab0d2c9604123820a3a1a08fc123000e047aa69c469016622e2a68c1051185533ea04842ca99b1b1c39954cb8bca0feaa56c12b0da252b2989c7170f2e4c4c3cd54c98b4a0782a63c00501114d3635f934ca98b042c366832b27d5530e8c193f2a98344fc3b154bf82060ca44614831816602bc1d38831000152f62d991ad853a46b2a5dc0a3003d52e603e801ea96f16043bc54b586d64c62033d09f00ce0002a57c105295d52ce21b8484a9631d2489e54af866e47c2a56c329224d52ae1a19104a9530ca40a65277869649daa53c6bf108240c2a52c80d0f8d528e01c83b8a7df1b249f754a1855a0e2aa4fc07301c9527643d949b8f860392a4cc0c10859525e285852ea92b17843a252f38e224bcaa49c39f1fb952462cf9192a3531d248d4548f898a0652a46c0710b7a4e8aa45c7970f3649fc3a1875b0eb252262cf85830ad1521e14e8f7ca90b) (ReplayFast.packedGroup 6 0x4e669cc83dc8a9b1e8c2a647318e6212bc39c568188c616f489b567f8c8e59f63c5967ba3ca54d2800c4cd200159e617d82f30d6e0b1ab3bc19109f214f2b3ac4750a7559ce28c839f243953de26d810729ed59c632384510d1d57ee294915910c2139c9c854f58a2653d2ab6c1fb2bf54a163919284a1c71c2487154a98e0e55b2950c51b25414e8e09594a8a4ef136c93b539789b64e5a8e4c4d123914dc626d93a2a67b134c9b85137899644da43bc4cb10ed3216268933c918b1b44462473589b61cd263dcc7b19093d9e01a8f66a9030d4ca4050b5859e42d294fc711253d4d4e2859352861b0b6c1864a45948629129bdc4c926f54aa626d92a8a71b136c9c643c1872a0f02b37c3552cad58ae2c7962aacdb1d248ab55a78266569a9f8c13f27e14f8626793e0836f06840db487d805621f242bc52910ad4db6264850b26d94f960cd93e4acd741bc9a08435213a16a423d866aacd304dcaef55798c8e55e43c456678a5a11b4b32c875114a1a4ab31c19d22a55986390871d232645a43cc565f88aa0ef42134439a0de16a421c866a887b141c052843cacbb0214823513d85f60bcc35b86f88e6b1c2419b8734a247448c277913cacb701c49bf5659891a0e6438b84c6acaf1ba43bc513b8da244eaa8bc4c92a2d595646c9653a27e43e2b28c51f2315593e1a98390ac9b0e5c2b28555094a462c08b86faa0031b1c9f44fff9ffe3e5433c90009ccf398474282cb1ccd592e3348448ac9314143be5647872e0e641ff5645ab125072b21c48d073258ee391963aac83211443a5493889a524ab1fc63d06b21de2a65c3970732532aad7c50b2b5e525ab1ec48d07321c6cb1dc137098d58e609f8320ac6f06ec153822cac6b1ba493f5633869255eab18c1bb05e952ae38394aa8c0f577432086070f2958be3eb913f24c21d9a9f4c51527d212729b1c46b26c5474623b91d0ac5b147c252562b89420edaa0ac5d5282922ee26788ba8ed31c5ca4547618ec213843b4535589a64d52b14c58b0771589e03280e6ac4b078411450e5a1ca0adab11c057010d58861be91010f15587e928902eac3b16940ed561b8d620ada0efc2190b4a015c0ef5619805206e2b0bc7e9113218aab0ac5ab03b5584e0879358ac23016c0ec560f8bf618b2b06c0350115582e02b81dcac13015c0ec560780ae58162d281dcac07180404b822eac030854affc0570b560772afec04d03a157ee2b9867d0b3255440da55f98cfa57de2cc85c8abeb015c00f55f38e861cfc2e69172ab7b1bbcade54978992525a78cc5ab21510c3616b8f1886170c3425b830aabe30bd425082f2abdf008c80e55ed8af2579caf5d0890c5957a62cc85732aa2579e014901cabcb0fd484b55e38caa1e22af0c64b08b610aaaefc19d02b9564e0199592990b321463f8455192d31ee233845b08da31ea642c44f08c23212aeec6050c81576e72f8ea705ae3b42aecce951e420b5c7e455d78a461b9c8c555d58cbe0f2422055d387ee161401c83b6ab7b045cade84a8a8b3132ca2c55d18b02162439e55cf89a2115429740a181e6028400f557d89a255f2ae6c4d10a6922462b68890ab97016cac2543f89ae16f4a1f55c9a812109aae3c8dd11be213c8c48427095a14baae2d1610a61570e2f08740a16b1ac485a55bd8e3604dcabfc7412483057c776c0390b0a0fdc1da4bd98b7e16f459f48b986522f62184d1e30e3a0d5c77688b9003a0c2490082c71f613ed608292409e63134c79885349e6b229443a4f31aafe21d2782c52307713bb61ab91e30e421d4c3cc93191dda3c14ad9869b07153bb67768f05835a06a4004801706ae0a9c77bc0b904b53bb618481ad035e06a40d5892d1e623bdc782827b1dd93cc679a81ab035e07ac7984f35835a06bc0d58f349eab162c2c7877891730d5c45c838a9e67001c05c48b986ae478c390871d1e6640d445c4f3183fe3cc279acf551e6a09ec7da48b98ef21bcc45c4fb385f63d4e07a82c69e6756f4184835723c61c8438e84c10ea61e6498c920123da519c8b486050c221df43bc85230a421bfc15385ef1e663ec41638015000e56d2799d07d090607141dc83fb20ee3ecc799827b1ea556f61ab91e324025204ade55c1800a005408e55bf8006003c08e55bd8e42076a942c93f128647b27b3c159010d138e008801323d90c261ab920123c61c74390875309c61df4a408f671e863f6c184893f128640d27b3c1ab03be004c81a44e391720ac41ab91e30e421c7426087530f324c642918521250a138c0dd81c5038e0ee47b3916928ce56cc24183fb20ee3f926fbc27b1bed3d9e45c84e303760d5c290850923c61c1498c920107160aac497896b12e6250c871896289c722e4158835709c61dc417a44e386ae0ac445c91e30ea61e643bc86f31ece138c308826300760bca7b3c3570ea61e647b395b784ba54be13286112a5d3d9e45c83570ef21bcc15892850ea61e648f182a705563d9c13186110cde00648f64f67a402478c39081db26320d5cad988b90ef21bcc29183b90a421c7426087530f3208e405c80190132519c24183fb1ecd4d4e26493529ecf41dc2418f671e9609f472b5285802e00240d481ad250a1dc4adac0b904c522e645c8e79855639e2a62c357294122e61ab88b929030a9c1c549578f8621ea45cc9570a42148c28491e30e0a)))) (q (q (ReplayFast.packedGroup 6 0x29c2bedd275231d5f6640d88232f6345648c497b0afaf06bc0d58322afab20743eb9260afa73cd434857d18dea4352be7c6bf21a9018e0e98062af9b16fc1508690af972a0c0838ae8af933d541dc52118dea4842be3c3bd089a0f7a2c5c58b0b12462abe2c6c928915f0e01d811ca40b48143b257c1866e3b42bdfc6bf09515ef6bde88bea2534da489491feaf7b4624bca57bb8a2a44eaba4c5152e91533626694ccaf731b1c99f567389ae59caa13c4d7284d5ede2de89baaf6b0dec9498178af672b9c564839f15a95ec6a819390af5f0d1c1988b16af5b433499247a980fe044c0b146d7900e1ea436b57ab90ce22b2bd4d7072f4f073475857a585320392bd1c46f01cd5e8607e94ecaf3f2844507846714115e76b5b8692abe306bcaf84545856e15140dc48518c962142bcdca89089a2a32bccd55b0171011e1d791972ab6562c0235797ae9a198423c84f509ee11042608794ad4b189428e80b308d605e4a17c7db0fbe211446996a4a7af1134a17441d880a4f5c20e579589a65e3a8ffc51523fd5e4e067837ea26b44d41f157918d8e2dc2bc7c50f0a61572627583bd08aa5722a79c4d329e52146348885108595e3692788c0aeb7041c8f853c789624f1a39cc739054a5d6abc5c433098d5e261b8835b1dad437e25290df231d106e28c876509d6106abaac39d2ea91ce62de84d710821ce425991caaf0f1b2476a578585420dfa99fc463267d551eaa38a80a7b302cc9ec92a0af070cc419e834913bd5e061a38faaaeff16f43849286aef30e7cbbc577d8f86217a99fc513073e16f499f577b963a16fc5fe577785525ddabbcc4cd0a261262bbbc1bb04595dd67028db1019238fabb9c0852b395dc63929310aedf0d1c1988b12aedb465c0af576b8b160ec299fc4d7267d0c6e384831aaed304dcbb3c08502bd5d9626b8513073e126439683dcaec711e49a05761815a096a9fec3c308ea537c1fd858f27fa1dfaa2ac4cd28a95d7e23a8538a67f126442d905d0bee22dc99f47ad8f5a1ccabaec45320a15d6e40f837eaeb30f0c23a83fcaeaf0d0c19b8b5cad6311ac14e96b0aeab03f4b165753aab65c12b9bd2cb2e6d537e23a83c329be5aa29fec58b0b020fea39cc84110721ce49fe83dcaea3207c1be574f8b6608a2b5ad6b5116d5d3623c8538ae970e7435f9650a1cf136c03885bd02a2439c3985749820e44eaba3c74917e95d1638483310e655d0e2c085ecae830bec2c4913cae7f1b1c3b1573d909610bab9dc70909b6206c40f880d10824684187903105aa0532b9cc7532a595cde3be877b0dbe40d2b9ac03d2dc15cce2aa85650df55cc627d8448ae5f07841e485ab08915be62a796f8ae5b15742b287272d2d5cae2d185ecae53088c85d822cac9715741cc85610736592ab93d60b02c15c9619a8b62a7d713349f5572386420c6438f82c4abe306a4af8572180e6275ab8fd1590f15504e0229412ae3b0ecc1d8909700721614116571b8d2e1e52b8cc39f14195c5e7aa83b0ae2b49ac072571380820722b88c80d06255c3e07e970d83760bea7d9cfb305e95c2e07a82c4ae131c9438f9034adfb16f4b7e570783b2076c02f85aeae0b4354381962cae0722d4b80d159253d02a60548232adff0f1c8374423835206b412d441f883e137c21156fd853a054a9b8c06f0b7e4dc28f7d1ef239553a60dd94e8a68b0fcc9a251ff899a47fab7dc58d03915be62ac8640adef182c11956f585560e42b79c053010d43a61b490e8adbf0c5416349d9adbe27ac1a089d882770c64190813b05895bc611296c104595bbe3a48c34addb1c8c3cd56eb9efa3f3c33e8fcaad8b1adcb6256e98aa6157c32056e78c864d8aae3c405089e1954ae3878aaa6b19540609534adcb1b24b6556e3889e566ab70c59103915b7e1a1834b160915361878313056e16742a656dd866e1c24420880f20620c3c35f82b105ed4e4e3309392adb7468493b56d98ea61df2a98c25d0eae54c2aaac3c320dd53de1a194f6a727226caaa85010812176c9c956d7845a4ffc01994e8a7ff4ffc11656d580e22eb2b69c2ab07155b461b4838aad9f18d42b453ffa7fe0222b66c6bf2c7d5b2e269853110e621048d093c8a8070ffca018402ad930f0cb4454498e125122b63c39f1fed4de610a805701151186230839f26f214bab62c5910df55b0e22284490786121a94dc34325355b0602b81e0aa8b1544aa256bf83520bcab5ec6cd09395aee26d81510e6e01942d9822aad73465c0ad56b7914a2082b5ad13f2d671b243b156b18c965aac428868ea53753dc25b929aad5f0a6c383864906c65882b56c46b0c965aac4289362ad57192ca9a5221a4420deab54c47522854a1e9438736a4c70df4931830ead4f48841bf56a5a8821d92b51c89f11424564419878728831384a20529b8a264a6ab50c725079241baa5cc47507860fec20080392971218e31287608c47188c30e8862ad3f136c1a48736ad3b17442ee9192ad375a6c36486c717055a6e5c586cd18d15a660dd8222ad2f0e6424684c6ad2b122c2918753203d5a4e1e5847cad233f1c7e684191c1d5a3e25f815aad1b06bc0d5831ead1712f424782c5063d3e267c08f89092e39ba031c3c700c55a2620083fd0b0a0ee2b43c0530066022a8fbc4cd23ed5a1648e891f003d240e4828903003d5a0ea9a88510d21) (q (ReplayFast.packedGroup 6 0x643e095833702996436197919ab2171c1c1a49150b0770cec26a983b06f1465e8cb944eb213147c8cb9704b20f041c19493bca8f716043a250e5872651ea2a1c7170f3506e62a1854721ca06e2c82c5a52151640e20686170a0a02aab90ce5d1daa0b6c7644b3db0de1e72515ca2b00de2cf2515d721145563d620983d7074d20061f983b08a8b1fd43f188010a893afe09b97709d5f180411747b38c0202dc3d9822e9c5f42240dc4e2987ee63d2713ce271d7e3abc7174e279c4e09e41458ea89c4f38a41398e26b2030034002808ab1ff00340028086b1fb5654ac983fcb1f73b5c76c83811d8163e609f988731ef14140ca54fb865e53eac7ac5850be5478626c91e0b1e70dac18458f180a65832761ce5b230e3b0ac77c13f0e464f741908665215163b62ad82c4b1d7067429e53bda77a430ac74c107277a4f8220ec51b21aa594407e839d083a05cab3fc4512cfd39ee73d82d705a23eb273dce87059639ea086c0e90219639e78d8e8d05a23ec2c72cdc507b23f82c71c3c507fd638617482c2b1bf47b4c6ec4090891636e0078015018d63660be85ab2b1219b433592a30aa2464ac6bc67d0d064052b7bd6f704c9635620c95ecb1a716fc59054f189a653c2c68d89b319f255c0715111a2224352c66c4d30b7a14b4881872eb197065c0998717232902860b0815d00a600d405058c9806e631e2c381c8b18b2d8c0e68b04b18712442458120b1833e843968fa8b17f159400582c5024250cc18e56b9822a5ae2c5ec6b705815c4e1789712b177028c11958b988ba61b2c5bd257021662d642f87df02e562ce0298089291f0014063443d887a523aae5c4b1096a0f8aac2d5852b9604f40ca414589b212d40a283e2b10b212c8ac9884b163136c1a48732af9f03f4be758af86ce0e32a45c3690e46522ac56c1cd051d60fe38c87150ad2443cc1f58ab8cc2507ac54c00d03b9629e2528700b14b07ecaf34f0f80ae08440464efb9df63c3c0f78eee9cc7398c16a8f10b14716bca2e58a18ea64602c4fc3712f0640a2c4ec7110625595e1ac9656b13714342348532b133101422980c10856625e9449254b12b148c3a98776b1273a747e882d71e496246245848f0e01623e1b19346b11b0dbcc41565b88e2596ac45c0852d51603e237980eb1130d7c8b858878e461e72c42c42d085612cc9db56218caa0d8c14c9620b10704cc0cc8192b10300842b6841907b20e9aa1ed43d253d61fe1b091fb2cd961f638b942cb0f70a9492894e2b0f312bc895587782c20e2402b821503b961d607e8147095561ce09b871b2d1961c61928374b0df177c2e99192a93f0a7ca4f586d8a1e14cac10c5e10e855aae22896aaa9ff1324a7f54f589926082861c4cb29e902a630a80a8a1830c5486090c30465490e9229242a5a30cdc96851bf89b246faa3bc4db28ed480e26b9202a707132c9c153c989b64f22a32c52328c922060158880ac5f1474b175375889a4dd2ab0c1392ac1470609591c0a737132c9cd5253899e494a9a1c4cf268544ce2269132a0b3069482c586b8a1e224a9fbd3f70f3561a62e9873cb0cf0b9c35b8700963b01bc58e58658dce4432c31c6d1184561862d590eab0bf085c157585d88de5732c2dc10726a561663a483252335615e38c8742a277143c264913ab0ab21bc2994b3d80e22cf2c29c5d30e8561463a487649c7b179c1164de19bc2035471e584f865a0df2bd5d7ab0da955e63c584b32af1613635f889cb0971d243c458498666229a5e4cbc906662cd2c21c06f3085611e239946c88071794201543da87a237a8dcc075237161161dd8448b0870ccc0a85841a2e6570a432c6c30d9e2192c1fc5d90e8960f626a978ead7b134cb5e554b810a552ababd75713c60cac4fb583ba2be14d245ac4d3116960e619e834913cd176e19e834913e5173e2ed85ceaa97552c0af583781923722c1acb1b00ca0a5407245cf8b9e15a2c19c89b17d16066c0c88deb0630564115582f98065da4595582d88e614d2b13c0ad2c4d5c7eb8f886eb05716a43355829891e1bfa8b6d16d01155afe0d796beb04f01ec0af58258d9a5122b5ec50b2d79608e1a489f4a0ab41543b258218a161262c0fc491091e0b1ac0ec7470efd475619e91d4b03701940af5819a31214d299dc46f00e24cea99bc4d30b7a5ec423688732f424cdac0bc7050f2d60563a588649f570d2c7d5581380ca58da9c0c07127016046363872eb01f01c4072580d8e460da43cd56678b7a599a8fcd1f909394cfe366933ea38f12fc09a91c6b0170f24263505fa0be40bac04c04307f9571e28695c6b00f1d4cacf92ff232346448b458058b7e4aaac01c105093960060828b82afff002400d811aaffb0d64b8657fb8ea6567cb3057f986863b42b30d6610f2d5fde28581070d9a5b2aa00c70528015fd6bfa89d30682278abfac34306962c02bf9d1512fe35f541bc57ef80820482b0bc33d16e506d6b0b81b4afdb4474ba1903b0eed5fae198834913fd58ae021962aafd3112c84057e588da135cbf257e7867a0d244d957e58a464cdabf1c349136d5ec62368534916b22d4bd888bea5af16f496b544f894a1c0c8c7544da89a208a46ac70711aa1cdc270944e91ab1c1c46a57e1868e3b42b8cd7191411273619e834706922732befcda31d4e07a475857d989a65f62beec331067a) (ReplayFast.packedGroup 6 0x42bcc51539989960e7c22683bd273168de1979296aefb041403890c32efa4a42d1ac0092ffe5c129a2d34121aa59440219344b467636c0c65a31a0ae4a82d17c2192c0d638609b90d7063d3ab635b98e09d3f3ab40ff8e9eae4f04dcb935a2d8e3217343a15a2b8e321c54d155033898a40cc04288b102bd68ae356947f0d550246048814ab09304acc2446098a46122caeb86e724721d1439f83970b0a010cbff87190e2a40ac2b492cb0c1168a62ad8725058a0c729e9c03527a5689e04c901ab44b148c37391bab4473dd41338f38b44301c41de80c108b20394944842cb43f5d448f0586f8e2e61bc3a14f3b9e7607ec79454918e2e150ca488796b22f1c5cc8b8742a58f01d49635a1d8fae4a82d0dd0830e7968661cf9132b42f5854b8384fd2839685602183b28f834a443e08374b427041c9de5a1189aa4e8ad07c4d5308704acc2145ad83b658542d6879ab41b076cb0a87212665419e0ed961103b215740019066b41711dca235a0980e640b2a36c46928d95af608396bca05b144ca6d43afa316463c1d7902ca51701c4945590780e2641ad03c29900e2030420280e5251210a2ac1c5230ea6560ad02c47b2681680e14c80c1077a625ab8ac07123c20a640609714b4030304c4b59ffae9a1984cfec4f7283967ee8d194fab3f30a64cfbc655313167d626c83bd09b918263048776b3e721ac2e459f1809a166c0fa81d0ac3703a4b0d59ef8072518ac27c29f309d327664e80cb271167b6038834908e216f41be881f10724684cf5d5cb23c15cee095973a8f5304cc3d4997f02c2057424099e980f2043ca3059e787b243bacf2c10523e1678e14f8b48b3c306648a959df822e4352968c12b25a1677623a9049288d676e38d9474875315fc1d4946ba8d606da036c05b018d019e0368066b3b34fc428293dcb3af01c422c80dea6d74dac26359d58e364abc85e873eb3a71c5c93f8753283e1b643a1877d0c0a5052ce8c3bd08b210b29b7c65526dd4ede38393b68ffb1ff442959cf901e4962b2fd7d906f94c1e26686c70e0e4c1aae7d2610f0d4ee63aa93b8a76f573c32a886f109645649db965eb39b0cc41af99cb853247a2ce4c10509355c7eb8f91aeb38f1b1c9bb52e9a5d21d92b72c51d02065b92c01c517300567161a493c72c654d7e42c84ef26bd670e081833b338605cc3ec87d7234220740a480db06fd670e06c80d733830dfccdfd25d0291663e45b88bf11821f5c3e7882502060cec0b9998f029154a608192b5a56a05ca9fbd52927ed66f628f975eb37700cc04499b9801a02e2cdbc39d27e966d628b810502e966ce0cd8540b3631c5c86859afab7e4e82cd6c29f01c966ae0cd910ab35319543c659a78a3602ccbae44ab81825e920a2c4ab01fa05240a5872d028966962918506a88b626c2349444b3474d143a25657a06a595acd0c405275950ce3a2873f0b6650caa75c4d70d8e53aaccfc07f02bd6676442834724a1666ec678532b33313cc2635997b0360392ccac0bb01960654cc9c35d06f5664624b8762b31f03541bf57a380e25e8aba8d1a12ea11f063e08822b31b161439e593f8a9e167cc9f598b886e19b2982c13326095c4e2c89712b313131c1f88160b30f06bc0d58318b12f1014c4b8428b30b1c1c3c559839fd63d7c13f8f42b303145436391f4b2ff02140b0597d852a62b2cbdc2970c960a3acbcc131021e0572a19d433281603f40329136b2ef0d14082807527794b269648530b2eb1b341a193eaa16316fc8585973a2c246bacb8cb7730c7618c61b596f8022005c063596d891e0b126f4c133031921460608850814b02940634d9b9bd203246cd508da11a02dacb5c135226160aeb4d8c7518ce1b445c4405987de01641e65343898e1834c1551c78262471a8fbc70723ed4a2e1de852709b2122408285172686052c35f87c70f9a21842fb870526b64a2a26ec12b2746040c3e387c910c21f5c27484dd02ed45b698d813702ba00d438d853d285a4bac279916cb2d317bccb3c71b098d659629185a0b2c73f0478d81e71e85658634d9916b2bf05bc0c6595d800e0b1acadc367058d65667f6872d1fcd4bc673e92f11f7d536e232939b873e4e6a31cc63929b5655e32d9446b2ab178c0e18228a4fb145c93e59538e2e04cc0cc853d09e613dc27c84c7283a42740c6595183321502ca7c699322d433601195fd219a4072ca6c5792bcd4eb632a80c1275a1e12c8cc5213231227e323845f0e924d8c44f932f9096456499784b30f09652e38d831ca39f13548e75949826e0c72ca3c6c91fa165161b28fc4b287445c98d8035024165062a785a5327f1c043a0593d842e5812c9dc35d272164e61b59937832e04ccad399358142064ac99c1370e3644340ce966931d615043a1931b21ae13cc1f685830b460c7c10c85f0b2633564b838f44b25f3f141c08f7ca29b1d248a6592d864a0de2b80d70110dd64ae31e9656b2531c1cc47538b89a64e2ac93d44d06f5649635f888eb23364649e159238662476ac90c749321964561989888aa170a6ca85530583326454c415265833204fc391836d27e24c14c4190f109fe14ec263843524c9647e1a496aeb23b1c441b097f2b23701840ee59198ea61c5cb8d916f0eed645e88c875928396456050818eb2270d6c7e045a18ef61d1439f85a12595644609a807b02c1))) (q (ReplayFast.packedGroup 6 0x41442091a112be43bcbdf93c69baf25544a8890d11e61154ae6834912b210146eb472b92b612144a894b5130212341cc872b066258ec4a1472b890a24344428873108204cc269872b220a1cca395c95b090a2544a5a8981121a221443988410266134c3958737220b1c14b4b472b8d7e0e5c395959912721b24882897930ce257aaccc88510f61f0c4398841072e1594d26895f299a25e41ac9599125e06ec97e8fb2ab3316cc1cb83990b862554b2383fb12b20194225829f252152d64868707110a21bc8ac92cd8caa0d8c3c55115892e3a6a6ebc87b104a21bc425997306fe09dc13a842a935740c488a990e928b019406f49198caa4ea2464c7071192223a48ac955073e2562477c515355512162428963296a25cc005801d122a0664d50811d11de23cc4b59a9312b6002c00c8013135602e448c895f30aa031c08280c11bad23be4b9891503326a84d4994b512b615842ae86732b32199c4c086470016066400e811d054a3a6c4a288ef06c255e49664945a9b224140828944ab336a84d4987172d2e250c48688f312be0494152832f270e0dfa48ad4b512e6566448a8673130214f427b9644922b56640058019017226044b58959355226ac48a88f2b0ab24340598958ab33442cd49895b12f2250c486966d0a3a23643eb8833227e6afc4ac54d9865e69a2a5ad4b512a2002c00c819b017225648eb890ca96b12144b15387a9b2207a991c4d534ee457cacc5235b10a615272ad1893171121624289728ae315c49c34485b57a256c4ac8979090a52d4a0f89510c862434719c29931311216d5e8979090a0e5caeb895f12b214344ad845d1c6623cc99188710fae64ac49c8107248e2432719c9810aca0074b1e82c7128658f4719448592b61174295839700160e64009848312d6121472a895510ea0ff41fd88a50b6617ac043892f35520a8c91a8980b57b256c2878959357a21c43eb8833227e6afc486517b86be45ead5fc3970166669c950817309de03f43b186bf092e12a44af52e58bce4b92ac4c105121939561cb949712be575cc368978890b14ac4ad845d079e12144b5895b0032004c06395891ca96af622e83973172525c4bc95d712bd6aee19794d0b5730414a7d5a7d86ca69f2d5bc32f06be65cacd6c06f3359489e2889226b1f30d9c09f80c703256386363819d1dd15a1605699b4a273148c1cb800b003a63e4252499d933a37961b595a69b43190cc06499da2ce638248ac00b002602241cb801d0032454c08e899d122a5a141cf80711b4126766f291391339379608280b31bc96ad6198837cb5670d248c65ab1895e1e1ac7cd8f923156abe1cb800b003a58b4b2898f98dea046ac7bc2ef1f816386099972ca84b113420283bd2849399e1b698f89cc704fc0cf81929cc30db4951813f31ed24c6038806f1261118626484609c67256c2b080190aba004c06086550ce2031c0f08e329c8b002c00e8e4521ea046a722c717072e129427b95209c83399c73082cf05a6398a719ce411c8a0c0471957278e36445cb9398e122196ab62828776b5571b448a45aa982665962d51c71735465a5a48cc00b003a006400989032d0a246448a94cb82560cbc26791e100e20e7c3e685f72f8d26ae23d94ca934b0e5c4d595d713496a9e1b69318b54b1afc93f5aa3a632061c8855aa1872e002c00e962d2ca21bbc08d5a9f8e365a5ad4ec4cf2e916a6e1b19390b5331bbcd2659c789a603f4ce35a9789a6671aa74c51f2c993c461a994e89ccf398473382cd05a23c42c64c21f31916a5603a8d90b5271c6cd48c13f2d2d6a3e27e84c6a11313cc2d1462b8bf615e431590892bdd6a36c67852eac9313e4b245a8b92ae603a9edc16527b5619e291918aad9f18ecb675443a35e040ca21503f8b22619a09dc6b7317a421409d801d207d6a261c581890721688ed11827b04d23ca2d43c0cb1c9d40de05d9036b023132c2de98109af3032c6bc5569813255a4aab548f8242000ca475a8580a664040634835877a0e7c20297c7106a10a225cc3bd09725f1ad41c11702b96a06bc784af26cd69fe2f386a6b4fb1354aa15a7b9f620c047e05a7983ee3cbab81d7033009532611194c9045952fe09594beb4ef0cbcc445a75853669129ebc8dd109e4f5ad39c8db234246f2d38c81f311169be1de8850b4d704acd355a6d9b7a4f4c7435a6b80e21364197975102a169a615283612af24662d33d159311d5fb63a997ecb4cb040cce05a63823e3a1ad30c6bf0eed22fe03885bd08e2472c45e88bf0bee1f3ccf559758206145ccba5a5f80e2684a7bcc1e71ef14ee637093b8b4bb11c4a8557abb00667242bd97aab4b71c6ca165a59886619b2a85c3632a15695ecc58ee6b4ab0da4391986f0f2d694e0cd9152b4a366243a05a4f878658ead18da313135415e059989b20ae05cad26c11709511e06347874f0ea21e02d25c6491ff5692637790d4aaf34564425864708be55e2997c4510c4a1d24c288647265e231a8fbc33d23ed0c6e26686c70635691e388878ab48b47ec3c45a4386926792d20c7072c4168fe0828856b47b11e42a053758e220d949ba5345a68a1d12d09c33b3425528e8f3847b0bca457428f87450982528a8dec4d9237968ee1b696ec90ab218442a9778ae2b04acb8a5a39835606a411254a387f610042c794a2a76b130438a93b4b147) (q (ReplayFast.packedGroup 6 0xbf4180822f0fea1e7c024934f1a11070e0d288050f461fdc757822f0bf2152413387a50092348c247848d035616ac0ee856903860be42c48d12856b0b2404b8d211ad61f8468f848f091a33c467581a905da0ad43d187f71d5e08bc67b85f904ce163467685ab0ad10ad667d86b1059242d415a8ced05fa05f41358cdc9ad71fcc3ff822f04d6151c13382b5056e0bf40748cdd02fa33b2690c26d012e0b2467c8d4d01d2348468a8d1f0fc21fcc3ff822f0a8e0ada690c09705da35c4a5a87a30fee3abc12b8d6a9a3f00a40fb81b29a13347c69082ed1a1134761338d1caea7123c24584bd0b220bb4b9dc7430dfd5cce24584912fdd5c8e33982aeac5300e4b1456dd8ae607ac2cd85c8ad8f1a64a9d547d8b3e123c246858128f95ac6302866aad5b0854b0356978076630ab45c48f09220b84162568389161244be14cc399e2051c66151f3a12e5c4c8c54d5b8832356a583c345160d401e2a785510cd1357620b8d5c98ff11bc2398c7e9ff3132c8f94c7d88d611cc63e4e1f88ca5b1a70cce1f1c323fdc20b8ff8887712ec21d85069c3f5a0c80384151c3d5a0e20984191c354bc62328dca9ccb0df48808788861b4bc41868e6505b23a2ab25cc49073e31a2b23c4651889437633490eb21b9591644c862eabbb1484aee50c78e3e431ab0dc0f50239415629a850f20a90ec61d89451331957eea33941ea2b7143c269915b275157be3639778ab3302ecc07499385320a744c9406d813210dc036558982b266e49d055618d3a54ea9f7c1ab31b1235626988d4a677136499d521d853a4fba6f8c515243900c60188df0a34f13248d3555189b6643aa9ec51d30a14e662899398a8db1434a3643a980620ea2a96c4cf3391530e2bb98f488c31434230529989224a621d5c57f075552d616a961aa953133cc014f0f8812655a0a0c0371e1d018e0a08062a8d3592c009454d896a1532921c01324854e0626b9380a88704acb6e53fd8a424ff2418c393106147e626691f8a8730cacb9d53ef81825ab2228c4512d054f6638395faa43b133490e531d89b64fba981c0c12d614a6625f968aa0b3180482c5285899a6092902c4d12f6127364e697f480c701f4031514d8a4254b288ac51f2ea50eae01883aaa2231e14877d1e533a13cd63488f35292d42be0f0805f215d3de638c85a50e853cee38c85d50e853cb623498d0919f146c46784ed09d6481495048cf8a3602cc21093d9108a13bc46787649dff02cc77dc5190fae44fc950817309de03f48884ef390463bbe8c494e29dd706f41164edf93e60414541402d8ae600b4aa881b29be315fca9e81b681f30b8c07c90849bb33b9c77286751dc5295ea348fa8933b295c4ce8efb03da07cc77f4a5794ae3cec0fb81ff1e59295e7778eeb040a3bca4cec1e503d63de24adcdbd03d23c4a48ccedf08323b6a48ac5792bdd19c62cf8611035a0dac337867121d6001400c816f01861a64ab0818c90ab04fcb91472b94ae073453846678aa64c0a2aec363229915560cb9406890b1444a21431b899a122429383bd10a9004e395896300260c6ccd5895086370c6c479890d0e56258c0099aaf12be0414005801d023a0e5c749848525762452242c48512b60c6c3958963133a260438388f3121a004cd57895f020a145c1a493eb0d7e002c00e811d072e15842ae896b0cce191c48c4013890a0c6c48688f30e52002c2b2801d0aaa25e4009895f0df20474464c6c7020a3a72009c48506361cac4b1899d1302243447984db072e594435f88c90e56258c18d88f3090a00640098349066e25444a1819b31f1267648688f30e520e5c9f28951069226744bc99e512be58b4b2898f721dd267648688f3073612342909aaf0ea64a8c4af85071286145c08281652985256619b929892ab1b1ca544919a03244547fd431b82661cac24287290ac215942aa896303325a5c382891912a225548859285121a25e4a7483310a3a257c37c8dd90636133436380fd243a50e493384f9031a2564ac984191c41255624281332d2e0664394895b0aca15744c08727133a442c4bc94e912b2257c6f8853b089611ec4aa985529d537c68b2835d330126764ad898112d6191c2b0855d0cce121439481332d2e159439381991be2267488b4df18266066400c8013018e06324ced31d30aa37c248cc1990e52267427c98ea8e57121439484d30e5624640998197133a0594486815d01fa534c4ac53778e1204ac4305105a3160bc425250ef872e002c00e811b2e6612a248cc48512b623cc87791051231469e0829376923325e42b08555121a46bcaa4886f12864564d48928512322602882c8f3220a44e44af510589a656249bb50ef91e643bc4af958912be40bc43991a1090a1b1c4bc86cd12720d5447984d3321e250c35f94b5234e0d9c09f801900264412a5ac367027e006400984f9220b031c0ca50ef8d7e0e5c254890d12b2375e07e90568e571214269895b072e0e644a8872b11e60d246eb90ef00ca44142988873296a1afcacc895f07fe12a42d997a0ab332544479895b090a52d42698349220a14c443991a110de45643638979121a47649f984b712864bf44a892cd130152d624284d306924414298887310820e64ba298b1278e250c382813f20de257c94c890ca20b144448650ef921a0d2426983970a222214964887301fa) (ReplayFast.packedGroup 6 0x1d4c1b8835b09ee14f438b8b5b06be182e27e8fdb104e061c0c487f5100116a630585a902762dda305c50527e20db42d4872302761d4c3ac874709ee182c0cc8cf921be2dccbc8911a8c1714149f88371033e0db42d4813b0ea60dc41ad875909ee347486f86fd2f223fb22a4d15f06f215241bd45a98c160d742a18ce50e461d6c28284fd09ee4fc409f81951a2214e426384350b51339628284fd30e658f409b963b032a150cc37909c8c171d4c1b8835b0c1516a62d4909d23ce19aa400cfeb1c9e0a2c7a147f58b5e42ba09dc75306e20d6c672875902760b04305c36d1fb504ee3a9837106b6339440087f50276182c6764cef8e2e49fc2c1874299db3ec47e08805859a3a32305c7170eb21d6c27e84f7023e5ffc676873f0dd615a43a185a3030e524209dc7170eb213f409d87930c160b0440281550e7e1d0cb2c85a30b06464c0d49178900b1d643c9860b05821c5c3ad875309ee49fc3a18583314e0e5cc7381a919dd04ee4028e8902763f6416d8fba82771d643ad84fd1f760b5c1668f151f5e06a42c882c1027658f409b85af0ad1201638b87590eb61d4c27e970b02b2055467c8faf1f765964d478325059e0b2c7ec8f1503525c4c2c8941530fa1c042b48fd3176e20142d78fd7045619d41268fd4995f066465747f58fea1d4c1b8835b1a2a124c3688d089a2b1d4c1b8835b1f82347c68a833b1425347e68a875306e20d6c7e083251f821d4c68f8d090eb21d4c27e84f721be5c2c5dc963b06da484a68fc7590ea613dc1678c2321be5c2c7d84d158ea60dc41ad833d1f81182ec39963d0c1533d636496b311a223343e7884127913396672872306ba04fcbeb8cf5063a410400e876899eb0d746728723027e1d6467a87590ea613dc86f87f50ea60dc41ad8d149a3b5bb409f8505032a1c8c3ad966b023d345637e8fed0d92618a689c5a9079934461b8819e9a131bf47f64cfb8e8263241864cf9826e33d6b85831c99df50548514ced803a002c1cb811b094933ae0998199031d33961af8ce499cf05f47a14ce586ba1d4c1b8835b0fea2a1467289f506763f02672c51d127e250c3ac82c10eb614143a384f70266063c0cc8bb5118a485c5d98bb90e2e6a3c672918f022a1d04a7e9415318d339649f89430d7e1bac3b1856911a20f148c488931759338e8518591314d338602098c699bf13dc29e45498eb60dcc4138feb04da09e42a48f5e904f1e4c7ed47f586e220043fa852b104e067a663cf192dd9209e3ad882706da141409f819531761c8cbeb875306e20d6c3ac8cdf06420c740ea90412e1600742b48cc702be03a410a825c99bf1c8c27e832119bb016c2d781dc998f16342c4830c998b06fc77b47f5904e0db409f872310021fd43a9837106b61d646168199142a0cec081831d2e1639f265ec13f21f932ee3a98c2c904f20043fa8753104e0d7465d8cbd185a066450a8103053261c440e87d702e633060598c0e997b1fd4413835d0f2632ec9248511064a1d4cc3d897912ee30dcc8b8c3299771d4c5dd48278ea60dc41ad8bbb06be3f6a402c7170a0a13dc2d49a1a90031d4cbc447f58ea62aa2305c7590eb613f409b92af30de645ca0a85a333a9152e145827f1c9262ec7ae45498466028c7274547892265b2246c4ef29810ad608f945a8387070c6ad8d62848b15e4717862c809315e4af58826804f152414880ad004e09940248d25019641c4673402780923494122860b056a0b242468549004e152c0d987e9113235bc3fa857905220b242458d691ae655b42a383cf2e3a3582305c2c9091a1524013854b03661fa444c82b50092349412287f50c151fde2c288008feb122c6b98d6f0af219e42fd85470c5a358420b858510023592305c2910d4e35a46b9867d1649152e68c85498092349411e8d52891b12340f682b504e63512246c48d1a45151e33c85fb083218b2246c1e3056a0124692854b0a8e182cc8285a5091a15240fb81f90fea350c3fb80cb19c91fde24595d3059215e441386790bf61fa444c862d083234f23fac7f7198d15260f199051a2a09e466f448d835a123c24685488c17151c3058d11040a3432305c1f703f635022a3c0491a4a182c0f182b50a8e06b4c5487f5198e42a43fbc27919751fd62468491006e57d22a3c1e30406081c6a099050a8d1e8e24594128c1716943058203040e3502305c5a50c1633141028cc08c1701246928037091a12440d68057003e028c2d2860b19c60814670460b8b4a0ad430582791acd182e15a820504f235122a5c2b5009234940d6848d092233e42a587a30b4a33d41038cbd006e015c00f80a30c151e8e2a582b519f2078c0748cbd040e33d4c82860b84f233722a5c1e319d607ec67a9905019633722a4c60b24f1151e0658ce08a8b001411942b580923494aa680cb19cd0ace2d581dd045f003433741b9891e1234a4440498092099c1348d590372348a013c029004e33aa0e1c4151ab901260248d388373123c24896de834b123c246947e81d30844b054049856a347415a8097059201246778d0d004e03a40dc8545045d012615a8cef03620ad41588097004e03a4024826d03863512024c0e9004e025c0d282c9056e0acc2a58547045e1fd43cf81bb05fa01240ec42b58562025c0d282c91a4235ac3f08d1f056a009c07481c3296a0adc159854b0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c566a2907b068a0cb4500443d897a10f277bc71726113bce19c922c9ddf12f4306919e9d5f4f8c1569a2b0e853a26a0a87449c9b14749b24e49aca24c2c86a4e458332447a717c32f29f64684d384defa0b6430a6b9c053086e35726b8c2e72dc135ae33a960e9ad315dc01583a69acf19d49d74d5d8146031a6a2cd4513a641ec4ed4d459a8a2c3419b8b369a8b0cbc83d8b149a871a6c34e84009a7b10dc2404d238ae6080480e4d1f8b0e08742f84d1d8316131a48cc9191bdd292627684ef25d21082522d5931b891bde37b918e9487291452184c9099e2922688c46d30ea4cda684d92f1e3a0b2c7db4cf99ebe09ec7a14ce38eb21d6c8b4955899bf1644b784cc19f16393c1388f42997b000c9e84947b0e6251a65dcf13059a3c2264dd71319c523260ea83208f1f042c0818a1e8ecf00149ce44e9ae160c7a09dc78f02761d1c27b876716d623245f8921717da499c3b3813b19be2fbc3a38d1116d623245f8878f242e2fb4bcb8be90a4e13dc8f38be5077a135c28e87590ea62814081834300e263a496e814917d613a43e390df26ee2eac1b68d1c92a7040c49cc0712569232609d876712a21d644a68cdf1a7a2fba3b3ccdf1a221e3c28288c90ece25ac4b393e518520dac6f28a1102065b9461887170a8661bc67c8bfd18421b4423793528ecf4f9449c87170ece1d644b089631a3d24e63b38d11119224e46a1810327ca0dac28089530cc2682c9fb9a3b17f602ec5da80712aa21f3460487bf2ac9254e49c81031a864f9465d8bb52aa21f243eb81730166302249ccd231a891d9e3c788c90ece254c684893892a723243c78d112dca1d9c4a98cc11771254e46494bf1a211d9e3b38d1111921d6438b8cbd0286040c7228d1f02865ffc3a180090022050c2f385e5125a023464d8952997b13dc38b8d650eb20dacc6588f30a8623c48b449398a0a37945094767919234443c78747242e24e465e8767184532f668888c90f1e24e43b388c90f1e344428e836b1982150c5d986613422304c8d0845d236d1d9e081851d0e8e1b449f094ad30b6217c42c87df119a05cc3b3841719822eba49cc747242e147449c86d10216132424e935310be21643ef88cd02e61d9c20b8c0d3196282249cc7591846257c4ae8d3c919314144648de513c1232649c8d1111922dc49f28b73235e32f443948c9828624e4688878f0ea6124c464493999be2dd438b89350eb224e468fd1190e85337e09d8cdf0e2e347c5b5893512720dac2a18cf91a3e04ec5b593e516e6344466f98cb13c246bc43a88a506d6150c3218b71234e1afc239829d262a1a4268fcd1f1aba35a46b393e512c135a69f289629acf357468f8d6719be632c507836b0a861e3c38b874730de33e45fd8c1f09b25d226b3d3e51abb347c3c78cdf0e2e04ec3ac875b0ea6141428084fd09ee0d6c4a6895117da14f49338a051aba1e4c1b68187031241345d594ad17d635942b483c917d2192c0608e4c9acb277c375873c9abb04ec66f8951129a1da26adc27b1d61347e3c787471a22337cd52851d0ec63bbc4684cdf8f1e344428e813b0e8e347c5f88b6b0d921d8c46888cd0f9e2174420925717d6337c90b8bec99bf2dac5f887590ea613dc86f80fd19be06649e48a049a3f14146f28d1f16ee1e3c9f28b731a2227848d7887110e641748fe8b71197b2ddc3ac875309ee437c968970b197a2d6a464c9e116ee047c37e88c916e1347e3c78d110a0a379468f851d0e8e350c364876311a223343e788411a8a040c9e44d45a7ca283a6a1d3e51855347e28e87471a46342450991af10e244fc3b286251819344668f8d111a4626da6a0c6c90a1e1c24195847329e534f688c94209a4714146f24d2189a61b24bde94489a23347c690878f0a1e34446918a85121a242438b87590eb661bc3a18a9b282a446452d8aa508da46e2691c90d1212522c688cd111a3e34869f28aa29a3f04ec54c4d15820e2aca688cd1114e532f61b48cbc9a231e3c5538d098d921d1c88d4cc1b01a198465dc3690e46141409f92ed032a636c8204c9b867e6a523c7c753155214143c78de51935277e2c2858323151e3e09d875317e633049f2813b13be1e3c65d875317e646bc43991a1342260345dd4cc18ea628523c7c7530f1e330450a4cf98a0a13dc39f87430b3e420a660c79319361414ad34c9b82761d4c5f9478f8ea61e3c616813b27ca2fca3c7c13b13be33043c787531836030464d478f8f2614143c7812503291e3e3c787930eb21d4c282850112f225dca33819509aa040c261844308964cb443991a1029a0d0c19f8c3730422ca2660c0bb0ea6326c3308cf9265a21ec61987c3053a33040714cf988e630ca64dc6430ea633e422e8469193533e600984d502061d4c996886f10e625dc5f98c1b10964684ce8842d3422300425a8bbb34aa05341a18c3693bf1d4c5bc4827b5161522400c00701151526288889282771d4c09d854916f11e461a489f08c1714442d4cef322fd152e91087648a9315242d4813b0ea60dc41ad8ce5104e1d6c28284fd0266182c7eb81950a963cfc02d95668c1733943c8860b1dad152609d88010b52339467c813b0b523394400875306e20d6c5b18a7113be15248d74cf994e627845b9832f32e520062d4875306e20d6c40097831f8133961af8b5a900304ec5bb85a90276) (q (ReplayFast.packedGroup 6 0x189443a88a506a6598414882a731a61a4a877c655018243ba744c13f06423a240ca58e986ce0e22b30c3670715338e6719660b1b305cc93780e6b1a30d9ccc388cab19f3e2c1c28fdab18f16f41de8851853a2142b7ec4712df920167e08e8d100a0b6c8428feca8d7134ca3558c18e82057cd178320af435e849f858b186de3b62c54c51129c55c9e95785e7345a5c9ac53c0d51d71624e30d909eb0eb1c1c7d546518ca217ec2ba586386963f02c2dc06320d1615609d941ca8330db439190990266065483484ff00fe044ca0c963ab04f0db487f8723026604ecc4386430d2216cc3a0908521ae40f405d9996ad3b1774b4e9169310d60964af895d0a2264dcc658367184e5c745d9582180fe088ac06c33d06fd10be2598275085d440e8819744b00711cc85858018892004abfada2b0e895f0614c837eaf630d8c61357ada4ee12dc7d557a18a0a4a8abc8c3532da55e0632a845b31095de619f92c0ae93040c1ab8e8cae431c5c3ce56bb8e120cdcb5d56bf86c25afaa26c36109aa0de4a26990cae3f5c04c16571d88e650f2b87c36b242d5bb661296df9542283461196e516e159a6a5e8742a89b1384a26546bb05a457c8b84e898b563c648b98e88a7cf4c4c90b4eaf8bce3aba465c1992636232c01a9668a22319548884377a2ae0cbc1bb524fa7520d2492788e082b744140ad51f386a654ca882d097220910eeac593e682b7562c8f996e1231d02960cc813302b5017602e84bb0a0e10ec05243aba8d60eaab5fd1af10f62094437880d065e04ac388989d06fa09ccb8f5659807a631a68ad80113c51e3e3c78d151371583e6e28f1b04023f9a964d10f0ef1276e4ed89ee9f733d6c13e8e469f5b3eb419d8325139d3eb6586832913a53c260ef899c93b7273419d833913b52c1e26a92c893df27344f78b0717111c9e359872684df09bc7d68f0905b23ee279fc315197520164028fb084df3cfc78982d31fa107dec608f7c83cb07947a282691e4d0796133826f1ec1077eb0781f703be59647be81e51e7959660f39a78ac1f3c4c780820303da369c0ef8ef4a8df07dc7898f010406369a0fbd46f1b7a07dc6d8546f83fa51baafaca09141a3fe450355eb8a263fe2ae9d719140d55b6354859f0d59559629187550dbe1deaaacd00904fe3d2aaa9c00900360474b5f4f6f9ee639bc1668f6eaa3f5534354551b8a02575496546bd8916669215ec5670e3e007c15e86bca983002400d8120a97f68b4887983f0e7d52b600780030241527608581031419523e8cf873ea917118c1cf841ea913029c0c6547f82ca13bcc9d95a6a8b7047ca8f5443832e26daa00c2db1c1d4366302869521b139ee1b28b5a9cd304144f04cbb9cf632ec73453f78e360c829e8c6bf2219011e29180469e0700147814d0b859e342a93cc159006a046a74fc5471d3d3b362e6910e9d57624c16ec2dd05b20b6c73442dd9d0e0b747894ea5aaa6374274fc0f90a0d376614880db019e37825a4c7672056546a497c5870bdd19c645290b08367485c1a9838c8317062c74f8eaa8317062c76681e71d49062e0f581f31d4104e64978353071a0dac4978353071a0d9c15582a702722d5458c818b1dc211ac5a4413985560a9c5928ed1027224bc1a9838d05560a9c3248ee70a8206cc585413985560a9c09c8b5516322d442398ee103173b444978353071a0aac15381b31dce062c7589611110638c41428eb683173b9c683828b04fe38c475b818b047608d4c5d8dd90aa215642af85f10bde3ecc39d83ec836742dcb0a998b1d6238c4180827d1d8e3adccad80150cdd04e64978353071a0b2415582a702722edc93c86491c623b9c05f96151d6209f475b8235047219c47538df31dc600a4bd681b282730a9c15581390c922c9209cc92f06a60e3415382ab1da23b9c85b96151d620c04763995b027205b40c6998b1dc24f445a28b4aa7a30a9c2398b22a77f11cca4e9024a75f11ccc679024a73b1c8c09f832133b23c640c9536f8c8667629b2c4730d254c2e02980c702de569cc7f52e98b5e582a8d5c66d200e537a799c64b31313b1606096aa9d470054799492f925e0e041538aff1a13397468491ab21ae4ba2684cd091cbb3b2476282cb059e0b3476a8ea32e263972976d71331921d1285bc55b216d4ba67648ea305ae39726b8c4d328912d162398469168934266849721210a001c6b84d0980825c2c2a981c8925f0a9c148838d04924ba496d8aff16160e34aa082bf1a12498c593892f125a64e4be089d0a5d30a9c76c921724c64b6eaa0813f03262154d1490a8a56b04ec8745279976e2c4c58c84730c92695c770526396160d945955221ab4e13e493352178e2e04ec3cb4135826a609a909c0c126dd15d62ba90a0a36f22543165183826664d498f517986564b6a88fc3652715446616098bd0d721cfa87ed8db291d42d623586251491420e4428875114a14441a382a12f025f34a0091e88bff1d342ff8764a0f703941bd80bb06ba41a282dc469292e042c43887d7248d4136099815ea0836644813501d86b25c3a7ecc51d230658ca423c0b30fba211c9df92a09faf0dec40d882322b24624d404fd585320d7c9314fd3a342510c07e95509f5f0a641b191fb26d120b628e846b0166189452492a08c5f15dc6b4882d0c5d3d76615902f18453cfe16582cf1e49) (ReplayFast.packedGroup 6 0x28447178299325e4c648859aa303124f0c225941f0c864c641ae85210ea61c5c1bd8821114a1a3436c86e50dd2124c08f88f113c2519c0858a0b01823892c97ce2f053264d4c97835d06f620743eb8a15105a2822c97c2990e2e1e6c3cb864309ee14e422594210b661a44c9788aaa4970cbca7d91a1103e492a717d935020a133c7178bb723b70cbca7d91a1103e476ac9ac717027e0db4d4997d70ed138be717835d228a207482e9aa5295138be08284cf1c5e250c49f8768967b1c5c59e87408c17182c1b8819f2f4264d4507460b86e2067cbd0860ab2530cbc768460b820a133c28b993b325246bc8d3887110e621ec35f87d723421f0c91394fb02ca0a6c305987b06ba0d140c88b0b0176603ccd88bacabc30304af0593b976e04ac19794d1185131ee616990f1775115e63d8c2918f62fec63d8457182964e62af866ab26b284426485170a6221ecc97c825322a27d2bc2c32d2f0964a65da9917899e0414717591585360d7c1bd590f82566aeac85c7cd0d7e2294346590582162782233c4670d1d4b1619792c529f5152e14d86250a951a2e312868ab1f3145c4fa8bad073e54b2c7ad26709f233aaa5ad45f018a007a7eac63b0bba1ab2189c29909b60d241af812b0e1269ac1be8fd50f5a206c40f880d10824684189969f29f6610c0e7856f31ea52d2c69c3630e92642a3e0cc23141a1b5cc6987c106920a641bf88232312221460f47c18f825e5c1a4829918260dfc06088210f7e495460353d980e2116407247c1941a0d24bd887c13396307a3e0d7b106924f6495d829917f201c460384650f814f66bd88c2506920de440d915926d2309a9bbc0c109cb149c26d951d08b20ef43e3884b09ca4dda2a6d1af10e64684420886f22b2203438384db06ca04ac19b954934224aa4aa89391061e4f64358856f01fe1d442a656338caa114cb1958f5b3e6201abe6c33b34c959ee1b09a6aac6759ec9d44cf58a3a040c67a46d78dae3082955c64b12bf0304ce846d79846634c36b895f255606648858bb30662301c9498c24a5571b5c4af98d324ca0664603846b01660a94a03806501ce1ee48ac9929184d257ec69895f183e221443d8825322a2eca796c1cd24b260124afd8d30dae307c60382a5110a21ec412980d01663cb405d8875114a21bc8ac846716e264a46138e6712be190cbe68b2092bf257c4ae94188daf30845068c2331ea634c955875d0e12136c197812b31120a6c1af881b103e50e43d6880d10824684187969f2c6652d435885bb0dad63d6c7a8a0cb1ef0cf4b5758f59846634c9558bb325fa647c61352d3903e12dc9694f33853a3cca949d18d252620b2c69c75f17d560968ac855ca557301c6108fab184949de2df9277096e5a7a3afc75f1541081e10392aaae031c7c18e50a5806a429404555918bce06ecb78542f83763c44465d59104b91d7e3af88cb032e5a8c603875f11965c0460f895f12ba065c612942f31965c9cc9b8c2717660d7438893672e93237c8c4989aa85f3094603875f11965c0460f8c2309a650bc5d9974925e6309aba4c95f12ba64e2a17cc070ebe232cb80942f183d5c064af81972b724f94975854131a230946138bf908f22ecc3a49700ad470d5cb7a547fac7a64daa17cc070ebe0d9c0998197032602ec28d838f052202cc234999a919730843af88cb2b7263cc60f942f304a308aa17cc1f184e62a443887d710de456460380b30a3651fc0bc48cb980e3094312895f12ba1d7ca1793e51196309c5d98711016611ac324829d06ca5a8c9b1542f984a307c233942f184e1924c12915b184550be60f8467032e04cc28d836b032602ec059829d333505eea17817a8ebf1d7c550570f800666e2467c4750a811d7e3af99ab119d5bb60cd853c919f233c3af819b25d62834b768bf8ae034dd460956ed980e02cc0388df33376368a467c75f184a66cc2258c071842189446756d185564ad41a996d08c0f1c5cae88606a73f040c5b851b981663cb282ad6c309053eae312846b119d3a269c5827727511d7e5508a0d183e3eac603875f1d12047cba48b709d1363cc61391af10e220cc43791592cde4acc30c8bb3016611a43889441273d1d7e60f8fab180e30947448c270ebe2dc4a4e90568ebf301c506874909aa5bb450691af10e244fc1a9887b0f86135428d83672f22308482a846929a6189407e875f0d7e0bec0dd98d316413a26506895f12ba301c28d87172e1e0daca9097010a8614143ad875930de30847448bf908ce52045d991b91641604e27a85010ef55c061b59312a94b610ca529848a04302e4001803329913eae5508a0d18463eac08f8b71293a0d0c7434fab983e2a845069021184a63cc61391af18463eac5d995490d7e5c04b1f8c209f57408461283551542307c50691af10f61f0c6038fab2cc211a414882ad252201bc5904faba04230946118c1f15422834c798c270e0e46bc43a88a510f61f0c603850d1842119c7d58b21235a0a742d998132521634e151806f25215bb69798bb2a0432a8460f875d2dda4084b6f8a0d18462ecc8d7887310824684954938d0b66019415583532c6e2c841038f8aadbf0aaca78c3532cc1408660385192dbe634c5d98a0d1846308409583370e12119c871902129e22c8403285b32c6d41562778c2108ce189482a58d3941a308c61091af08ce))) (q (ReplayFast.packedGroup 6 0x543ca99809d0172156400181e13041464623480b32b5d17762a785dd2de145be024914109260a641bd882323123d728a0c35f17710dce7ed83731f813b3e089999e925b01245098ecf125a413e09d92a2925b3b3c827892d2f2e01241b6813f254668ec27b85050c86479c0ca80bb17fe306414c9125b3a24a249ec504f9d9e24b409f836d020a012482792a3347613dc282819512624fbcbaf843718622ffc2388e94a09f3b3c496813f06da1c8c24995bf12624a8cd1d84f70a0a1d6c2d581950cd65d7c21b831d27420ae417097c31fca384c7eac0d71b893b3e0248a1300922ee408284cf23b53ad61548fd4925b012450980490926290c1b88517020a24b4615853110e21f5c0bb8165033e4fc2496c049125a2ee2750c6bf234d396e0cf97a099bb145c8ec91252a5928b619d925093d7085c498c72306da58e2496d90f185523ce0b9810514250bfe01999010171012617f88f3009123f6337954d291123ee060997c91f30974b2c826091e720ac24988f18e2e45741b8813b283a197432c866130fa04cc478801100125304045815e91e31d0c34d869522ba1cfc00994bf03720d6c26388e9045e0f32476c00f02625172474c25d2e6a0982473d8732c7a4552415da2d0e2e45743a1987d355245540088017001206a40d6882b079a1984a0e879b01161404a038189088a02e434f86a304bd20aed549155035a06a4004801702661c5c3a19a8f283a1a5434d860b8172097a024c2ff00920dc4305813b283a197432c921733fe1c5ca51942d24fe33bca10882b0d361a649e185413122061c1ad84c7079a000c0e495328c17182ccff8013294649fca1091550d7e16cc47e88fb273223e2305d9350c1520ae34f869533fa14e2305d9ff00261c5ca16927f22aa1afca54885f104a24b4926893e80930bfc0248371033e5e841b8813b283a1984249811f033e27ac47891090e8a176447482bf02da68ca17cc19f1da1012617f8371033e5e844158673126223cc17c80490c1623b419688e680930b2476482ed05de3a8472d82991d7208dc12782511d6a37ac767860101660122498d87d05fd20ae17f871722ba0dc40cf8cdd10561afc9f182f9011e24c46d1482b899e20ac516832f177527ae249945a91e304eca0e86610026485c1ae89eb11e245ba4f5c37106b6413c4f589e11c4a0c9450149eb93d60c944ff504f8926047c73e810b22c627aa474c661002646440d48e4111d1346e38b813f06da5f5cd1d93e70cc2004a66ed92b05fd28b6267882b252e2eea305c71722ba28b43059312967b4504bc7482b820a52a442f905d0f5e21c4a7d978f1769022600880090112413a17cc71722ba124c3a293e305f2176451694910c170d743059163102a27d41a28b0a902b0cbc19689d08c172ed450781050c162c8a17cc1af0012006c0d4811d05f1182ea7d925d24990bfe305830705fd1fd6ae885210dca1dda3cec55b32710c1e38b813332a6654493384f3098e0fb499342ff8c161fd417f8306884f464ca0e4307860e208c8c4949708d2302a183c307084e0a6498c836d176e0d74c388b74884f2dd47128c32860f132428b871706e214c443d882505320dec1ae835f176e61041a842ff8fea132428b853110ea229430582ff054a11cc183941f07a3190c34885b328410c1e23982a50992145c2988875114a21ec3e19827325d0c16c26874085ff182c3fa84c90a2e14c4438913f10f60bfc2399635355204cc43a88a50f861c5c1b8987b0b520d7418282af060e0d460998cdc860f0a9438b8bbb127e2c2c183879d0e8e14143b181950d7e02ec59e949f17590c1e32196150d2216cc0f98741133a0bb479543058c161fd428b85a906ba61ec17f82a52c6a0b24d54814306e2078cc208351102a20ac23984c90a2e14c4438913f0fae1c5c5dd893f105a0c143ce87470eb61d64c9d8762860b24fc26485170a6221d44528871227e4174437884b0e2e190c34786910c4216cc3a086bf0dda1b7444e94f50ec6519c08483a707a213ac2138bb085ff04cc26485170a6221cc38b848905fa1494c3d85a905fe0c1c182830306ba1e9c1dd9a8f098e124424784ff058e561468d4cdd99ba0c82cadc0fd02bd1fd63fa8c28b277505497a47f58c1664ec14c837102761c5c09987f506da621c87f83212632656cc2f96010e82435c826595b86e20d6c09d988709262dcc0858e6f1e0603d409094290cde010412d47f5976a1c5c099995b0fea1c5c98c835d05320dec41088a506e2507c3219aa90e7e1d0c36c87730eea16cc348844b32da0abc127822128ea4134b158e19181165b67608f7d1a56060c19299570c1a24eca0a595b8e2e0dc41ad87f59aa61fd47a1911934f5655e1968325160964ee305993b02661c5c1b8836d06420a64c208cddb2ae4f7473384fd19b9655e1b681330b563c640ee819500c213fcb1d58418e2e04cc1b6832130e66aa40ea995727ba1d6cc209192b2af61ccd54941906da43fc15d871702660c84cab86ed05c6435ca33815f2ed2628c10a8d28b2af1c5c19090ff0e826304869985f05c24274694963ab2772ed4b1a8c2d322a20743eb882d18115d3e060845f051e039434881cb00ca5d3ac97c4c90a2e14c443d882505360decc8a8ce51c4a2eeac26c0fd309954fe27f818c9c5f13e40c64e25821654fa305c60b1c5e) (q (ReplayFast.packedGroup 6 0x145c19d8375103a207c3eb905d234249f40b994a92a5a47640a489650da53b7e7478b7501df012429f88611d1e30d4934875d05924acc0778bb69d3719247d34e8f8a7e218488593c30092124c1b89269289a047c14d8edf06c619247348cfd1d1e3a6c1b7818734b2659a76fd2692cb22dec5de8a170a2e3b7c249811f067653441ba881d103e1f5c82e91a102e649f4a54952d23b205244bd86d382ce1b4c0949190a9a304fc38d837106ba39b43a1985f06415136430853f24d20124a264861a9a201244308c352f5740bcbc2c87b2caf2094ad7c36322fd4e1e19d81052fe60de425b9386a9a330a4430c8610092145c14d95af06c653449f8810b16e556be617902f10e21f5c5bd810b2cad2186430902f10de456429f95af311e1c1495855af90c20a6c264853f0092145cc93902f10f611cc14d8875114a1f0c374835f177a1c6c3a085b30d223044146903890ef1c6cca4486190c214fc0248133185e21dc928d2b317694076277920e9d7311ac9484969915a0c7a430c8610092145c4b48eb924a2283a75cc04910c258e44b4ca17185e40bc43d829b104a0dfc19d8b7a90c30b2429f875d0092145c43089692b5e0414267901d1d7240bc437887110e61fe48ac87d720ba4684a96839306c60a6c324988f0f1212dc387870b09de1d440a597ab336a068c064828e9d730dc40cf95af0a7e0a64bc2829906e20abc75c8b22af0b1ba48698bfb08e25df4604501d809214fc43089692b5e0b243ae8bb5205e21bc438915920ba4072ad7ca0f205e21ec412932786c6451280ec5172a5a0e4c267893d264d25a61b8819f142e133c08286e90a2e2ef461794e310f620943e1896902ca534c6084969853604fc0c7818d06ba02ec1be965b068a300c8698b2a90c301244309917142d218617e853f0092407414d95ae81df0d843888529091228444b28969099e4f641979a3702561f1c3e491a119ba20348ac886120ba15ec187989d0b3a03baba8c10b020a27b2b77c5eb206651d2b2ccedf142e4f643e487d72caf05cc0598c10ac630dec40d881d22b21f5c82e92613562127243bc2a50a2e0d8443b94d18992649a43bc36105fa0a9428b8c09016611ac43b8b23309e206c40e882122b21f5c3df9157252213bc032995b02e921de3748359181206ecbfe8fb301fa123c38a84c721a21d041dd8bfb0b6621daa26c2a5289a285c95986e913ea46ce290836106b20dec3bd881b0e8e46caa26d91725661ba44a1893f0e7e1c6438a96569d730d1475c501d941e40744fa522f86b258c280ed02f10f6209443887d710de4564bc28a1727de455c4f089d124c21ba480e4e5f82560cbc91794d106c230ba327c32f289914fe29f8c330a7e397c024864f186a0a641b1837b103a1f5c72280fd2a7b491c605464fadde30d44b2896914220a6408284f106c669141bd86c30ca6193c40e87d7227e05cca9e80b30ae945be14f916e8a7f397c024853f2cb230ec9af93f0acb3012450a8c3b2c7304149f8545da4c2455a734c10b1cd114fe92e853ea6bf03f4722526faa7e65aa416d95f003d14fe72f8049054a145c1b8935f0a7e61ccb1e930506ba0dec40e87d7105a304229fc19902660dbcc468ceb017613e40b2853f089605840ae806501fa03949378176a6bf51749af82a5142e13c435f90d3180611c4bbe8c10a8bb285cc8b8bbca6bf285c595810526bd0f8641c83e09a5734ac456528d88d6132c03985c1073e4a4494683e4a4e749cc17948bb853261fa456c4c70b5e646a301c36328b913c628b88ba81df1ac426785290a2e1224bd586d50ea222b43c687ff0c060adc07784f0ab5f0d849ec832f2ea14d7e1a2806f337e463245dc8bb26be52a28c8c071106145be1a2806f3381397e0248e5f232256bc61995af185a40bc437887522b2229461d847322dd56be88686bf0a2e56bcb77876311a246248178c292b5f4abc88686bf0b6604dc28b95af205e227443d887501fa1f0c45282a508e616a4348828d332d56be88686bf185e223ca44d825118d46460249191186601246168c3b1776145c1b085a8a32346445db8c29205e21bc8ac966d186946468c8902f10de45642ae902f10f62094c8a8bbca3234974617516fb11e46b438285b30e8543de1af917e9cbf46448b78371033e0124bc4871b1cbe4974614902f10e244fc9e7888e9cbf285c09f8371186a067c76b871b020a522472f86bf05c21d1418f985f21ed3b7e0858edea2df31ec02495af24ba45bc5db55af977a0dc40cf9929142d550e196919aa983476c5085191942a31ec38d8c2d279e469a63dcc7b142945be3a4916f06c24642a4fcc0328563042a44d1a7185d42f639f90bd0e85517628b86d130f252c29f8c29b06c6476cbea837aa7df042c96253d9899e6ae2929c12b065e494a9abd1db176d4c9e1b18649268e1e24387870b0ea25eaa962c32532393de67bc960aa4a31324928525d8c920d8c3a49a74a4a30a6c1b19926a45f041426792c4a3b719241b19a74a3231324aa19163065e293a8b7ccb3321a291a820c3bd089a212c9ab4f5da0ae3032496c35f0b510126496916f24ca012497e916e8093012428b849318563d746068c37232221c482b80b309da13bc419913f2081475e330922ea2df24b48b7804903320a647608ed7181a093c8eb41e18c7a0d640dd82a92a12) (ReplayFast.packedGroup 6 0x2756b1c83c091e70d1403799bf24751f4e0008a1311760f041b1829906f61f4c40e48bb800230da405c4652ef91f4e00085170fae417489f88f32a5a614420c8c0c8b9b49cc17a457187825eac0008c2a878301240008c38859f1afc2304245a85a4f8c38286bf225503be38c87152d9d00060778001078249a40999a2d3256091438d910d255e4574a1686bf0db216cc167889d01fa057cb059299063e65ac40082c4859f145c167810b17f630241c9c0b311250b3e5828b91172a01cca6d4245809203bc00083c1101664acd1692690ce60dc488c836f0726076c122902f10f620941b187d31f8a3edc08582cf225d09161b182990b9a3eec7ba8ecb1e72093c1288249046e2c8c7058fc31e1a3d6405880b303d218046dc824502b2042c73f4393809203bc00083c106e20dbcc959119101619cc0f185e7285a4f8c38286bf06c622ec8178fb71fe621bc43881a722b241743c3878b29ea1d443a78599072615c245dd26906c6275445d49f18bce40ca4eacbb5064a0a641548f74917749a45b9480bb25649a4405871b22ba30bc5bd810b293d202ec959a2d24d230bc45d81db16f6202c1b8836f16562ef419c89d4917768b4a1693e30d7e1b945bd810b26a6112c22e898112fa4ed460e47d38fa62bfcc278b5a8fa70d845ad45cdb2ae2c4c19c8b6287830004077849307821734099819924ce13e40c6995108f24bac87e80a5286a6a122e6c1330332499c27c818d25d63914a0380532c1a4f8c1778ed6878301242e683c10fa630ec5bc810b27de44bc9e88bba8fa71324712978f10f62094ad78b7a878330b461787d3078117362e697ab0b9a1e36616878d0fa70d8c14c837b103a44fc9e8888e8f1b22ec5da469f8266517ca5a926f003d1736024869f1876000407780490a2e30bc264978f10e221ec3eb88250f861c6c099829922fe0d7418e83210f1a22b427f819521523c642ac85cd31761d0469282e3050635323c6c1330e360c74b1e987303c6179c767878d0e8202ec174999708de60ba34fc0490d3e1f4c61d49d5839a3ce23e9c4c900921f4a405c35f17791f4ebc7887b104a43dc5de478d82660654834816524ea50ea34fc049185d180eb67825e878322ec3018b62877f47ec966408985525642028cbdd039a2d42000c0ef00a2022400092bb141202ccc9589e10216224c503400181de014404493c308f2112c29092bb09260414000871b256604fcd2d83b1023e023c1e086bf2952217c3ef9247020a0efa1e0c013248a1cf42ec869f0eee13f4965801124850efe3398bf7163e01c414f8d951b2663646c7863d046e365c82c8d8c8003012407783bf020a4aec1e080b3000262d4c7c43c1a78611e422592bb175e04ac5fb928b18090efe95d83bf2566696c608878d34be300a1dfc10525760efa044c0ef00a201241e08a1729460224d2d871b0e7e1d0c35f85b30fa628e45189a0913b91f4e28b8493111e1e86468885d2be90226a5180890f422854405881513e9022604487d2878303bc02483c134b62754a51871b279e52a442c88cd111e303c60099771651275638d8c11279e02cc08298b529510f0607794a3009203bc4ea89f10d7e0f024f8da3729522164466888f17752756a518105077f0efc60848ef899652c2430c5e523a11f4ea5188610fa628c44f880b30216224e6f781728fa74b943e948619472279c47789fa9017145c8ce89f9139e0e7c232829f108e4a023d0ca3913f627543cfc7492a85022628b85e727c61afc3768743345a02243d087d3120228c405984cb073e1194a2b879f147d1f4e28b9149111e27e4468885d1ff11e8651c914913f51e7e23c93b48f1b2e4ccbb8b088c9b491c5ea43c181de4f8c08283c10c9a02cc0b987d9234221648618b0f068a4b02326d16f16210f06c9093d9065e0d8400091a1168e207c91643bf816605cc3ec91a110b24f648618bd080a303bc02483bf00a20f0432687a10f3e1c6c817887120ba4c2426485170926574c24d810b0f191e8635f86e9320a22723cfc9f527de1e36c9589e08c9b014450743c1942e014628b8493020a01441e0902f10e21f5c82e952d0c7a64ac08f8e9902e610641b1938716dd16761a2923a878301441e084cf020a19342ce86bf2952217c82e87af10e22dec608949f2dc60cec2f28c1d02920194a72459d8e3604142ce464d8e360414374859da612527a2bdc075029246844398892878304145de879f182101460828c2f32560f04028871b26124f8c6048bfb32ee2c8a1e0c6bf2952217c412880b0f5e2dcc1b1833b05be05241ba92c1036201941488e3d164501465da8c090003133c08285290a2e1224d1b812b27b20cbc388836124a633743e387c90f5e1f4c1c9857b074a20348ac87d7061e6274ac0817724c21ac4028859d02d2059c3c68001269219341e0479f82564f641978cdd27f21f2420a95a2877f012407783bf2f56012407783bf10c230b45078bb50e360d8c27886bf26122fec3cf881d22fd1e7e082905d218630221dfcc3b10c2285c08284cf185e5e3c8d38bbd10e221ec35f871b027e1f5c4129309244e05cc6018165332a0a64413412f8f3e1e8409783bf0f4d218617e886118f66484b3688df231240bc50748619cbe285a369c2991fad14fe28b963081df3a3c29f8861009249a461a80ef2ea20d8c76f82991422)))) (q (q (ReplayFast.packedGroup 6 0x45c722461f8e2267d22a4c4d9294913b65e999f917ad137628f8533111e1afc724848d93be1d121e4d8db20790ea6c3f9356848b301c28d83610f3e09144eb42df8fae44fc88992a0816b147c29c847923ce147416f80fd020658b45c98b99173e0e7405a42df8a3e14e423c844b23ce0b7c1e483a9068a0cec5b49a5b16110ea61d48148879301bc0388b4134b62f421d4c7c923421f5c40f81730c9a0dfc0599a5b33c50b7e19783c919062e4c64480b3083a05cc35f87d90fb61f5c4048845103a0b7ccd3924d07510f26095832f0a3a01c426c91e125ba492c3e387c909da212c3eb8173016632720b4cc8f016624e205ac0b300e21364899406b89b24d0422581030a3e4704a7d84dd02d2059c3e487cd0e0a1c4c38687d70bee35940b98e49016a1afcb1786270c3e10649a4806b07bd0176000848d0f1a0f2402e87d3247203f4aeb83970dce122c09988150e3661cc3a09a2520da4fc42a48bfc902b48e407e9057239a20545d74549af0a152240ad23901fa0d8496289352bae0e5c28885a9344a2dd23e9c8fb079101761e48371033e20d424585230dce48e4aeb913900862054ab787672ffe40ac00780f1031a017491c80fd128e4b143e989e0902b48e407e92b3102a251e6a689f4902b1f4c1b087110a2216a4bf98a112862205241ac3c9180e626c5068c7b180e626c506887b0f8611a437496bf17660a64948806f00e22c848698bf887931d744d28d1b0792307c91c80fd128e4fc4d128c28879320d43ae89a50f060dc40cf8c1f0916148c37392392ade1d9cbff800f02da03c4aa0818d06de0176063871b098e0f2402e8d652595346e41a8c1f247203f49628b72906b49443ae89a5183e363c197923901fa0d8441a82a506ee0df4277881d0fae483c60448358a461ba44b091bb18511e3624680011a361e342888d93106a395409986d306c62eec14c871b324e12bc26883bf1802555460d4e558da60d8c50a8b79338660ea6c9cd1b1b2614fc3698bba9b2715d46c94835906a0d845bc83251cfe303a41ac83530b22dba6c9c64f142a193c41a8a088f1b1e342464bd58676040c5ea4d1b983e23ee6039785313523c61b08d9306f520d6c4d892d20ae21c41ce80fd227e649425446d386c61b4a0a8c06f068a0542415c65511f515d609988f08a67595c469448d8002123429985750ae2346caeb45758ae230ba299cc272c6a4c641b68bb306ba307c603989b10f62094c968b70891b20ac2ba88350a66144461d8bbd221a1afc608989b346212344384533905615d441a853306e239541ad8e5e9d1f626c82b9a31125a21c407e84ef073a44fcbdf87629cbf2dec1af832505fa0dc41b78fba9cab6a6468dc39d182224b6059989b346221c42768833204d23c637781173532057c77687448a6720ac2ba88350a66304241ac82b185e15d638b883511e204cc588813b0aea24b468d987d283a485c330835d17762d6c5858bb11caa3bca496c8f10e2e04cc588813b0916131cd548511053224b41b697d7310e0d4472f8c0b016611a45d490573336305c07e80bb0866558c03f92be9cbf11cca71887b10ea1f0c4529826925b14445db8bbb1bde2eba2bac71711e204cc58882fd125a61f4d0b82fd06e20d6c7a18575064a3f02496cb110a220a64496835f16ea30ccc969927104613448c48bfd3172555460b48f186e2067c87a9788906b20d44788d1b176920d638b88f1106a04ccc3e8b1132ae0a6409d9217283a0d74321866106ea206c3fc8b2311f6305241ac963141e0cbc095829906be0dd441a881f0dde468477b91e117f52c4637781172afe6a62478cc2d117730a428e8def181120ae0008c27000222ec72f882b1a362eca415ce5f162220ac4784e7fa2c2626a72fcc0701661444c4d88710fae05e461290b51841395672a88229753030492d45338166146cc4d905710e203f43eb8833227e4a8427684ef204e0e7425486bf0dde1d8c5d4810314a9113e22785332a6d382e14c91b89bdf02cc85a96a49b731bbc99489df2451365e92e8c209b27206c40e91590fae51726c7d1cd141d3636197929f220262226a6d1af10e21f5c91c80fd24c2575c1ce86e7028644e429183630c9e24fc8d78873107221bc8ac84d50a224614c9387890f0e0d1438284b323761d045858bb70b6617ac33f83dd1759337627c81652fb52f56bf88bd498f721ec4128c7b06f20cec5b84c7b8f065ec25ead15106f212dc257925e972b19549eb95e29723040c9624b47986a192c60e458b8916162c84d4533a81214ca588dab7141920d693f86eb10692c3e13e8f5e960b09f47a14a398886004a4eac39d219d25c61d684a892db52745b848bb8002307a233c62508cd20d609d941d24fe1b6c4b091688fa70cbc461457596b6073457f45718dce49fa29fc71b21e50f06c5189308093132c2268834800315c429f926900020f041b18049270e284a024c00100922dda29fc0490ae2000424983710dfa0d6c3e9819932e23b52024c0490ae227540cc910b117501264ea83c10e9200041b185710092145c0cc8a39222e03f414c837b348a14fc40d881d0d8645643eb913f26ce05ccc28870f12e225b405985fb23b615d251cc19906e262c2518c361177127560008a130fa60f042b88001020a0d644798b27037627e44ea8c3093f318f48a682a92a61) (q (ReplayFast.packedGroup 6 0x25760008349054a147c245929306fe206c40f884b25a225742de8baf17ee1c8c09f906f25ee0eec602864b08be52624aec84129da5f3c3984947ad5e0002478c51f12723042423c0010e0e14741a4837f249e207440f913f1082614433a969e8f1b0d24d20435180020d243648cf5020613bc7268fd9116e4f1a000c3510002017461146278dea0d64c5043c18166146c423837486a30f044a3835100ba189c885819912ba30e2313c3c106a2147c933862687830d444a3805d07824504478875320fe442c3ae851f09160dc40cc913920523f140c481831c8e141c0548f5b0f1a4aecd1a8e4925fe0a147e7478d878201741b882990f1923c63a9835923bd1e368148fc11efa0abc124823704a2093c0f18f131eb63f34707994d0af2180405996450fd1189e4a383c106a20174313897f0f1a0a944eb86f52fa2594407e839d11e226924ebc3510a3e0f0402e8371205224e460649a580ba329465a8a53016611ac19793c1103a0df24a3c05d186e0d4428f926700ba0d441e08bb92282251cd028299142669ac5ff49478a3a01744a3805d1819268617082e321a90efe06083be92ff28c461c46278782189a4bdc9df0bd925b694499d6927302cc235851b231a211e40e88230fae211c9ca8172878301741e0800118450efe32a8363053256bc1df9a45103612cc275973c87830174606805d127230dc28d83c100ba251e6f78c308783251c1e0495f827e1c8c1b692a3347614143ad966b03290f061a8805d027e122c61c87232f2e68141e0494786a2147c49c805d06c6257c29c844b05320dec40d882322b2251c651855d1941251e28d8351128e5d54423495f80ba303449c8351027e257c07e962d21aa0e7435f851b06c6017414c80b333f256bcbda881b103a208c2779159227e211c3c3876308ca1c1465695551921257e4b683510a3e14e48f3844b08f2257a4b6d9e106a124e61a8852b00ba000449c87c1195e442a49cc05d12724bf461c493986a225b4be8893912ba0a6402e894712f64c9c8ed881b103a45643eb84ef311e4a8425b84af146e41e45cb497b949a040c5d2496d9272257407e894692bb0d4402e92bb2ec625b407e97d112ba28f40818b9c92db0d44290853908965d8c95d895f80ba0a644ae8a3d190e3264038927092bb0a6402e99f90caa030451b91251901251e02e93f1186124e6934835180ba0d4461545d98caa257a1a8c05d0002308c02e8351177243dc4119189313630321a8c05d127230dc1a886d318710d4602e85d9128e0db44b9896f0266122c827835121fe24c49ee82bb0b5e13dc3ad86f78dee15a24a3c5d9022e413a49cc05d0a4624e4252839d125a303249cc05d11f703f47ae488f8e4a602a41ac45d0caa48d240ac655089d2026aad958b04bd0c1e20283068fa709ac7af47cd8e4604fc1b697d72d391e7e31a91ed2e351e3602e8c308e270e641cd980086a31c8c09b836d2fae122cb1d9643022e057c1a88085213a50622ecc7130bb21e348d7887b104a0174ad78c388f1b0174509471380ba284c2ec837100ba067c14c91af10f6209438997a10c4d1c4e17e832f22820df2386c359206a4842313c05d1771176602e8c2a87d31c5c1f486ef0db6176230fd74b10c5176638b813b22d514ce38b95d12bb91376aeb83973449123628d8c0688735d24b3643e98dd6176439e4307889a4e2205ac29b20f101ae8b993e280bb000402e806b060e02d21bbd5d70dce14849e1871b027e41bc6b283e71c910c1e9e192392bae010c37399a2816b49a405a92fd25662dc461397b117aa283205ad269278602d423c8307180e004ca0f99190c8638cc4d040b5a4d202d498c835d2c6a2dc414c8a0d02060cec1ba881d0fae05cc0598c06860f4f0c23c852123ce309cc958529141a2dc45d98bf90c3e304a05acc27016a2ecc5068b9116e102d637480b4848b0d841bb40b59766308415291b280d70174000806b0332454c05a4059833204cc28f96b92102189c245871b353e61cc88b931b20de044434f83ef31460164c76831e816b0dc412280b518490916183819922da68f41b7988d002665bc98240b59b2e0c1c613406b80ba091428f806b087202d429c847918760f8660799f9183502d61f08a1518664fc407e8103016a43521f0c43918750ea62469328816b1bbc5bc406b80ba091428f80010a3a10e41d491e700d61c6c09f853f1aca41bc72483bb0d7e02d429990f8816b147c29c847908960a6405a8a3b34022902035c3a90a3e479c21c84dd0a3e14e423c806b142d0ea621c83a90e1a1d24a60874907c20d8c8ed8bd516e90f8638d813f20de0eec37790d52ca248a407e839d0b660fa49f88bfd2b5e01c426c83e1103d1c3621c851d186a19366f78c10875319343a48299075119363268a16887310e428f91e735421c5c87a8d65027649fcd1a86db22d510e628f848b0e2e14f487a813b242e1e540c181870c1a10e428345278d7e1072035c51f0a72112c8f3897b177a25fc6088c03183a02cc293841d077a01ac3778b7a8c9b2ef461a832f25263042122c001184a000402e83710c9a091409f870d06b6047c4b68e8c8e1b696c38d94a30e7e28ac0478dc519920b8c4b4424586e22834122835b023e4e7c7464245848a5e5c009895d22a909166138bb332420912326c001180e14746f78c208c4f) (ReplayFast.packedGroup 6 0x260498282993325176e1a885db135e295414c862780020d240828517099a4a741bf84b7024e04a440e881f27d61f5c82e91a1252a1b2c0b98bd702920f6441845db97f2285a1a8c0b500ba301c05987c102eb04cc0cc92671be613e40c69593280d05a6717926682b7000419e80b500ba056c38393bb0f8249a405a8001067a056c38393bb00ba1f0416483710dfa06641ad97871849056e0ad926900020cf416480b500ba0dc437e835b02d21b347df416986e20b241ad80b5180e02d402e86d705921bf400081991daa1b24658979732a24bac654844b3406322a0adc001016a01743e084cd0a2e495c90398b710be216427780b30f5e233460896b3181e28249d192fd175d04965188a16816b6784000816902b6647c1a880b50c4e30440ad81690a3e1bd48c5839d2fa2046407e9aaf02ea00041a480b308d64f044be881d116e1f243dd91712af6554493b903906ba04945de8b2b0176616a0bac351016a189c60881690a3e1bd48c5839d2fa203f400083490e72300a0adc15b02d2176c605851b12ce00041a4851f06a202d437a918b073a5f4407e9aaf091602cc39c8bfd094605d45db813f27722286bb892cb0e1905d600092d10fb2236c8f581748e7301c423293fb0291176e05a835102b6189c61a416982d2176c28f8351016a1bd48c5839d2fa203f4d57835913ca1ce4908861914120a9423593f50f76228494886932ce201942d996a914151ce625183590dea122c02e8755128e1ce409f97712be24b2a4f2c1690bb623c600083632dfa281a39ccf53245e32020b4c351016a189c50b40b5816a147c0008739069205a4478991f13cd23c61a880b50e7200041a4851f16de02cc70796952f3105a605a81688e7302d44f043c1ae121dfa05ac739020600041e0851f016a0cf4baf8e870ece32f4bcc8e0f018e391c15280c92f991ce600083c10a3e0cf449c8a088783056c2ed89e50e72176a05ac00111e202d41e0834913d21c1c45f8b6c93d3056c1e080b511e200041a483510a3e017465189e72fda383c7e585bd01662e3a4f3c939173123c605a816982b62dd205ac00107820d240b480b52d5e23c205ac00107820d240ad83510ea64bf483f8e490d7e02d2478c001069223c24f2c9fd186905a61e0815b0e7227f40b447398206000426d815b06a24bf45db93a30f921f5ca9e4169820600041a481691821176e0ad8a10878300040ad83c113da27942de89e708c60d4428f805d194602cc2ed950b13e5176ebf68e1c878368d40ad8351355e147c24583c10ea6442c29c907f0902392436f94670f2a1e6426091ed0306062483043c187820004c7b85da8783176c0ad851f146a28bc2328001067a0a641b183c08bb7000419e815b1466293c2388738816b000426d998f20624f1c05a8bb682b70d44657800113f60d2419e835102b64bf4bb185db307267e44f449fb86a232bc4fd49fd86c62f524fdc51f23ce328c4fd942316de2fdc081807134d927eea118a0882b7147c1a8853908965d8c000815b06620d24bc189fd13f61bd4059841c82b7147c1a885392ec6442c8f39aaf09162e443a9959f1c921b7c37a98bd346a328cc0397fb266245ac1ae8183031247b428386150896301405983c11bba0a44067825f0d4e35f410f815a980b00045048baf17ee4ddc6024b9186a22e44657c6f52c7d2e4628f91e719462e42656d3d332112e4670780b318222dbc5d78b911411328e28f955b01721d9c88a4ca180e201cc4e84c9d8066562264cc519265d32460f490cc90a3117c4284c898dda570a4edc37113b5321e2b68d6a99070db49ce4c8186e23c5263dd9cd0001309ecce8000984747a40004c218046348a609c4191ad10b9e17396c497f3690c0004bd78a2e54b2012c02529852f462b998a4974b49240004ab38ebe2aca5cfc4771e1d2e4e442800080bb1ca402e4b718cba196433080130ad12da6a0f86590cba62ac009910e828b135c0a24b41803a62fa4d5c4db13552c862ad994096131b9ccb24a4d88e24e02520c75329b928f638c93b49477114cc4b4a3786da63ba506c1ab20cd277e15299ec889b1134a7549d78b32359a1a8c35122a525766c28d9b019e35e2479c51f04ca097404e979886a306641a84847a03e5e621a8ca0d0002211c1a889d7142a136c1a4870712ba277c14c883b0f5a0df42d986bf103e43548d080fd11e6052459480652eed28364eb895d1875275e4ae8a0d13ae00041a497c1103a3bfc6084a31aa4a300a506c95d00023ebc50b49d7b1a600023c8cfaf00010d464ae835113ae303c4ef879093af257461d83518002275c1a4835124462dea4ebca1706c60004383851d22561b244f0479180021c1c3c889d722a220742779a1c8f230cf43c849df86c630ea4ebc00106f2482c3c8495d833225724afc0cb1b152576423934108966814339895f12ba0004198851f05320d7c18983c1141125769a0844b0a3e257407e9197222a2ebc4fa80b32daa360a4aecbaf13ea02ccb6a829931b1211e0cc88468e73000428f8738908f211c508884712ba30cc0008349244630d2423c847134a2852423c95d108e0004c8f8c3a908f00041a482a52526211c608495d92ba28444ae8c3312ba00041a48c0b01660a641bf8efb103925764ae8a1512ba269628e897f9bde28224aec51f00020d244ae8939181d))) (q (ReplayFast.packedGroup 6 0xd8c37983788f37000405a89af06c60a641be881b103a45643eb939109de1ce69508c0881db496407693c71076201c2b7909e8de7000405a8363103645649b48c2c8cd73c6404090688cbb0cc45da43a589165bfcb4984c680bb017447884ed074a0db40998723064219ac49c865d07491b2e3a392a2874b24e45c9887b104a000428884d302660a6463d87390ea6251c5db847321062c2c1d2835d0de603f45d78e0b27b6534a1d2c00109a614445c9887120ba0d6463d91cd176606ec2e682990266308c1d297672ffa2eb435f8461175d0e962398c7b128224f414c8b9310ea2294438905d0002144426980fd1ea64d4c24d86af0d961cb45d786930d22382c30e94d3074a191405e80bf02ce4d22379cbb708e624fc4a197672ffa2eb44bf86bf0de61b84c6694670e0a1e6a4a3c359127e250c52081e106ba48cc585473998f624fc4a1829912722e4c43d87c3104a21cc4208871227e00042888133177645fc39c835d161606ec4a38bb3352e5cfc07e87472ece2eb44be8bb7302e60424bec2a90bba338a4a3c93f128604cc08b90471d9e5d9c0328079175a11bc83d493982764a8c5c9887b104a000414c8c7b301a2d6a478c05d11e213b23fdc1bb0ff65a62478c8f10176382c60848f18532000428884d30266649c1ae819502ca68c4608488783760892424c0bb23710176276805d02662124443836d126223c4335da3b254616ac27e85050eb619ac0ca843f2c7523c6276865d86da43fc15d9987126204ccd1d92a30cba19845b88505038e0654aa68f1900b60aa447846f78eb613dcb2181170ded23c600995570c05212602e904f110d017644380b5176a212427688f11272000402e91cd0dae13341988709016a0a641af837d07c2206c40f86bf101a210439b85b306b230a479691cb16462fec0dd97fd010a500c7d985532a0d24e6276829900020cc41bf881f1082206c406813306be00041988709016a01746148c2d1e5a472ca668b2317f6597436b48f1853223c405a8b7300020cc41bf881f108202d402e92850dae148c6148939181123c6000833111e121260008947066221224a3c0b5176921264a384ed109258fc8e686bf016a00041af829907c2133460f4849928e0a644c084ed053202d40009923103e210440d880d06be1c246168b23299a0734a138c1f24b22fec08b897d0d7e30248c7884909ea226c60a4947816a00044a389af867a0cc45b14947816a2ed44788fc106be0a644a3898185523df24a3da0d1f8a3b447be8f3d031208dc7dc48f186e2644a443c0b5185d212614c835f00021c24060925514761ee425a97108ff76084ad445db84e61d3c44344ed800213b438387fb0bb62e4cd33886e8ff7176c5088b9310f62094438883310de456400084ed0e0e0d8c9c58ba527224b349198a1513c213ac3a38a0b13a20d6431e81bb05524844a99950f173e02b4ae990271411189e1f685ec89db13b450b80b50c4d1ce61498c268c4f0dc472d45db816a283a276c0b50002283c442887b104a648c4fa448dafda56ea092c517091902d605a812485bf18dc81a948331c502d616f92690169056e5b6997f15fd02d60008739323e1ce427680b500021c1c3c182df02b60a641b188f113c25abcc478359068e176c46e89d1027e1efc3fd88a50376251c50584750c4e28249fe846b29791ce6424873909da02d402e87c117fa00041a484cd0e0e0a641b1962110760df460b85b3103a0f0c23a83fb20ba0e745eb484989da284239cc0b500ba1f040008739069204142768707117e01c49de8c0a8e730f3c27688f1142113b639c884905be02d402e87c109da0b7c95d8a0690930b7c95d815b16d91ce639c82df016a01743e0884909db5b34276484985be4aec05a805d0f82145c00084cd14125c64059846512ea11e450583bd080a44cc828883f10862124425883910b220949c497652f2525d67fb94371c351ce605a805d0f8200040ad8975073e278408283490e7125d60ad8b6e8f234e14d0a80a4824b0b7c09292690f2125261289a608f230b7c97e80010bb60a6405a805d0f820b7c3a985210f221afcc50877704a23df23c8c001099a13b44c045db8662608a092c2df24d2056c05a805d0f822dec092829905be14846088a170bb6202cbaf8c028c4f13f428087572ee219a4a2345db983a2d1cc4c412585be02d402e87c1257658fc35f8001142e04141a494a910be1ebc09244ed8a2e176c00043e18e120cc43d642df8c4e1e441f086270f220b7c02e878306e2056c0998199311a5cb42768ed087c3066409b82df02b600044a4834702c2057401a83e1165225dc4bc99e916f1252609b8b79181e0f8488b80b328be044c05c8dea89db04cc00083312f5e05744a48b671d9e043ca5a84ec8c4f1e4405a805d0f820a6431347918f220b7a4a3c64b2e9d0d46238938285bf0d4416f82990c4e303c05981748c4f28544ba86268f43117cc6345db820a0d242ed42df85be0d443d080010d8e02d402e894692ff2eb45d885bd34dd1e865fc85170f4225fc50847a197f200043638517016a26bc95184f70e8e479c3d08762935f2fe400086c7099a0a644c0c9f512fb1c2419888cc8bb7449c25b93ea85bf30ec2ed82df06a1251e09981991dd23b5c95c86fc85bf0004363851705bd2336bc6873285bf304416f881d12fa) (q (ReplayFast.packedGroup 6 0x149c3628c2d128e03a429386c5061510eeaa68fea861730bc3a49a9d0ebe10ec1b3830b0ca625f41c4465386ce0c2cb69871b027e0c8424584c700c20c74cc39a930206050c32987bb067e2c8c375876721ae5c2c07a801f2b86157c0de86412a651bae3758e6e8f7739f407a898486171c6c09f8367063a040c88686bf21ae03e47268e87032a1eec19f80bb1646696cced830a887730bc21d89891da110ee4c08749353a1d7c081897f087626261948bb4887725840a18f7d1d0e10ec375c29d185110ee2f393e30e861bac24f843b12c640ac0778eef0d4d25fe0a1897f1d0e32f47b38b2300de36f24c0c2a7130225fc1c38ed0930b39f47b9811b24f200ec6db80d51c1126061538fc112ff0cfc1948b1292fb04e419f8ec8928f03a429386c5185a30bc9d88c2a908b04141c9483780e232b46de412382461d7a362c19b0286694ca2d875e8a4f03a436285270f351f6e078956e8a4f23242938001106e31a42678103108a2f3462a80b3072605cc62487d90fb621643df94a90d7e434ca518b3918e60a8c0378eb8908b040c00093a30f921f5c0b980b318a920de4038749353a1f760008bea8ca346849d1452780022fcc4038527027e1c6c83787490a3a040c000865112860eec28e800118a23bfc059883702e61f6c3ef884511a61d8c35f9651073a5d7462d83c3188a591c26c91748ca31c6c28e851f02060004d2d91e71aca392435f8e4d0ec61f2446887dd02e602ccbbc8b2e8a4f201c28e80010a4e19444a1cdef17cd19460008bb718a23bfc46c91a88a4f1d2428e851f0206050c00086730a72479c2258479195a328c32880b302e6360c3ef807111a630fc29387628ca31d240818001187a2f044c28989189a13643888651274524f626791228ecb62f4ab846c581d2232445086c5276205ea362c001171a31e463b86c90206393445b87c92791194628e87c70f92456489f8e4d1dfe1e143b286c50ca123c63ec88db2b9d03a607488ef11e2283c49e83571aa6065c89087fb0aaa0e4415381392e0e4bb4cb14941852e62b2478c0e911de23c449e8197026625041b39541345221541ab9876928330ac5b994ef128230bc4a1819702662ed46148bfb06ca0cac94f88db1082203c796997f1645250e5da8c29065647bc94f494186ae065cb7a493d81d223bc3cd49398caa114c060967c91e303a450788efa4d266ac32e417b80022fca074c17b01d2283c3cd819706ce4b6c153838e8ff70d9ccc3947e814359340504653854e22b2074c7fb01d2194c464c00116d503a632980e8914f0674b9399328ca7067409b836731a26a7ca748b4081d300045f980e9100e194c45040e983320d6c09b871b00b24c6c88b9943006a3c0c24880f5063e25a4590821501d202e4b7b825a914300045f846538332194c1ae916524cd201e0008bf48ff719740cd916709f25bb20bdc17b0ff6283c5da8c2f185a2dcc3a4851d06ca505c46c913f21f21d9435f86c9185644842aa9187100e30a43128c08900f4f8c976826e8ff705ec3cdc00117d905ee3cd87fb100e05ec4508bb717762d6c0ce851d0e9244848a980fd24421d7cbdd835d0da212bcb2a9346914305ec40388a116f239ec28e8749282e236489f876516ea18945b748a1826606741b288a1186666cc2aa853d253e112c0328c0f09f22374059818d0f7e0a7405d80e0914314748a994170ebe23643689652907723744529363181905ee4038b7b187606748a9875f0216147461a99b30896304431280b3149205ea403c133033a63acd1e966309f2063487e95de8ff71e6c0cd88070336285ccd991530ebe27843fd8a09142a284423a86252606282a329c6c90ca5201e50b92eb22a61d7c4f087fb942a23bc503479b8cba1ce61b798f48de700045f7465d8002281215ac2b50ebd194e28e91f48bb70cac9dd44ed86ca451a258c7251191048e08f8122862b128c450430b9852596c5fd42f98cde0982113c1bb0552089a05ac1bf0bb901767f58ce71c9d000605a837100ba050c000834905f10b7e38483310e6d06d635f86c7244a1b5a076c87b104a45fa02ec05d01da5e145c941a7873e409a096c5990ea2176a076c05d09da02d409680ed06160d8c9dc91cd0002069c1a382c90e0e04cc14c8c1f12c6258459184cd0a2e0d640dd82df036a30a46ac93472dfa23645fd905d2ed25dc42e6903521ae1de20dac75d0ce618f41548f8d1dfa54cc2bc85f903690b7e0dd8359239a307c266896112c60ae49dc8707026612c461493472dfa23645fd905d010a5da42e68ecf21ae0c543bc995507720b7a258c1bb06b218f415482652a12027425842b9821e0ae49a844b183761fec18a81d3241a0bca185c001016a3ebc61641a7825a000438380b50de6473460f8363099a5abc14c87ad2d9a30a2096c001016a585c0008707016a0d8c1bc9151103a13bc3eb873881db000405a865d01da02d41b1878300020dc41b796af05323dd41548c2881db1e6c16480b506c6000414c976f01da0d645918bb52d5e30a431e837d103e2104a13881b22b24e443a787510e8e6614321880d0e0e588432988a7039a12c409693c7061620ec35f856f034e0adc3bf880709ea427c4cf9a0b134503b61b1976f06fa206c8ac93910e9e1d44cc29369103e21044068707169e2f6c4d389a9114e073432980ec8de7) (ReplayFast.packedGroup 6 0x3092582c03304723d7c24382a92d0e022c72780571609310e35183f9090d309e7c5823f1ebe309c4a34031882600c261ec46918fd309e7c5823f1ebe099c7a1806d133d195e78d86571b89309633a95f6984719cc351869d1fce3fac1ec95f6983f3c6c6e286570af2371448a87e9113211a42398239012b02543164c1d88d202da5fbc0c91c9d03ae6e280eb1e3637141e7817d0a563f547f283f31fce583c0648e4f2ac23fac33a95e888233d7c2088e4f1336267a208c27104da3d0c2088fea97a33e2c70980d91fc921a61e78b950aee304c41780d9074e032c44b8fe5012e393c4348f5e8127304c41788970aee05f429583a7190e024c7f595611c9d2e4e2bb83a7012e2cfe11a8f5e83f72f440fd87e910d6032cafc8e4f1fd6266e34b953a862f354c13f8f430506085485496111fb60c5c2d7488daac2580459f43a7805642341d3486987f235cc7f38c871fd520a65fb8dc4903305f429580c91c9e558411d8ed71fd63d7c0c48b928caf07f47e041e99e36371420c80312c1e07a47a180c921b6393a314ce131f1605f429580d9090e3f922e2cf8b02fa14ac23f9a87006e014cac6821f0115104610895fe87a7167c10f92e282d7384c075c0d51f1502563008f5e804319cc6e2817d0a56035c7f286a30d3a3fac010842508fd00862fd8fe70b3215b46e2817d1aa235540108fe1212e3c6cb0789152bda18acaf487e10fce1fa428684112afa13441e9886910d621bc43986570b8e1c1c3a487a7103203ac04a816a804317ec2cc856d004210641ec9881133620a441790e510d2225c44686570c5217242e287070a1e082436094f2982b07c47e04c05812e08ec7af4bf98a56121c5fbc0d71fc92f6e13c8fea97ab105c20a8fe933de3f82350c6a11fcd2ece1428fea975b267c7af4ba5831209dc7ed4b9985063d7a5cac41708323f941fa8fe097270a0c7ed4b91936201c452f4b8f855e0e14cb1813896db3f840128fe496c73d7c10d821504c63d0cac98b4184fa393a59fcb051c9d2cee21b906a84d3313c631839f188505f60be82691545298e5578aad172a2ac2134ca631f163b5c0cd8b3b03123f6c5b381d7347655341348f5e9677298c7c58ed70332393c59d80cf01962cfa59dca631f1611ec4d4c9a91fc9298e76b81990336298c0c48fdb16ce075cbcb92a3347613dc34e869b23ce3f947f398b31b8a0f6c5608453157d298e76b81991c9e2cec154808f1b8a030406480d11c263f9412584790d46583c5314b3b9c9e412c0608a9e948b26ec03989b0946702e404e87d293cf01bc52249df83123b5a117c22f269d05f60be8aa2891b2a645558361150905f65528b411dae354c0be89e71676123409f92a334765dc4a3c448d8336075c7ed8a3503ae3f6c2468a3301823fa4566862514922b7a246c0c11561075e5b18a9882fb3b5c0cd82af0332075c0c481851fb62d9c0be92a334761c8c4f584f70eb610dcb358fe72ebe3f94340893108d63fa410a8abf2ed663920becb6702fa2d8c246417db3ba55340be8cf883af3b5c0cd82af0332393c82581d7027e3984a3489df1fb62d9e54c89e586c62aaa4efc35d13ca0d7451989b7153a3fa46a9846b0c4a3f9429b888f15521df43a3875723b624a456592c913be2bea4f2caad13722af403896fd1b8a2ae411092ae83af412c7278ed703360abc4f2836f1fb60a3414082871fd63d7c7a180a921d6075cb9749e58332066c2468b6313ca3f6a5b1c35f15092796148835d14663fa44f28a498a425b624f2c9b713ca189454d9a6b152928ce519823b149127965459a6b157d12365438aad091a26e4038948d13ca371455c90f519592d0614e8f8a967f3714cdd8e12967719b47f58b218c92282a0b4c13302d1184e30998ba962709b47af4a4f943201cc4e949a981b2034c06d89a894930a147af4a4580e22cfa520d7b7138d123629098a1091a58d43738a751477047c3c78e8c891b2ab455b848d157128ce1ae91452d6e28ca51ac1891c9d28ce30c82a51f161a3c0c482531c9e03347094a31850a393a517c39f1535282e57b864b15c127f656b839f159527eeb008f4280bb099c135826d00b927ce55c86c7156527b619b8fc08a9714642a549e98d8e2a824f3d07709023f924f2caaf15762adc5598aad0c4a0e7c7f4976b1fc126be28c98509353393c5228e12934f02a485949a39f823c6ccb181fd2c0237124cfc26d1fd52626000851b0a3a31524c2cbeb17e21b1c5f949818e926a724bfd8cf1dad228607a9428908f2dfc1cf8b7c86ef00045f4430b8916211a15ac393189103a6185837733562dcc074830b06ee66ac0a18357056a2284c32836706ae3f041c5833f06860a9c5a648a186ae050c450897d8c120ad2450c8a11171251e1358e4e91730d5c7e048a1868622e21bbc8c901d20c2c1bb879a8f7701c40378b2c8dd701bc59d4527917e12dc87343ed8302410a1bbc5270206050c3758377023e1eec38d93c30e861cfc35f813f19fa1c6c26383bb07da16cc22588a091e30a7474d48a180022f945f584d900e244d4a5447bb868622821bbc6eb068600041bb8bf08dd7040c0a19a63020614840a18e870ece5e64362ce0f0002194e0598be68a4f201c0008bab06ca040c0a18001175604ac194871111e24684aa891d917e218245f5430b81d2149c3628b7301d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa241818feb069e0a1c30882c905b20b5c1658e4f242e3fb47468fb1030a19a4336888f1d590256339804d0e520dcc0f58e131e863fa42cb8f1b17263f9c2cd856d0b8e222c436856d004202cc11a80948b2f19cc3948021000215cc7f382ab0d4617945998fe508de2cb2026c37317aa01347a18417852208d47af82af174a04e2026cf4306e607ac7098fe91e36098cca687e10fd61f9c4178bd5009a37145c78fdb05123fac1438e4f1ae63f9420b8b451685013678d85791e8601345c78fdb1f820a241818feb19224c9414385971fce393c2f78b3b0b0a2db25eac1eb1c260dcc0108001055602cc59743739e860dcccb18291046a3d7c76b82af174b09ecc674373b2c63d0c5c983731fcd2e4e34d823533052d0685186f528252c163c789e294d304cc0ca41eb847207aa2e2cb35000229a218bcc6d00022baa0f5c1eb1e863d7c1258b8f062d06460cf819083d708e412599830d361a747f48f431ebe3c6c7f38fe503d6171413e8fe12b2a393a530c05f32d128ce2c390ac93f7330c69d49a988e231f21edc9a913f63ef40f38f1687ab0f547ef83db1b7d0f561ea83d71b8527ee4fd89a8946327344ed833f144927ee0f981eb1e1515ce2cd85730b8e553caf349a99e823bc40ff8f36911b18449f6400b801622324cfd47508ee004c8cf499b81a238ea2a2d6e10a8a23a248ac9cb00e22b2a446c0190171055e0ab84c68aeb0a742ba46db8db61cfa40cc29911191b0640c86c0911b0a5452e487f8b3e169c3a148698ab664fa414c5872155206606d80d51c2115fe2bf8dc101a636223f9c2250b565bc23f1c0372c451f1625e84fd0f2905a60cc81688f6b504c1f993408d8335fc06c8dd08d43022ccb5808e8caf353c6a5849719e118a61e784808b8b0f540184599879e0ed22bfc0db019e392a2bac299156d0e9e13e83a71c9d1056316908f218910467af82811fb50f4e11c8f5f168208e47af83a79dae062418bc27b1fb500a601495132bcd00a601490c4848f436c518424180a6022a0dbc3f9036d07ee6b9834c834309c4aa68e4e82fb036c7f2416b84ce3d7a012cc731ebd0086010816b049a06847f281fb079e3c6c010802502d6094c7098029180a05f460e87b50fc609047f08eed1fce15cc58295e6848315fc20a83a683f70084012816b04a6384c0be99ef17aa3f8455f846d07aa1a8456841a1804a05f4295816b004208ec7af888d1fd60c5c518416b9f1626a4012816b00423e2c0be852b048210420b5cf8b13523c6c7c58025004205f429582471c2605ac1e783f91fce15cc0fd416b82fa00841238e131f1618a434b8feb0196393c5d28ed6804b37140b58fe5004a035c7094025804a094c010416b9b8a009401082531032384a012cdc51f160094049c0d51c2500967c5802102fa26a44cd8dc480433fa40128e1300423f9420b816b0126068410d8a61006e05f423780cd08e62e4c7278ad11fc25bcca0990a30aea0aac7e08ad3068e2aba0d0c0251fd2384c0108fe5082e098c0be846f019a11cc22e8abf1c9e2b4456680a3173e08ca049c0251c2620a4010c16b004a384c7f4817d0a5600846218fe703423c6c10d80372bca3f8420c8a6107a60f3c04943d38116015c7a1837383e63f020d0c17d0a5605ac0108c431fce00947098fe903420f3c5ca83f501263f820d0c52b18863f9c22584870ce61a747f58b050b3217ec0d0856d00ca6534af495ed31aa1f843f484d11fc22264435959b00721c0c43f85c710e63fb441c86c107be0e5443341e987e6425a010c0251c2637145fb8dc503d23f9c01080eb84123f02010c02103d205ac0be852b2ac23fac0758fe71fd215b41e78c2511121fcc0b580251c263fa411a96031ebd00860b580251c263fa40be852b0042121a0f4c0eb1b8a05ac0128e131fd205f410e86a321b62fe47a183f31fc2106460a8a6081d700947098dc502d63fa40be80eb00422fe2075c16b004a384c7f483cf01d607a47f0434d84e2393a0dbc69907a505ae7c589a902d637147c580251c263fa40be852b04ca57947f088690b8a121a0b5c02502d5027e02d8d5c804b00947f4817d0a5608e41258f5f1e36012cac9803316c602e417f809f021a3f940db834d1fce07ac4fd8c78869b3f940be8eed07e23f84221841308ba2b320dbc46914c1043662d81b68097092c78d82391ebe0a442958dc5183e008c7f28657122a1f9c3d8810d1c9e012c14082851fd61a7424383cf00ee050c76b98cf033d04361258f1b122a1fa4435857904723d7caca95611fc23fac611827f090e3d0c1e790db184a3f9a012c0252b26393c0198a331f1500967c58025047e00f40868f5e84db251c78c81f9933e3e2a086c26d017100966e28fe91f163c6c0fc89150fd221ac3f3882f02fa14ac12e809d017200ec01f8e8d1fc200947f2810d1fd60d347f3868331ca5b740678f4300da393a1a6d6c7019e393a086cdc503f224543f4886b0fca205c3e2857904e609e47a18e4f021a3f9cc728c24821b07e401190bb05fa3f0416b8147069a04341b990c11f6131e65d98e4e98e7099c7a14247848e3e2a136c099128d091e29582471ebe09b47f586972a76251a4cdcf8b0a56033c727899b1fd609b41238f5e98b7310c7f38b0583fe3f020dbc2391ebe15e46218fe7160a0f3c1fa8fe1111a06dc7f587e910d6) (q (ReplayFast.packedGroup 6 0x13c01086050b5609d4135866904723f6a018c04f00ba3fac018822f9f1600848388b1280633fac0188e4e80bb3e2c010838b21b20da4117805d1ebd08e67af8369045d013e11c80210476013c7af423984723d0c7c5802104ce41c47af42399e863304727802104762c3a075c3d501d508a62d590b92c2907ee638800115e507e65108337178d06de3c981ee8343443ca4740eb9fc637041ec8fdc80db023cb79803907f50136036804d01d505ae0599528821b0e641cd8a3880db01b46ef40eb9c7603347c1406d9c02034c708405f801a531a026c0d90196392a025c6c11b56380406b8f82804b4be499940238b1251ea010c0250046008411a8f8b0096084411f8dc48097009401182b3004a00840118feb0096393c85485593175012e11a803184f23e2a010c023004254bc0108f8b1fd609dc13c8fdb13be393a010cf1b0062008c01082391c26009410a8dc52a9a2fda010c2a7004a085c7f38fe91fd619d410a8dc503c6008c0108001055231b411c8e132bd20f3c5fc4031804a008c15980231e363fa40108feb0bf6017c0258fe70cea00c2025c0250046436cb568e4f1b8a08e40b540318472384c05995ec80473fa46a98025006219cc011804b1f161a0c7f382130341012e01180310ce63d7c7f48d53004a0a44107804b1fd6580478c8dc50342393c7f3804d01d604e414098ce809b083c157404b841e19cc6a9867503423f9a011c25d00960a9c78d8025009608546e28fe9042e3f9c61087e70f6200c433a8feb0d023f9401181e30ce6098c0368e4f017e013476b404b85220094086804b0272098cc678b99036e3faa02fcf1b00be0092086d7230061012e02589a31fd5012e7af8fe90062009433a82471fcd00c67af803100960a9c7c58391071606244a3404b80963d7c012826d1f15012e0258025021a580478c8dc51c9e092c0b5c0c91c2504360128f5f0062012c1558feb021a354c7e081a11fce08246e2960902d6582a0d0c58703425872025c25d1ebe3c6c01881f91fd6268c0188f5f1fd23c6c0fc8feb004a58041558b4b0096098a0fcc02500be0436148806182720a0cc67405f9f8207f40ff805e80633d7c012803100c2083c1088f8b1b8a07ec1308e4f03f201b40be406180623fa40108001004a098c12e82150552012c63640319ebe00940188f8b00c23c644a3406180622eb47c5405f9fce581c6e24031821a009411485ab2c023c640ee81db1c9e018402f8fc11b8a00840008d53057e2cd40188286857f371434e80d11fc908a61148f5e850f08247f342299fd63b5c141828503a328d47ed410d804a098c08681b78b565c3c0ee410d9e3609741318fc1055e00840008fe9004a5c3cb028fe70d4a07fc086804b1665068e2bf81b71b5501de03b8d9e83431694b02806114c105ae01b80570fc63afc04540318b0e65a2012cf4300623e2c0b58031004a3e2a027cf43052209ec4bf4031809e0a9c018404f9e86013c7c581a102d609820d0c04f1e8617bc0d0804f044a00c2027cfe903423f9c2b68f430b36068c01080010062078c1148e13050e086c78d8fc1329a1f843f287e90552098c3f588af060619d43408feb1fca35cc727804f03a20bf41808fb10cde005415f82c705921abc35b8fed0e8a65644ca98930da90c0eca687e9113215b42b983170e5a02ccaf686310bfa446a143cf431b8a0a1c1d38b3e850f08a470981a11fce00847f4803103c63c6cca687e904c622640648e4f2a9a3fac0598c8684530684018822904722d8a114c24b045107ee3e98f8a834300c40fd8f8b0342384c132821f01aa3712138c19f1dad06860fd8f430bde06847a140938d32024a0fdcf43006208741108dc503f6384c15482630192393c06b8fe501263fac14489df1fb507ee1e98f4283df141c053866e836f266c7c140938b3e2cea03bcded019238aa026c19f028601dc1e78486806301347f48f431f1600c47f381ef0126068401b81b71c2609845e882711c9e35cc1208feb079e2e544eb41b79f160dcc0d0cf8b04ba05ae13882730876393a049cf8b03de166c04982731fd60dcc0d040939fd23e2c34185c8806301347a1816b1f163fa40108001050e024c6e28031036e2cd4d44834c836f1a1433c8fe5036e3faa018c0931b8a3fa47c582871e3609940188fe507f20bfa018c303079e0fdc0188fe0812705ac7c581fb06e6024a0fdcf8b04ba09cc0678feb01b6393c2cf8b3b1fc905ae7c58fe90ce607ec39484171fce1ab4353859b0ada07bc13885c71c9e22243f585971ae605aa2cbcf8b03de166c6e285c92bfa0bf402e8f5f047f08fc04944179f16179420b8dc50b2e205c0d0c1a104c1205e7c58303ad0e0d3202ac055226107ee7c583030d5a1a9c40b882f184e07ec130482f9f1607ec12e48178ce60c0c7f3859b1f1607bc2e48dc5012617be1b98f8a8b9337147f4856d1f163c6c61087e904ca033c4358e4f0b925654c7243039f160c0c20b8dc50b2e09c4727802135121a647f28fe90b3e38a47f0841300022cba2cbcf8b0d520fe41388e4f04825a1c01b8264882f09cc7f5869902f90dce11f816a86073e2c143c1ed1f8107ae01b96e0830b1cec97786a0812b01cc624404d812a0dcc7a18417012a01343948373004200040f58e131e863fa46a98f1b329a1f941318817055e2e3c09c8fdb1f82) (ReplayFast.packedGroup 6 0xe7c7fb945124621d12176d95108f62aec3a498f506ba298a13cca9d048e0cb423c934104f22ba4a518acb13fa11947fb9451282648c49c293e31e42400c6e8820114dd09e6123832d153a09e428c834d08f24d04ca889c1053256bcc3f881d136a44fc17690f90da226ca196ca9d04f214641a6832d13962b842298405048e65440b4926708f602ec28f8acb12a64e245748a83109a27f426586d127490d5628c835493d311942298ac0865b091c54e834d04f227a423d851906b61d244a982ed136a45248cd832d0d7e4f8c4d849e9b2a20efc4df4279869a2a741238afd139209e40cc9a3c84f363d40cc835d22da2a54388827893cb371c9c28fee93bf1bbc9a2495f92be360a1a6c34d15550bb6a6b82ec869b2a641a6835a8fd70cbc19d8a708bf3050c0378b90869b26bcc8685f9048e0d3438d813f0fd61cfc3a186ed05de0b8c18f985f0b4a15d42f88f7d1cea08640a38db0869b2a541a68bb68fd71c6c09f99db0e7e1d0c171831f30be15d469545f9b21a050c12389d705da123454480710fd60d14d16808914b10bb6339871b352604fc29f9a5b0762023c39f8743345a5a3436e917305c60bb4b6785f9063e5814456970f1a3235246b78cdb1ac233240fe98d493af528c12349af8e922aa24d1cdd51b6a0b4c6d3495382d23914140805305de4f8cb06492985de0fe43a24817892600040828b04893300045f34355873e132c36892e70931091e1239a5306a906760ce8169026643f40ae435592a62a9c12383552b72205c37e875f31c2091c494824706aa06743af95b906a61bf4aa34355848e0d5c1aa8953848e24a6295835301d10d56123875f06aa205c37e8afd0d8e047c4e597cb1d39205e1a9824686ab091c3af83550e0e091c1a988170d8e066ca8c4817950253dc4e44355848e14ac54e8355153a301c60780311411091e1238817125249a4cf08c5318ce31d455c851b32a205a405d89531bde07ea4a9c47b08f2311c62e839f060e429ccd34929902e106a431cc5732a205a4140847b08f202ec0328c4b0092318242ec159232d20de05987d5107e05ccbaa99a6902f091c934824733c2091c41b881717e520de12399e107a620dc9348246906f091c1ad800124ce63d40998199050213e41ae883715ce21745479613222e044c431483780026604554427992722b7a123c24717e2091c13c8a04905f2dac5f2834312a509e613c82470a560d640748a9884f3091c5fa8837048e2fccba3882f04f24d02463c519155a37bc622427988961c1c54c879317de11e413c483797ce091e20d8001048e26da141d65121aa0e7407e88c72f8d091e1a4824706b20acc1418929106e222a494c34905660a0c89c93410916148426d80012576128cbaf8287054a463440f88211082468496888a5047204fcbb889a312524b2c4d786bf119a671438280fd20de0f9cb1649af89161484ab790d50eee001c31b8b4893470004a428a9f12121afcb3892cb28350a0e181800105060a1c95d888b34be2a82123c86d0002091c555499b80025f9a4cac7c115c9261e3e08aa0905f0174018882e928f2be40008c7492872b7c0008c5e923f19245a348d1977e2df4620812b06524d32463d26d029122be29580e8913300045d5461f8e36187c39f435586aa03a2445c001153520be4178ab890f304ac048486d80022aa211fc515047d21ae3c4878b0e921c445dd486380021c1c9b4998111c2247c48e8c07104a48cc532893900f2518456c47eba5861faa42ec331229e4da2417cabd0e922acc02788c722b22d9c9b44817ae8e2fac02788d110ba4d7c8ff47eb86f24b4c8a847e98b6648a2048c4cf020a02440b947e781fa0414d248c6a8fcb2f041998b2e8fa7133c082814a8f63000454f47aba43a2b823c9c0010a3a250a36ac2e331811b064c38001122d1abe26b92148d2f5d5c8144631828621e41998bca8c3f1afc27841b58e5206d22fec5512ab917be6ce98a71bd51726c1586fd023e3a122e3c4710b7a01c43d591ca8b372f9cbdc8be48b2f04ac2bfc1052b6247622b9c709260110ee00097dc8837000455343a7800226dc00083a735662a9a1d3c001103a207c4208aa7150a2a741a4870908d653341d38aa0882f0a1c0008281136e104400083710aea0dfc1a48aa68823000440e913f154e2a742358863074e27a21ecc2e106390f56a44837287a70004555434d80020dc42468001054a4514c3f881d069a2a2a1d3c625227e187c1cc439b86625dfa1ccc833227e106a1b9c625135d0d36312913f135d0c5e00089e48607000453942bf955651c454f42b380022a72143c00115490a0e1a484db054a0dfc40f8841050e4684420800115060a0c574428780025214a958a7285071b3408399c485030664a034279b3422fa213ac513343109b63a487072d6a4752123d8d3045d08fe28c8c0684730004542422f800226da114c0d301b235da0bec0d71bb5018643c8d4480bb1f04559404f8a2a5cfa018c6c709e1008601882ab00620a44027802100ba08ec7af817d1e32436c1268feb2c1e01820bec021006208ec7af8e4f1766017402780210c0a0acc114841080bb0a9c018c0311fd608bc02e403180623e2c6e280210d2e05f202ecdc51c9e033c7c540319f163714018805d01aa036c7098fe5090e5654a01405d9f16393c5ed8f8b1c9e))) (q (ReplayFast.packedGroup 6 0x9e455c8abb13722a1c55989f315622ab4095870906350a1e0139797002665440b49267050265bc02984f72b263574063990103760aa42ee879f04bd09e64db80272f424bacbcb915310da2a741238a9315ca2b74a658ac684330d6413c82b50332009c87a94210e2e2a749f282871576244448791550c0e2adc2358625043214e46b184f70f2e44740c490af1ca615d47a48f9704fa08dc7b2421993722acc3fb8219155a01c41cf8dcd0aea023c1108f90843317ac1fc8a5d10320abc10c42b584f2009ca108a9d15520a1c15a819906e21c5c18984f309ee1e5ca0e835d030e190c2ba8a850b660dec41088a50d162714170832f0256687c2298ac525ee2b6a189c199150a26dc29c844b05c30cbc2d98aa5054a1894bce918c856b009cbcb801312124552143d935004d09e613c802727ca2a62141c84b284909e65548199154e091e013824709ee147c95183a7136e009c951837109b60d2414381d706f2206c40f880d1082468454287090ae60b7c9c694cd039616cc0328227039a2992123c22f0692136c0138279050e5e5c8f3809f048e0c4c54e8a89151a01c41418dbd05de642213cc4112319091e1a48a9d23ce027c5428709154228bc6f8409f804e5e5c0098931254668ec73081ab0b56016c04f90a90eb2555c0dd82a90c0508660378dae833b410441f414f8c4a5162013c14f1556009c0a7c52b043203a2013c027048e0ad40cd99b3029e120413c82190a7a13e48b384f322a61d7c22599ab033a1554c7a8169026644840298381086a10dcb0684c70e321c544788ac528661cec66f8700833b0ad413c8219004e066c8a9875f3356067417089c8833b009c0cd915304320ad413c853d09f2459c3af99ab065a2b2454a99071501053e01382190336454cd1e819d056a09e429e84f922ce1d7ccd589af06aa053c4df89b526ea26ea0a7c4cf069a041c9f0885b10be17dc3d78a9b073e01c4be3814f15190d362678529091229dc5388a7b073e0d321aac52909122724bd98ac9152a2b7c267834d825601c438884b8865b260453942eb8bf22912170c9b306aa26ea15ac027335626bc10c80270336454ccd98475033a4bac29e84f922ce1d7ccd582b506ba63ec14e8af5138a6a7453e42b5833659dc1c782a702720924506930b2fbd09e610c8027033614f427c91670a12454c3af99ab15aa2a2c53c86d109d908661a9802784f2009c1ac88ae8123133c9d1402786b609e40008027048e277c635899713320864048995102d206641408e450a321ea4c78409184f20004013824714521f9c62b80b3069a0e4c0b982b7179e312c3ec86bf025621640488bd700ca4cac375421984f200040138c57048e277c6358863145204141c989d71895009e13c852b004e03a20b5c001178a2e0c50f8c41065201c40b54027804e1ce410c82790002281413c89890002091c19682eb056a0efc28f83a8856b091c13c832d05d6041417080b300020ad444988c6865b262400086bf0dde0adc1df42eb84f22624000824705d60cb41dfcc0718d237bc632432da68259441f9874485d7009c13c824705c202cc082800105d605cc3ef874511a617ac196837317910cb659c833317990bae082800102e615fc3ef812b11a62f341b98bb685c3126413c4219804e09e44c48001048e277c4eb8219143223d447b8a1f14360e7c26580b308ca0b842f393e30d7e1bb43a19457143a11e451e42e19432286c2328a1f09960e7c04789d300e644cc50e84791b0250dc6e5421993be000410c8c0718d22f1462087490a922cc42f393e30dda1d0c170847926ea3162170c5e70002262c4c68a3d3456316414899f68433086435f82b7a952217c3ef81050002194c0b94219820a277c164800127c6023c3dd874524620adc17082eb00021eec0828219072600045df80b310f10ad600082b4843304144c4800118aa2f043f292971b66369436186cf04310ade6c88d950fca0e7c5df83331659086696e814902ce1f2415b87d70ffe05cc3f09618804f091c38d87430e7e0b8c1778027026e4afc18f82191ef1009e123871b0e7e0bbc17182790002009c502832d0a7e00041a68c691f5631921a6c71b0e7e1afc278817a865b14fc0008c550c3e301a013c71b027e0c7c39f86bf0e8616cc29f94d734b6023c4b4960509e65c3c29c84790d46009c3dd8a2b1432286c9cc8a1c804f32e40138cbe85db1fac4d98325136909d6265827484f32aac13c8a98857f03f491c878e84f30afc13c9269136d0afe15f824704f2050c9e18a9d05da0cb43048aa0865b2a7c23a8a7334be2a6a176c35904f10afe123827902860d64304827906b2050c08f8aa1048e2a7413c82ed278610941ac844b14e60cec0838cfd057e0de440d957915490afe2468aa50e3604fc8c684c710360eec42582be85db2aac54c8279278611e41df8a9e84f32aac1768279069a2a74196824707aa6544c7a81690266499c21a84f3098e191e38d836e87ab26e41ea89c4865b272457a995102d2499c23a8d3d0a3e5ecc3c89a4a85db09e454e82ed15fa1eac57b42ed848e2a741a6827905da0cb4ca8848106b61466ca8828112523912196c9bf19322712176cabb15ea272456f82a50c8e63d40b4835d017659fc22887110b664abc54a4279869a2a74123827913722af4176847929464d045568ab308ca) (q (ReplayFast.packedGroup 6 0x1d12170c2b50e460db409f93df13d60f64cc382e305764a8c3ad82b727c614fca0a8397131a264c52b42b780622fc215ac353004e2fb41a98a9900620d4c5f88a0517561c5c8d7812b10e6468487a8beb234e041435f90d1237a2f92143c3e513aa052a10cc027154500c610c8027006200045514283866a509c2e18073117a1fc4106421986a600c40138bec80630864018886c848f0cc48b1421986a600c45f941098e4604ccbb48135115a077427e85ab27b900c6bca887b104a00c40009923021204cc438913f121a2424542836d12621c8c1ec829906fe0d1c52d976903f62a84365804e83f707541b690ff05761c8c099848b0dee58ecc518ecf27ba4274219956282135e5443d8825006200044db83492f8100c61a98a9906a6042401881fb175500c61a98109140a00c45f58179a35e21cc8d08841048e26aa084c72906a604245d5836d21fe0b8c13c89850d96446a084c13306a60422097c13335050426384979510e62104438913f20ba1f5c4a5894f0a1e134c2928729043226145f5911b113a1d84a7a92df0e5e1224277874b0e9a03f408481010ada0e7458d85b302f24a84aa580af17ca04bcc0891b684331c24bca8873108221c489f87d71296253c28784d3022e086458d976717ca09e435f911b0ec21cbcc6684ef0e961d342b685b92542428213cda4d048f0e744968be684335e54439884110e220cc28784d321c64b7ca138bef0d7e2f94912817b09ea60ca0fdc0271cb505eed26839d334e2f9a0b5c36b1bca065c0998193232a0e3c282940b055a1e64330930a829b603c54d41259a22051c8e198cc81231c242ed4027804e4f940a6817b004e07ec04f812504f2442c09d87170fea4f0ca0e92170a4200049519aa3030615c408f8499012211d421883b102d6141c40b848f19e657ec1cf8982812315c424c813b283a190c10c82470166000415f857102e61f543ec884b23420a0c0008a0501222faa141cbc3056e5aaa123c00114462edc63280b30652165a10cc001170e2e0414e9898824b07ec13c814d03f605ec2908027027600049518697024a0c2c362412583f60534013813b2546000434b817b0a42027c36b811f102e0a0c09297ed1d06091c14382e104310a1e5db8bbf0b7a2f2a123c001048e278a092c14d03f6027c36b8817023e0494013813b2546000434b817b0a425d7c29e82870312388c15a82b705c2030462e42e180021b3494b8a04856f03045e142b581822e02143c81702764a8c000852123c64d2c21e816502ee1f648d08859050e495c5f8428796ba2e24aa889e28507000434b8b7f1436314c5e086cd252d08660008a25108a311a0fdc35902f7027c0a68001131207ec0bd8def17dd027e01393e5013e086413cd26906b5086613c81fb029a0004013809f02764a8c1418a2504321a5c4ca851f340a0c2c6238cad23b90a0e013809f02760d541ad427983f60534000809f0e5209e402e9a05140a0004059882e84f31ca40fd814d013e009c10cc493023e205c09d800125461a5c2e48521257618f43bb86bf28a23a041cf88d11431027e13c814d0002027c4a68218813f05340008bf1013e07ec0139797029a0004143805d340a0ad450e8a19050620da15ac027029a0004bcb8be9004e05340008359340a26849ef93410896262415a841d05de58b41ce9051108646845d5951d17c90ad6059814c850f05340008a0506b2124c0a68001130a0ada04fd951013e11ec1434247800221145f24219804e004ebcb801322a907ee24c814c82eb190cd10414d804e4f940138175048e0c4c9348521027607ec10c8a9d14e60ad455c8ab713721c5ca0e8571057e11ac09583290c862acc2ba8513099e4f34c85814c856b29cc290813b064a2a9c38b9217283a15c488593c335461fd41ae8643030e112c2ba837510362074410884b20ba2294170843308ea131c552848f0d1a57ec35f89132bd6247210cd2fd24d214845438a8b14e22a4c4da8bb705da485c2b882a506ba2a3c1ba9a5f10362a24425975f056907ee97e926902765e5c95d81fb04320c6c4f48355157240a419643558a4218f43bb941d27862da434e834d802e00240d481ad0c150cb64e39715158d0c6ebcb8013122e64645694219950e2a2cbcd8218862705d41ad4247848e09e69f28026848f2a640ba835b24d2266c01392fd0e52091c54e85210aea075c1ba881b109609e4170975f2fda2a947e585bd148250e454442e1953e0304b558aa4856b2edc7628a8c84f305d41ad92691336009c97e824703ae15d41ba881f1082148409d8a71136640c44a48f7c848f2a7495d979715324bf421d8a9f25fa075c4f48405053203048cc884b27122a6a10cca89136a0ef4d0341fbaf2e004c56e891b323105d61ac81750432009c2a094210e2e14f427b87950d32181c54e8aa9261a2a920bac2790432454c54e802727ca05d455c8abb15662adcbdc921d155a233c5584175804e4f942ba97a122a62a7455481fb056a05d44938925138e2b9456399510f220e7c3d482af1f2505d655481fb004e4f942ba9153153a091c76081750f22094476e84191dc907ee0138a9d15524f9446782e115ba48740fd42e19552009c9f28575048e105c7608085055d0ad601393e502860ad41d381fa856b050c12342798432009c9f297a125d65e5c8a98a9d050e) (ReplayFast.packedGroup 6 0x5eb45dc41c586b2071417d803b04b5037652890e313b900be01780dd07b246bc43991a1062a2edc24a839508ce32d224acbb72cde186461a91af10e220cc43791590e220d946058787016611a4a204315a5660d9c09f9987290212545aa8cb5135a46bc43991a10a221f2ca6a8315191d1256cc393b9235e21ec3e188710fae21bc8ac835918621c1c4b58495164a12c40dd82a7206a15fc8f9825d1e221e1c3c286150c2202b413b8655051a038c60b88270896511c5fe449592d646bc43991a10a221f2ca6a8bfd062b041418a875e872b46bc43987110a4a04ac26a886f22b20d943c384e70f4e0e544b2854d18610f6650880dd805e03748d7887323420f642a48597235e21cc8d0851106ce5204bd68b2a87b30f6461c91af10ea2294956966f0b6618641f9c29d26c90f668d78875114a146432492ad2cde16cc30c84730d1103761ec8a170e521c1c1f980dd29020d748d843f38c920d9c442948110ea2294c0189d087b300bc2dc83d914a60a74956966f08e662a42d986192cc90f6628883d90c921ba4956966f0b66436430c90192f3e4024344848707e622a4aeb8ffb23121d7c24a852e8b734acc5094597977a119eaa893f308cd0c5624593b9062904a623981288aff1d1c277870d206a1d7cb428f108a9346bc43791590c924e9c3a8874709de0a748d78875114a21c482e87d70eba0d6496b84731e621864908875f020a2f5ccda920f0c5d14668d7864910ea229443d87c306b20a7423985490a322c9a2a4d1af08e60a7443d87c300de4a4460645299d421d7a276c6bd0ebd119e07e84a70ebd0f66288971d140104a614e843c81bb19242888473315250f443a8a010ce2273a017c0dd186603740178a11052253c45db84d525e630d206ec29d005f00bc06e8c32824f0d6407e8105024e0bea06ec02f01b9049e377875e81bb284461a84d501ba0f641ac8367290230c4c318b2481bb13541ec91af10e6468441c843309aa0d641b3813f0e360c8406e90d3054e06ec0e98bfd05f64e84038846f01fa08b40a585b32b9503764b28749235e21ec3e18873234221c482e886f22b21354592832d00de1d7c5eb8105234e1b3c0a584b70252049c8e78785051a209c41880dc87b34bcc5db402f805e28541ac91af10e621ec43a87c3114a119c23983d929020a9c0dd835d087a12e42948e3f17c60a2c1428fd31e5e3d4465b90c108660bd21ecc3d9162e13b45f14467a35e21d44528873234214441b38467290214fc65b97ad16b114fe61b8b2908e616fc8d6452988e646bc43a88a510f61f0c437915906b2192494f84ed162e146615381bb087913b68d7847310de456494f887b0f8601bc9488bd288cf0d641b3871b142a46bc219887b10ea1f0c452846708e613b486982a70376426464982fb087a4e844138071051a36b2276c473235e21ec3e18b5900de4a44653446788e64d6c8d6402f805e13b48d78875114a21bc8ac84670a221932233c6492752119c60644ed89da10cc886402f805e285c324847322b6284a017c519142e1444b8e802e8a3314fc38d875f205e21d44528a1709e311ccb3444eda35e21cc8d084330a220d642768bbd0256611c59581bb05f60bd47d980fd0d7246f48688c0289db46bc43a88a509aa19249799363175d12e605d91072e5110f6348868f0b661864116962704c900be324874906b211ccc54886f10e221d48ac905d114a1e148d693630d1e1c14385870f0b661864310861b005e0f3c2e089cf03760a9cb6b402f91d61d0435f86ef0ebe53d444e802f21c910ee9158940886b192443544338d7e1bbc20ed1a70ebd0f6628883d9235e21bc8ac929f308e2d621ecd71d14a90f561ac98ae86eb0004550435986b200c21a9c6433475086632a9a2080630864000803115510ade1998f3c843300c41a98bf2831f04cccbc882c82f32f1c0008a90806300c41a98218806300c41ba86d307b21d241a982b707b20d4c5f8870707aa1d242878a05239e0d74bca911b10e21f5c54c86bf140a009c0bc819f175604fc66e818e882f4bcc5dc44119426447c4fa43d987aa1bbc1a98a9904f2281426a83d90a7e0f56208874906a60adc1ea441186a61d245f584c906361afc88683d9a5e62eaa1eaca0517d62a6408283bfa0ae2f9a1d4cfc53262079c78e43a783b63c2210cc0270f3608621c9c6f315490dee32493a686eb0f4c018835317e90bbe817875e856f2a645f884d306361afc13c8984825f04bc3af42b5869648fa018c2b5000200c410c420d8dda52520a6c5c100ea0832018c031029a0dd415a800105de0adc554437582661c5c1b690ff07b21b5215bc50f0e2e04cc588800106e2075c2ba9927099216a4571414d80620ad40008371004e067c4848aa9121a26dc28784d50a6221ec3e182b706da04fc9ef8c8327ce064c17199b1017615d40a642b789aa14c443d882500020dc40eb917d150900c615a800100622a9a15ac35306ea0ad415b82ef8e2e1cfc177871722ba61f40999aa902be4554008800901150dd654c835597e61e4c5f743478266057c0ae8065031261141f142b586a60ad218dc50f16790ad618d82b5004e067c641432d891622b218dc02717da281415b82b521ea2a645d58b1b1f6a2faa189c45b0c963cd2176c3332b550ad61a982b485c31bbc91442b5856a0adc17093df05c6)))) (q (q (ReplayFast.packedGroup 6 0x63cc1ec8785142a284c69089f48f0b052c01792b48e9b04fc1b3871b34b6178e19683208297285c3a6878513ea0f640a58a130bc60cac45c8a1482971d3450b8785005e052c3048a148f0b0f643c28a13243228543c88a1106ce39e23c8c7851426221443791590e0e1e4c3c84781a35a192414e85bb0b6a1e049d3479389de4a923c8da3114111e1609f836730ca1c6c50a8321134a2844d2d832c8e9b0f643af905b14111ce632f865b25911bce4618baa8dab2d7c2278b608ca32e742278b968af746bc439865117550706081851100021c6c0e093e326122c6c5f2833f0af5070600086bf0dce0702362c02f1191178e26991788b9b148c96844e380022e1c9d18bb689731c441b299a8887b0d94a864433a35e21cc8d084d527462ee4b728bba872b46bc4379159072a2d6a1ecc02f13c10e5694f8b7a862b000458d4271a3722f9a0e0d1a717d50376a158be6805f0d642958271005e0704156835903760374a87950929e2027481040dd87b200bc0e082ad01ba105c1ca8314882f179cc2b8088872b0e5461b43d9adbe00ba103c2bb2e01070601782ab040e0f64c79992b2c7e53c435f86f50ebe285c08294a90382217c3d793f329aa2c621ecc207005e0aac06e81c707b25e441b3836b16b22f8ca368ca688234684d0743d994aa23fc480836b19c5071e1ac8551038e0f4631d9532840f081c017963f07b200bc10382ab29e239e41ae963f0dea64ac2958a430d7e284c4e889f5116a4b7a103c0dd07a20d9c103831487a35e4401743a5942a2ca414a806f03ea303a18ac0dd14290c26cac8fc085df0dac1c5420b852a3df2103c4d51776529459441f5a046255c0e2413da71a4aa409e81f51e5d07065ab8be128da32920d8c1c105f504f6103938c81bb00bc1ac80dd027a0daca50413d8362135401780dd055a46bc437887322b204f4177830904161bcc5de93a91d120a348dc8bae85df10cc9f1420b882e30e20d8c02f01ba04f450b89f50e220d949b388df231210449f186ef05dd04f601780dd055a53c206ec02f01ba0dacbc840dd81ba04f426a91af10de21cc8ac88410fde468418a83a50612105c931870727520d2ca6a806f0e6603f435f82fb1d120a240d8820a874b00bc1ac852b08661d142f28020862b2cacd078bbc861313541848bbd0b9a30e2184d38b082d037609e91af10f61f0c06e8b2b052a01bc0e28c1081bb04f40178367235e21bc8ac874901ba4ea49c88e89051213541ac831b05563dcc3a68f2b0e5a016cb028f8481bb46bc43d87c3005e14ac06e8b27052a01bc60681c588d24a4209ec13d0297285c4fa871106ca4d9c46f91893136282209ec52b005e0374509979510de456450b938b1d124ea4146873881bb0d64a6b8020805f00bc1b59481027a03748d7887323420c545db9a0f164904f650880dd853a00bc1b58309027a037415381c506b206ecc54887b0f8621d44528a1508e612e421e814b072b1bcc5dd414b89aa00bcc54887323420f44295814a838b0dacc548875114a21ec3e181bb054e0d643c2836b027e12c4391831d0576661c0dd82a706120d64480872f02521544321864b23e6399c51f858920e2030c0e28cc481bb04f41e88473005e0dac1848511062a0374996887323420e54d078b2881bb037450143158e9600ba09ec29d005e0dac1e886d5062a0a9c239986d10e21e440dd84d510ea229443d87c310e6468482e83590a5612e421e8643029647f437986d70c962ec409e9291175d04f61b5955f127e1c4c0dd82a700ca5b54b1b94c9044641942f1813d31be0e920a5c1bb06d640f436280fd0c860a9c5dc812b0c96052c8de8c1900ca2ffc1e1955f2c6e5324c6e85e3027a56fc27183a48f2306ec239986d10ea229443d87c306b21e1614e8473087a190cc438e670eb602ecc5d9761275d0c5636a847330da21cc8d083d1005e0d64288874b062a2c9c4f68b0a8e970dac4988cc71cc11b5601786d5054e1d2c14e81bb054e11ccc368875114a21ec3e1836b06b210f43b0c4b90e9b3dfc1468e3a8e9706ec239986d10ea229443d87c306b204a414e86431cce02ec39cd1b914111b56239986d10ea22941e8802f0a221b544e88a131b4242c21e8c473005e43d43af949710ea22941ac836b07160a441e885428e5f15a4386d193310e1bde308860504b91bce8d784d50e12552435f85f68dd704acb5d46db8d7e03f417d4021811e008236ac9f51426438c4e845f790e6210419b92a90b6617da017c52b005d1b4e289939a8da30d0cbad41f9afd607e2367c1e314611b3625e87428d970d647d946c586b259e2361c359246d15ce19b85728c630d143184697b13e1a5a34cc35901d11a363da90968d170d64b86468986b263a2338c3592aa5194e01396f48c9b08443f146398e2a1b6a317c3590c71187e013914c85ef0d6417b42fb86b20bea17ac35905e90bce1ac82f286b70d641ad460b86b25a5a301c027314117de1ac94728bbb0d64a1745db859220122e6c3591fa517261648cfa8b87143440a45b985464a322cbc3590b99027e04f89f88aff124447642e385c63a7a2b2c719250515361ac9740806300c4a064549806244f228cc0271fb5139e1b2882a889f14342274495818258ca15ec5650579119e20c862e883b0b2468443d98d7e1bd420e439597be5eb458b4315b41e) (q (ReplayFast.packedGroup 6 0x11fa1e0cbb9177644a45de41c1803a065c1e081c105220d74c7d41c1803a0704242807f00f20194099819700ce448421991873186559c1ea8bb706033b4476383011d6112162aa801c886700741e4c1972c9d0f060e082a7078200720e0c1c100ce00740cb81330aaa582421981391da23ac468381f307923b8a219c067003a065c2aa960900ca12121e4c3c90be9070600e8133032e019c1d2855500ca44840e08433090b0f545db92a716490f5600e8197026662a4239829d10f60f54a4d44339da23ac49768ea703ce04e20e0c133032e0e942aa9121006a03f4d41813d03821d7c264902f113a21ec35f87c30d9610cc5db97a716a64bcc5aa4433835215540329121006a065c0998473053a039405d9469031a063c27f807b32d61c641ea8d1f0e890f5605d8ea91c4e09f447e8eb28793199cad299888783065c1c743af84b25cd43bc43ad8cea3e621d2d6112a7e5c1a1cad7132146010473b437b835e155c0d485670df20bd209ec48f0e2a04f435042dd8152141a0e0d1d302974ac4b3786e90e2a093436541418e324c4209ec6dd0e2a694207fc133005d019e00e8133032e00be1b381932a820f541c79a2910aa0a9c854401d81fe135400e814100cd0076017852b003a396a017c02f0296007409e869700ce03fc08180010de504f6017801d0a56067c0008067029603fc0e0813f0206135409e8511235e201c4398bf1108246841a197f727921c1c58387370f821afc03280710b66148c5f283af29ca0d745f395c717d107061ad8ed6829707040a541f588de11745f292f717d1070600e813d00ce000407f81c117e64f44242413d81fe14ac00e813d0002067c03397f917e104f609e814b80ce03fc26a8141800200742bd413d8e36007407f8001235e201c43a8bef114a13c207fc01d0cb9019e362801d805e00741b5921731e604ec0a5806721d210ca033c02f029600741b598f3242e04ec0fa90e92a421e6433080670ebe190c38e84c5235e21cc8d0884109aa050415580fd01fe13e40ca9585017665bc32886d516e2563c4d5813d0dd60eb458141f5805e0074c798b7516f23eac5b7414190e646845bb955116b503fe38e90de80cf46bc43991a1234e1e5c5b293f3174d007600e81410296135401791af10e221cc42091a100ce040c9d18bbd06ae25f45dc94ab27921d7c35f8baf30ce0e7423493f480cf052c8d78873234200740a0802f00ce03fc0fa93e30c1214a20fad1af10e6468457f9a0f16b5052637581cb0ae5019e017814b003a019a07fcb7716b64fcc2e6875e80cf0e545ba401d82820074033814b02060d9c28891af06f621cc8d08357294218f43bc86bf2d965de4593401d8296019c08181410a2214ac8d7837b10e221cc00e8c35187211cc1a194ed160e16cc2de80651806500ccdb8c10803b0d9c0a5806702820dec288802f020646bc439835701fe661c153813f096221d4452887b0f86468442081f50a4605241a193c929da2c1c35f85b300ca08b40df81bd231e046c00e80f525960f0418e41498a4630c44b98649053a11cc34781290c3206fc0de92cb02921dfc36f856908121af481585631edd07d68d7887120ba1d7c08f91a72d7a2f5c35f8c31073a0a747c440ffa35e21cc8d081032ef221c4288852b16562c94593847306861c1ca7685c7160e16ccbbd8065280666dc58f406782820d9c03394c5005e052c0a08067027e0d9c1ab863d05561de4b2486bf11d206548d38613015213b2033c14b02820dec0178b7b235e21d445288710fae21bc8ac875d16ea11cc033864916ee24dc49982dc80cf11cc8d78875114a21bc8ac875d01fe192414e91ad16ee24dc49985b50b764e9c3c287810ea21d3c05e806703e90deec32875f27a2469a196c06f05464efa16ed3a7203a1e020a4c66d0792046c7394141865a0dec61d802f029646bc43991a109aa2de408193a312f225dc5dd8367027e0aac0a08c37074a0d0ca7681490b660194038822b045a30040e981bd2b3a41a46078c1b0176170a0a0c14b235e21cc8d084d527462eec09f8367020600bca6b871b0e9a3004190875f023e01c48d38d9902820b721bdc14b005e0dec29f8b7b2dca30e229fc53f02065b947ae453fa35e21bc8ac8b7727163a249d4828d23722dba1bdc32d029646bc43991a109aa00bc29f8b7b274624f41bd8bbc8a7f052c8d788732342135429f8103274624f482b875f0e9a2eba29fc14b235e21bc8ac802f0a7e1d3473d941716b514fe3af811f020a469c35f82ab1cea4f8c14a8afe86f71d343af432d82960dec081832d20ae302a196c32d18763eac608432d88e60dec0a591af10ea22944379159005e1e7c3c98649053a46b42d9832d186e14fc1a182a71ef90cb68d78873234213549d18bbb027e040c38d994b06421e9c3af832d0e820a9c84290d71ce639c4cc5903c8f4f46bc43991a109aa4e8c5dd871b25ea469a3c9c14b235e0dec438913f2dca0dcc3c98c0c8f3f0d741b384348f270dec0a584850d7e46bc2398875114a21bc8ac8649235a4d749e5437b805e2dd40a5802f0f262dec5bc91af10de45643a4837b16ed1e5e8d7887120ba47f45bb4793805e2dec0178b79005e052c1ca91af10e244fc28887918e364f3c87c4785910a21d4452886f22b211cc14e91b90f010f66b028744829700bc0a5836b242e) (ReplayFast.packedGroup 6 0x3f41df40e380ce00040588bef01c60a74080875300d22fc4c54887120ba2fac92b8b6b06b221d445285110a564b5cb3386430c324f745d58709319a1afc3bf84f517ce2124b6140e382021d74033800100d22fc45f780b1315221c482e8beb10e62104269801d0a222fa408583cf017e03f424d98a910f61f0c437884b08e60a74af0864b0182101c798846701c5042e033800117d201a45f88bef0f422f92080c067000201a45f88bef016262a45f58873108211cc269801d17e64d5407e859b017f2fbc5f88951129a04cc09a97671756601458d40b181ba13c2057c6ed05f501a600e80dd0266019c000894d12a22fd438b806917d6122c0fa857106b60d541f48fe5329e1cf2034c06701ba00045fa80692c6a2dac82d8be680d3019c06e800117ea25444a68bf300d245547128b6a80d3019c0008bf301ba2fd438b801d02662fbc23998a91c4a21ec43a8b6b0f862294034829d015e2fa41e192f7021e13ec22496e717cd02be14e8473090a0c4c03285b3060a057a034c00100ce2fbcc54886f10962fcc7128b6b06b603745fa8717003a04cc5f2810b02ca2c6c76781bb191201a427a84fb0a0602a4205909b2b6901a6000801d00ce11cc7128b6b315221ec3e180dd17ea1c5c14e810f09921444438905d02ca2c6c0dd859710ea229443988390fae253c4a580b101fa0ba444e936d0e820e8c2d983f30d22186c321864502e605dc2248865015e059c1dd87a500d20f8a058c001003a019c2398e2516d662a443d87c301ba2fd438b829d021e059458d8c89037604cc7678873107221c489f905d10de13242448951129e252c4a685110a4a057c17d943b00ca1afc36e906901ce03949a994f528ce0d1c05880af017e04040b883a10b6e1e9418d85ff3029043e4a681330176158c072810f3035059603380010b722f9a085cbe517de4aac5f440dd8f06019c00e85110002253413880dd17e21c1cad08871021605945f591cd16d60f545f384690166171c35f94f306822c6cbb985ba82cb00740858067000203745f885112b4221ec3e1887120ba25343c1827112a2495c5b5835902ca2fa41ea8477173e2f9c234977316360a5494885c300ca1b842e791428b8711dc1e191b90176604c22143d580ce000406e8bf10a225684438810b10f61f0c3eb8bef17ce491c07e83d482cb14442ab410b80ce000406e8bf10a225684439884110e2134c4a6878304e2254400e813317ca11bc2e1848b239a2dac0858be70166171c35f86f10dbe51245d5888f289615a420486bd02ca68c22e3d1b530ce03f41ce93c08b87019c0008be501ba2fc428895a110e620e4438905d17d6495c5b58be711661184a158b1b0d7e16d607e868a8217019c00080dd0a2216d206ec067000225343c1827101ba2facaeb9239073a03f4a228be681bb170c033851100021324817886f10e221d48ac905d114a03742e68b6b021653fc24d86bf073a21845f784730b8d17368178067000225343c1827112a21b0c5f784730b990f5600e813300ce00040af976700ca0f5458d40dd80ce00045f2846f205e25343c182710b9a2dac08580dc8b9b21d4452886f22b225444a686c30dd22fbc2e3d29f235a1fa45d545c380ce000428885bb8aae2fa221dc6492a010e5e21d929e851b019c0008bf504e3019c1cb800117e62fc4bca886f22b24ea4033800127163a2414682708b6b2fc45f293b717d115eea3a89f127c50e5e0338001072e2fd22b3c5111d1d0e5e1cb8355003a019c0998511000225445f98b6b0e9238942ab8beb17d2122c2b38bab25e613445f285e52aaa47445cf81410e2a4b822b3c48b00ce00045f9801d02661c6c97b8be509a24f4418d439786aa0e5c278c067100d0e5e00e81330ace045c58886ef353213c40af8971072e0fd451e8067003a00045f38be9313659040bd456780ce00045f98beb205e21c489f84c900ce144400092f30f222eaa2b1c951026602ec06280c3003e044c767983502bd155e060883486ab019c00083548a7f475c9c980bb05226a32273c4e7245612e2296c45d052a0304ccd4529821224c20fdc48b02661c8cb21893103f622b2278c1170dde6a6484b82fa89df0db4103835903760aa425881c70e5d13b687894530325121614e80c101c90f5615181c4826b04cc1b6872334760c8409a81332ed219ac0af437b919609920e0c52d08da1704be9415ba5da3c22033c1c100ce05ac00e4067838263cc033801d07aa056c1bd875f090a259c49f8d4112ed12160cb81331bca13e4c6598f306d602840c9437b8216024499e8473176d056e00e81c1319663cc0cb813302b624d4d41837a82b70f5400e8197026607041b581931bca13e4c6598f300ce14442768b5b16f22dd4bca870921c621cc42080a102b660443af43d5803a07041b598cb12e625bcc9b41c1838200740cb96a307a910cead68ec687ab13b403384f1090a2214439884110e21f5c437915909a6019c00e81970266144421983d5065651241b2939102ba13bc07e927b1d8513c600e8067038213c40cb813311f60572278c19702661554d1696c11d620aac760827304ce3b9c47e8eb689db00740cb83591dad12165bd8bbd1a4230ea219cb791cf64e2a1eacbbb24322d6a156c2ad0bce68e4099819732fe3cec2f3942d1d5e4f8cb7887150b2203bc2b486a70cb6))) (q (ReplayFast.packedGroup 6 0x5eb405d8afb032a1c6c27f88ad064103fe07f819b002103fe542802502b607ec07f82ab03e903fe0b18295024a2a5c5db89b50c92409407f8874824b062c0924163939213540b1418b82ce143cb8e89c4824b2bf42878304804b1d2c9f2815b06d602440128a9513922bbc1d08af481230aac1774025804a43ec2a192170c8643d414a875f0ce21454551902f10e646840489a0f120a2edcc3781c11511024647289c530de07044dd4025804a0494bca850f062621cc5db80911369056e0cb8010827b16fc324813c8023004409f802e82730d2c19f8a7e802304e40138411027200440c5806f02b5062e00889f50272126c29e415b8a823b446838da32e0e023c75883f903e63b8a0a9c335039a4a7c1b29703339e236a09ed505275104e609e8b23003a04e409e8011136229b452c9a7d14dd04e609e813906d60e3a09ec011027a054c5da413d82b6004409e417186ca19241cb415b8022054e00e82e8827b3b441998a0e825f0d2c1aa4091a3425eb2012c17115d900460088139091204bc008c011004a229c04840c5839a5aac3fe997a81230044012853d09e65c1c2a091531c8a0a040b480350482233c1fc90fd0e8a0bc40c5402580221fec04880c5003a1a640628359002249fc0d99421004a0e040ef40c5818a2ed40088091018a054ccbc8133224215541d28035027a0b1c180415381d249fcd0b802532c5031600e809195520244008815306b204cc8908555074a03141c0815a818b00d409983592b4e55040c990f109da13e40628903072a09e41d44153852a024409983a5071a0d74b7a97a7152e2edc21a864911ba03fe452936315150246c65801181fe0244013841102a62ee4048815302664f94b96801106ba194c61b8c3918620a8c38893670c9220ea0a9c0910ca6391409993e501fa5cb4008835d074a0a0c5db85bf052e2ef41e0815285070cd478340119c8a0a0401a813319d64c14c4190f109f2004406396750115054e3af97e902a50246048812f877e296a048c091003a2ed4048801d18560cd4048828306ba0074616836b185e03a4983812e850700744b18961230502465428aa7066a0a540e6828301222a6a24dc4f32f511226013839088470d04b92441182720e42205d0ed2a71101e0838b0687a318dc81a919f30d106fe2a881bf07a107d60e681f486ab40941aa8873096e5b6a1f9caa3154e2a146908aa882cb30ac6178a0f02ca2ed21f1c01d01d10f5600e8c2c83f707ec53343bf803a2c8a1d1c4d509b62bb20a0caf115f62bdca91835481e3122c29186e72bae48e4ab291390ef255bcbff8043206a518c078814087431354d0791a330590e66383835589a616fc95b982c868f005c00480b90845043e55389b71556043c53943138a1e5e54871887308222712182c9cb09aa53e4d0742e9936e2aa454284d5341e468cbc742cf954e2aa45428d2114e507d614a81f51e5d0a361b28c2e84f30d945554271941e30a45da9371185507ee5788aef1522059c4e141f591065854b088f511f4e0a1471f41e188d207662398ad082e32be42878171138d06c63248aea82f713344aa4177899e12720b9c06f01bd05c6549984715e5059ec24836529ce505a0b2d84906ca203c46d936882c72a5457e94a51391043e383810e826b2d3400e8a6a824b2a4457593711385043ebde931c82171c6c2f141018c4a44fc4199441234a0402084c5510ab21c32080c0fd09520e741cc40dda1ae4214058815e817f11b42de933709a60492058c00f100101a623b8068812364440ec8f3c80d345742f297f4804b5c4c0f58162803b007404880bf00d203740338511000225344a88bf117ea2dac09d80b117d219849ee8bab021e3484384832b17e653cc291802534c102c6033800100d22fc4048888510e220cc5f399a7073a159c5f985231bae129200ec00100ce024400e91cd0212253408b848b017e01a40998bf117e6134cbca8873108202c45f4810117561c240858b1b208e01e4ab3868b05521afca02888682172544a1392df17ca1afc1e1906f173e25c48f641018916693c0fd40b180d2019c0008bf1012200748e68bf302125e54439884110e220cc437884b09a6045c099817b0d7e02c45d592df16365d9c5f2942517cd02c64a681170a5207ea048c06900ce0404058810b25fa00045f88beb175602445b5410b816201a406e8067000231dc635905f171902c605f8359020202c497e800100ce25340348bf109a614444a88beb17ce11a4059810b17d24cd429f92f917ca0b3c3bc410b8166000403380bf003a144429681e11635042606e80670002265c1464101817e01a406e8067003a00045f88bf517d62fcc26997951c4a6a5c4398b6b01fa210441c810f130a2fc40858951129a04cc49884ef02120402087c46917cd042e5d592df16360aa40dd81c70a9104065f292031635038e08981b0817f02c40348067003a00045f88bef09a611ccc54887110e62104071848b0202042c5f283c3017e58ec5b58bab2f8a51245f986bf236a619c07e839d27ea2f9a085c067000202c45f7801d053a038c0348bf1315221d445288731082144496b864334762eac38491c9319a0cac35f827916d50406033800117de2fa40338001053a2ea45f340bf822e02fa071c06700022fbc0348bf1016262a4439884109a600740718be5017e) (q (ReplayFast.packedGroup 6 0x6ce19b8cb3053a4dc47be82a716a105060b28337027a001c1ab814103630aac31e8e791efa1de40c486bf1c8e033c9cb414182ca019c0a081b3154905060338165066e05ac0038357028206c41538a6e8367136cb8f41b1866e00947b9416582ca283c0c5c067136d05aec79800682cb065c09e416389b60ad20a4c067154d04f60038357071a0d741c8829112fd049eaa28232823330f44d48c8d08ca327a084c5610211043e39485f5011e279c4ec8bd91b75042e1b28938820311cc21d40f9abd61b6ca1540efa0ba05da05ec2051ba502d6bba895f019e03546f140119e7a36a40fe8ef4800f004400383d5155102864d38232800f001c008c02700220a9c0cd8390812353f48c3830c804b0a7457b4007800e02440508011054e0094a7883e28143004405a8091082e00440038091016a03e401281bb017a17acb1b8083014102f600e8bb5051a30bc5078bfb282e049c0959a72804b0dac01240b5800e00740488011016a009407440b5803a0dac07440a1802206ec15385eb2de25be42ee409180220a9c05083592cc2001c00e8c2b0122001c00e80a100220a9c5da8c2f01f202d45074091800e007461580a106b20044153836b0712065c003801d012214745da8c29141e1c240958337243e042c3af86bf2062482460488b7016611ac08040a1800e0f8c95a800701420f8a05ac365282e236c42091a1101e0522050c00700220a9c09d801d014202d40b5836b2a421e64ab9871d16e21bec0d497ff1c8224ea050c007003a22ea017c29d1741001e00882a7005e02f40038359037602842f393e3041a58dc11286ef00ae1d7c07794f1269d03be9f186bf054e179c1a386a70d56186431a844b133e043c49080ef2859043e28a949710e2417489f94f526fa27f2050c0a100220a9ca78800681432a8c08780bd000e004415380a1150a26dc3888279239d043e008800701f30a9c1e440a1952e2bec4e584d301f1001e0178011054e02842f393e3021e04fc1b394d70ff61d34ca59085207e001c9ff410f9546004401780a127c61afc05e810f15561d2418d84d5136d043e48682ac81432a8c05e813d059e0d9c09f80bd22ce064c8b2810f330e02843af8aab0e92445c07e913b2a2e29fa05ec011054e02f41ac82ee817b00bcb68801106d6009405e410b802206ec17d80fd2a2a1d7c08c801103760a9c36596e90bb903fe17d80f505e903e6bca870910e6529c2fb40bd87e629ca017caa30216004415380f9005e2a9423987fb0e52004417e81e306e20a74555864901fe21bc439887b10ea456441c91a10f8622949e591ad26c61a3c4858907136e12dc25784b30e1e1c2c30d862110ce204c44485cb2cb601c4bd1933b237a02f41ef8881069d00be09f802f29e204f60cb810e827311cc9bf40f98216004407c892102c64ad207cc01102160da401280f9054e143c09c8359037603fc43d88750f8622940b1892709a604f4491416386d204fc10381bb06b212c4cc3872321320a9c084872f23e616242c082fb045a00d483495932a2104f62398129053a190c73380bb2a2202b4d464139a56a042a07cc369027e12c49ef872321320a9c0cb8de50d120e24aa094e121e2141407c82c50aa60af42f6807f1dd5042e551810b00222a1413c813d15ee1c44a0b91cf11be27148c4813930d62b1209ec50f2e3a2aaa09cc0850aa9042e5518aa5150a00441b58025154e11cc2878011054e134c297887310825f1453981bb06b211cc28784d30a5e21d4452887b0f860a743b08128804b520490b40118022066c012810b00ce2c8a085c02514b501462a29532804b0044012802706b20e1c1c1810b003a0f8c95a921700a1042e01280270022042c0a18383070e0d6409c813d027e652c8869085001e001cb70808728dd04f60a1813c827300941ac810b027200441c3820a827b0ba4551410b802200941c183590216485c09e410b804a0d64008810b027b0f8ca21410b802200941c38359004e4ad4085801d00a30a54028410ba8860042028cf7d084630aa012c011033604f40288367027e1c6c190994b004a00440cb810b0ebe062c082806f1ef23664adf90d707b10146012801102c6019c6168067032e062c0378bb5066636f4b04816700a1058e01280670022065c1b585ad176a0bb4507415b8e32614a028ca4b00a20adc5ee413d804a04f40338c2a827b00940338c2d02b600940338011027a0aac1a3816306ce04fc07481c7040e0a5409f836700ce065c0c5806f069636f47ba8d27011e258c974977134463ca42b48f4f051218447bd416382b600940338011032e059209ec15b004a019c008819702c60e1409e813f031601bc1a58dbd185e30a43248fcf2c023f1419087251e7a09ec8758f5a8317019c0a9c197141d04f6a77813d17ba292c9b88cb2827b054c0b3834b09b604f45db4153948e054c4ff416380ce5984138415b812200940338011032e1d2c13840258022066c012412583ce369a07fd86d2f1e11cc26a89c4804b00940ad80ff06ce5b4c5518aa906ce04fc092810b0ebe40bc43a88a5052a2a9432493631539049609289c915de2bd457c834b0731049609289c315d606c457683a3069616fc9d487072a0904962878aa7136e61d4552402581fe056c1b3802513962bf457884d50a1e5e3c43991a12da6272c09f8af7065a) (ReplayFast.packedGroup 6 0x1a7a1cac1972be50e460cb951a871f065ca5f438d832e467a1c5c1971ddd0e260cb8ce2870f065c8634385832e57ea1c1c1972d9d0e060cb92bc86d7065ca484369832e560a1b3c19733a50d5e0cb996086ab065c8e3434f832e1b0a1a5c19716110cce0cb9806865b065cb844329832e52e2191c197217d0c760cb94148637065c3b44315832e512a189c19726250c160cb94668603065c8aa42f9832e4b2a17ac19722e50bbe0cb910e85db065c8f642e9832e464a169c19720d10b3e0cb9034858f065c2b4401f832e007a15ed36929ce15ca15bc11b023e010cc3342b584de461c75542ad965a2cc499f8b2e85570c9c1a08bca854f0b24074428d9f5a0c9c19c833f13ed0a261e785f085070464aec4281800e0d6a13cc2c304dd09c64e689db166d09b67808f7d05963dc2120c2411a1a351c1698d2c848309046858d1684830b2c16c8d3684773c8416c900a841b0b647108dd501ae402a0f8cf011efa0b647d440679da2019c75341259ab63b62008c01112b607c4092420b9a1e141a0fec20503fa114c22e8c9e840b117c2358473192907f66558469192d07ee013918083eb00d4c0441f38e2e191a0f0c50f09a609b20efc4d5067657120edcf4d04fe40520d5c723035606bc1b6813f064507360e6800112110736003894c82171c4408541b38a9e561a0d0c197035a52ea011c1970ef2008c29085a0832f065c003895083370d8c9b44197800224320c5c5212ebd05ae5f58be5073e2f9a0b2c4d322065e520b1c81f22f5056e28585a882971d24462414988ba1354c429338828311741b1855709c2137c90984b3275904f61b187492425039e14880e701e104be18a8a5a8253313c0008ace8247106c5f8410f800200745f6410d8e4a156c2744025891604dc39285af0ab6473418f970b026e122cbb880250a46513a081c1031f2a3e7433b8f9e8207040c340867b1f45040e1d68f9681e33ffc33f86852019039e33e86872009036606c80cb01a6383206cce4301b23772012c1370a46009206fc4d3119902461f18a5a80d30ce419e8a6a80cf0b64774402f8cda185a012c1152ed900861338f3c8017148cb9b4007827a066c0038103027a002c38d8021054e0e14959813f06420c742a388ac8043002c00383572cc1006627e85a32595002e00381030016052c09e800b070a0a9c0b5800702060d5c0cb80f1023e0064c5e802126a2056c0ed85db005e39ec7a2872b003a631200cc7450ef24364b0e823b049a02440178e7b1e8a3fd413f8f608017001c09e835707160624012863d00ce006400582f90e25019e0038357020604f40b5838b031200941a380df0896065cc9580f10ebe047c31e8779317a33b401780e70efa13d4033847f0e721a9c22485e725aa02d41d781df15fd019ec95863d06ae0e2c1ae915d00d21794382983f0d4e1844321950904c21e2ca0980ad11ba237c9e287bf2312019403340e78dca1d5c9658ecd02b61a9c32f847e81bf18f43bc992b0d520434ab686ad2592179c30888e880cf037c81780c1173500be0878a82804b04f40b5800702060d5c1c5818928d20d1c012966f0c7e18dc8cf92b0804b001c1ab8347027a05ac081838b031251a407380250c7e18dc3b8948e804b039c27a84f3000e040c0b58357071604f40cb80f1004a1d7c08f8189030e0d743bc98bd19da019c0948487090641542b292f70c8643ac0b187050e760984a09878b280602b446e88df00ca00ba033cb7300ce0782073c007020605ac1ab838b027a065c0788347031251a40c380e70c7e18dc091848702b60682091c75f023e51a409198bd221e33b40ad811902533e6c74a829d2ea229f2091d4690b41039ea3487790efa1b9427e8565259500960b281b3004a04a41948122805f1efc8c480e7205e00ba094c025021f00745d140259396009454b8a8306523df2081c13d03360524094814106ce001c73c8c29028204a41b39987000e04fc90081032772043c258829d06ae39e415381bb025e30ba0b1d0eb0cd218dc12e412f92c6192481a825d21d63e1a087c12f028204a400383671cf204fc09e819706ae043c1a58b22821f3524591806f0b7e36f47e5808f2ee256ca081c12f028204a41b39987000e39e409f813d032e480408782a709622a8c617816302060d0c5b9410395460a74617852309162dcc4b1864902063dec73690b721d619a481a8809205618320b1c7070ebe65d45b9410f825e05040948367330e001c73c813f027a065c1ab89d9021e2a8c6a481230a46559489c84a32ee2054e9659574825f04a40a9813c82530504033800706ce39e409f813d032e062c0f98aa5000e0d5c812887310f621d442087c3114a04a4383816314b60a9c0dd81cc8253409443a88a510f61f0c00393b9330e39e49008357125600940978a6f054e12c40dd90352a6604a4132825d0c22282c05680a9275e02ecb6141f380ce0d9c73c8aa500ce0d5c0f98a73204a21d44528873108221bc8ac847309a60d0cbfb94850ebe1afc2918649053a1a3c9d38619303907ce0339201155507363248128838f428cac596e1231505060a081c1833604f20a0c141176a019c54241b397ba019c54b41b1a38a1b2a0b2ca4b00ce272a0a0c13d033605040a4c1491855050609e816502d6001c1ab8337028206c409e81b318520cdca4383853289))))) (q (q (q (ReplayFast.packedGroup 6 0x147610e87428a330c0c4f145119bf637dc70a44f19e263c943968f2289d315642a78314861b045c25242fb85f60c3421342e585ca5c2a26fc44b03fa411408c44c180aa021a242c30314e9109e0038426829319540a4436186c20df440d882322b24624a81915688771354cfd983c88470d1496343d1a1864dcca4543a78c7a0aa4d3f4395af2a457c1ec439188aa6064af143338eb6108a18ac1cd07a104361ac810c837f0aa40df428788be12120fdc33d09bd07c61af81f0835b073418a4197835a065a0d7c1af0d6e0b1a0e8c753039a0cccacf86b716e10676ae58286827b009c47940db83c60e9a067c5a710d1032e59083928093114c1cf804901aa033c0ce905080db074400080db00da07ec4de88e3137626fc23280cb077a04f44e4421986c6484a0fdc06d01b607441c8829900020dc410c84f108a619540608363310a24e43dc871101ca07ec5444219800201c4b3d821915b22a341cf871b34b60ec40478dce872301b40e88001159a0a640008219157d01b606d81d100020dc4013847900d668f49e1839100da1b0456a8c070e926a741b18299048a29e428c8a8b03121c6c274865b072901b6013800103a211e4035839101b614e427a95d506e24f0c21d8ac915861d24d4e8a7700da297c114808f0a3910ee013847908ca3f9206dc1d10002009c288847900d6036c1c8c9c1137a26ec1cf846512ea3fdc056976b0981036e288847903a2000401380db08762a741a484db0e0e11e40e88001004e14944898ac91586148494d8a770c5e0d8c14c839124361eb2292c4651f9110ee0008371128e2654569843b2e2e387a06dc51108f207441b8852531a6265406d843a8a4b0004c698ad28a231ec400089b706e21e3409144c1a826098a1c0c19925d50746975819903a20dc41b18783294614420e8d2eb08f64aec0008ad503a22b7c229838106c63fc21c0c3710312130472b41d186c6479c27a904301764bac01381d083f7696c2fc40cb804e14840fd86d90dca68b406541fb804e07ec3bc92450eaa0e02065c38105f21df2024c049019609d2276c11709da147c882885d2e0a0bcc95f995c8a3b0d146de45118002261c5558123136e0d249834505987e01c450e44f1987e000456044ef81822fa2260c0c112850bae0748abc80c3018464084c11a8908a6114800105d513063188a24887710ec623441b9452287450c87490e0e4442114c7bb149d036611480072ec601ac23c979701b268f40cc811f083613041e183b109861e3c1e18e9507c62abc2328aac8987047c53a8b8316fe2df4423881708ca3a4220dc4790a7213d49d998bb088508a623c93c281b3001cbb1806b08f2654408f805d0dfa60ac06c878f1d39036653a88171d39034e06c8dff1c7203347bb409598923154b258b39012a4bc2068c0d11ba208a40698d8681b701c4232839f27563742035c47927865e5cd1e806b03120c5c28c406db4b60222035c06d08f2036c29c84f52baa13e49a09a3d03325e5c0d684452086110c3218611098613040ca835d0762000420d89cb15ae2ba448a8acb13fa684c232806b1505106e3a487892cae2382036c47901b614e427a95d5268268f40cc80012f2e06b457e89c915ce2b541b1806d088a410c221861115925ecc260807134be11941d88a8100d7372c035808e80db2b54d1e8199139211e49a0818900da2b24bd9807108ca2792036c479268217941e194df2d523ad403640db800211e4bcb886d01b60664099853b210213e498f835d08360dd455592cf2251036e1b8812310da000406d97e32445036ebcb83d281a3034406d427184e227ba276c6e333bd13a6824844489c3007452e4229845237646e844df80020c9454944cd9572007463742299bb208a20cbc59f032d12c619e832b09472f1c00e8a868593000419e833b138d09c616486cf04e10f9e01383e6893b1d74140449bae2607ac0af443388663b42211c60d283902361e7808c87cf05640cf42b7997610d20f8c36517e905f60f8863d0501034e06980cd1af50346068842281b7378406d817c855b0d64c5e4125824a3ada0f8c1f10501094614e8a108483151c120423b8d725c2a0f8c25704a210d41ac8027000e1dcc3b78eab04de151cb8591870e3e0adc09b84c703e2619ca3292f707ce07f411d41f1886a1dcc755835904de5c2c2ad91870e3e1cfc09b854701ea07c4090803528de0ab497b879d26660f8c2ba42adae8608b42e2829b055a2cda15bc4350ee609bc75580f506b20ada244c497180d08ee11d8fc8890711a42358c2880d3000403444498222007a21dc001158d10d60038359084f232453944239bb237840648e0282070d7c5f640f18f362a8a073c10301ce1a0c078441f843e1ab2208c7150e320be4167877e87272a940e0c393003a07021fcd9990a710fce421841e87bf1d543b583de877f009c91c86e72bae55940e7877900860efca3143e9827e5dc20e7c0271eaa1bc4b2841c1838230a2016c1cf00590f7e31f83be87b30d7cd5a43d588a624e4259921287a30e343a043c98b4a24ba1e0c9d100e6281a04dc09b1bd1065e30882c68033065c00c400b832e002a0a9c19702a50efe0cb83d0875f065cacb43ad832e1ce20c7c197031d0ea60cb9182874b065c9b543a3832e109a035c19700d50e860cb87cc8733065c1f44397832e) (q (ReplayFast.packedGroup 6 0x1c21a8359004e09bc120918701ea08ecb8585530ab6157c35d87770a46541ca56811f1e0622840908137006a0c741f1823304be0584c9e88550022062418d833905525cac31390b725ee083426f80cb1e3d0ce621a802700d2012218ec0f7086a09bc1ac970b0d764a8c8c3431b9fa23c4c7ad8e0f2d2215f40144303822a1122179c17d1e263f1c1d5901b2d2103de21a8eab000e10d41ac80270b060c0c15b86b7210a1bfc07b82f3033e576a181c80319750bce3ba92410949029e80f80a685e3057c0ae83f102ad029e053825e848310d41ac824085930b2455c8343137107ee0fd8ab906562a1a176c02b0aee1064849421384260f2216ac49d128d0afe0138a670092458c53241ef8eea1db405481ee85570bccc738b7481cf039c1c94257803e029e053907484a33aac21a41b99666000453341b78ef20f7c3bd41b380020afc68a41538a42009c79d80230db2054a0d6c60505d9069638d92f709e65d7a0cbc13f06da1c8c1c49a3b1cc21544b354187a7720b3a0b4d8e705e6109a012c6b5035a009437f414f98c2114c62b40cf88f6100a03bc07706720cf41928b1480ef0aac59b832b161901262708b328027142c2034003800e1c5c0018013055e14740e68049032e5074331927f0cca0bd40138cef0e860c140d785eb0c720ec403b8541019e639c0cc811e819f0c0c0cc84c280ef1c5c0e6800300260abc0cb941d009233bc18286390e8617ac93f86630cca0bd418d8385312206bc28e90fb019e1afc225978b086e061c03b8303090a2dfc5ba8b7d17162e0c059814e80ef009cc738f03203601da024c003039a004c01382af009214841b340498026073400182af032e50743ce81b321f649fc38b8027036e06240b48049030e0694279851f0732131c43f87011a2641ac0dd970f04c506de2a094750901065e38b87590eb60c743a140498006012493f81cd00261c5c01390fb283a061c0c181b30f3a4d0c12b86cd303e62440cb947d05e65a0c13141a58006004c157871728e9033e110874280931c5c4f58742800749fc0e680130e2e009c00381a5000613dc87d941d06ba033c36e86ed060a56dc1788743111a098401e80b90376391495198ff036e000402441b78aea36c452d806f136d033e00184f7283a069493f8027036e033cb7088e9000a19ba067c717036e0ba4001851f034a0e1427b941d019e43ec2798013004e06e4130906b04a20b52174d8c90e850b56068853712b9094621f8d1c83731c5c3a181b7042617ac001851f036e00f405c8f0324fe06941c2903f004e142400386bf0026654c49881b91ede0c0c242851916fa2dfc4058b82837315d416a881704a205dc267885f0f5e0a7427141b7834a000c27b84132839000e0d28027000656dc0d2802700060974132809d283a1d6c11940038e2e000c3a1409382760c2a001d27f0b22000c29c81a5039a004c013836b012617541d182e9036e098401e901f017106de4468431036d024e0dc927f0b22073429c81a5070a004c38b8027193623e42ad83a3217a2234049904a837349fc0e685910dba009c0d2853d000606e4163836b0b3e0dc2062c0c5078106e61b581830665000e0d2838524fe073400980270f8a50842c181b931221bdc0dd80031465104e01395b6870b009c52441a5834a0c6e38b95d124fe073400986070db20e120d2c1a5073214f438b95d1039a1d0c18d841305d2061c2d144138e2e1d0c009941d223a5ac21ccc01309ee14cca0e41a5a4fe07343e2887f03490dc60c395330b46161c1d140c599422c72024cbef16362f9c5d58be909de0312009c01300020dc438b84bf07320ec4bcb802708ce1494564894315aa2b9cbd994930a26012420945258ea6187a233c4bf073208fc00980010e2e0ec4bcb8027153e2a8454d8a9d0092524c1cf841388263e02009c4bf0732009c9f2995308ce12fc1cc93e532a6004c47a86c11306262c422890e86af0d5ca1044bf8e2e4572233ca3b084d104e351942087331c5c28f8d651c9207341cc43ff8c221a9a0e1c1c319a6335c2098cd484af0ffc12b8d5287ff35bc2458003212a092c1248cd11a9608d4692802b0832025c00384990f650b5614c829d18c9000e3d18002851b1a6c157400380060d646a940038a86000cc64828d047a3494ba99733079e0b52146c0033192123c24584bd051a1644b9d428dae66000cc648037091612f414696fb010a1d041ff865700b90ffe18182c91a750a3627e84f30efe5ccc00380033192122c25e873d0a5a1522001c0072e66119c2a184bf02fa14fc25f84352e66119cb4784bb07fe161c2a28543091e122c37f85eb0392000c292828d0bdd1496b029298897f12ec1ff85870352123c24584f30aae5ccc233968f0a49119e23384bb07fe161c0d4848f091613cc25f8557b1221bfc2e98152897f5ccc25f815f08ce1496245865713f61492296c491091e0b142964467ae66001c2b042d582fa001c21a848f09220d6c162875d0aae156416a860108cd158601384bf02be067a16acccb19b20b54667455999ee35b416a8d348aaf357c67982d51a61151624584912fde15122aac007055d14b629683028a9360ac6ba4545849212442ed84268a7f33346818cff083214fa2a1c2551aa514fe2458cff1a0a1224674452d99e2353c16a8d2e8a4b1d7c50f80011381) (ReplayFast.packedGroup 6 0x2674aff820880530014006823d046e51ba002c127005e08f40078005047a090c11b82092a9a08942d596c101690016093802f000a04cc11e817d048608dc21a8359001e0894104822d0cde23f4c30801524f23cfc090400d800a0d640484005824e00bc11e8237004e05e40028225133a04d40038359209e08f4002823702f20894013899d009200040eb80290a9e057c21a84b1057d001606d954d039a19bc006800501d900a6014823d030a0d6482740298502036c3378753024e00bc11e817d046e0d643ba8029014d05e6093802f047a003a0afc0db0c220a040be81cd03c6625206dc2810ea64f743ca8721024e00bc11e817d046e001c00780db0d4e05e4b7885c4824f0a0411e817d046e001c01381270ea6057ca0e800f021e1a9c0bc8aa482bf0a041ac8127209e070c11e84350cde1d9c0af81ef1c81049e0038359004e0f8c5b3812701e226dc21a81df0a1a0aca093c007024d08260be823703e71a9c0bc8392838708f41ac98bd030905e60bc9011201e19e47d04185886a0d6415a4179b1ae3e9433a86831f4d057e21a8d391a320b4467e4077823200047e0817904e201dc09b842702be126c7f682db1d1a33847f38309166e08246e281591dad057e0bc8fc1084e3c6c16b815f1d1905e600e8d531f82000407480030e2e2e140dc8327067e05e4510910d026e126c0c2415f9e36354c7e0800104e2007407480770e4604dc0af8fed05b22c040c2c8ad32c501de03b8b5d16020cd45c4415f9f8209c46a981370e46435c4b44153804e4abca5b815281bb0ffc13040cb84a20bea03fc43521ae576a017c359005e01fc0658133055a1c6c95786b72e16151c17880dc8243097c353866f2a9a05bc53440cb8242057cd16807f005e0d6414080070dce413406594ad03ba04640088a5a82bf001c01782af005e0484826807f2e2610d4013839328de09b41528048824301fc017843506b207ac0038cbb026601fc1ac802f039a056401a98c3075206140f987428233009c08740e789f26ab203fc02f221a0d6421a873f0e8a442438a807f19c209e203fc43506b2057cc6482c11c8100be21a802f00fe1d14884815f043e3aaa03fc281005e039c0be807f010a50ec79d8359039a1dd4177876d0dca1b6408c9351003e05bc20682310c2e0adc1c582e882330d6416082c505c61c6c204857e81cf4134017c0e7005e0a02073c0e7086a0d64886873f0e8a1c5410e8278805f039c1ac80270dce52b4127802f01e6048402080352dde070ca1687430232121c1054119805e1b9c1ac80f3295a04840208035038650b4b7780270231082e6e880e7042e501c11b8181030614440648e5683873cec38d873b2c4900be07387750dce1db41278359295a1dcc79d81cd05de1afc07e8435004e22c4b77820d043a179c39d800703860f3423e8457005e088c10583332d1634cc1658d3e838710242838487038604a4603811926a500beb7780e71e760f341118237005d088e27d8133098d08363ba86e70eda3cec1ac81cd05de4abc3a19421098a12f42838409000e0dbc87e819481cf3cec11182810476083439d822d008240cc073420d86b21d142f581cd1e760a042f082f928ca3c0c9f1823b004e406c106423b8502088c38a83590e360b0c79d8435010a01fc0738745043e09ba073c4bd06b20734013873b0dce1dd41778773024203cc30686a7090e039a111c28128ea1cfcb1583592bae3c0c80d873f0eda1dcc79d8359039a0bbc3ba94752c56575c111807f05d2630c090825f01e618542834223a8ea50b4013820d890e046475241e38dbe1bc416341d394da00745a7414981820522096c4d32f2a446c437887310f613ac4258841104a1ccc1bf842f06f1049e1ac811b87c62a62086c0011cfe0de4bec8ad681ef10d40138ab3156a504454340eda69e0db409f82d2819704cc24d407990222a74286800715322aac17e848d120e242c24280cb024601e421c8aa881971c44269833111aa22d4ad0974506c215bc43791590f0e04b43c5407992120d3c034caa508e6001c54c82a506be01a425784d509a6132426889b702462a8454d813300f2206c41191592312623cc368aab0ae22aa203cc00715320df4c27832514b659742424069800e2a641af80ed3059018e4dc801d144100a62459828801f03dc007860b0502032c3ba876d203e406a007c0f7019610d486b8027000e043c014823704da018c014800f046e03dc14080cb0eda1dd40be8359039a088c01a98c3014e01a400f8079023501a61ac803531861db43ba80f305b9003e21a80f70196435c11b826d004e0d64003810f00c6078c007810d094201a2086cf03024d01a621a80f70502032c3b6877502fa001c0e684930916029c18182c905e5003e0f1802706b210d400380f70196043c006800f295a074c831849303f60bca031c007103100a6065858301ee05f41ac825f0052169410b90e10be664f4b0586a3001e0f1c83183fc8053009c21a8007050203dc065810f0eba05f40148063067201a41a084cc80c73f347ad8e0f012e180417688b11f8d00a60be825f0552078c07b828101961dd400380631e263f347ad8e0f0af200a4458969080c7088486b858306b2073421a81fb059204fc94c810d063e0c6498d903b0d660e1c0c4818300c61bfc30699030605032e14080f702fa))) (q (ReplayFast.packedGroup 6 0x355a0e7c1cf1c91085e0038be484230d8c14c965e841b0a641ca419f800e067a0dac30100a104be3128463061a06d41ce943f07e502de003812e806700cc01b80da802b02dc02483d700290146106871730aa1964a10873f0bce1a54028407f800e067c03f420d839a0d5a105c007155e007409442098396089a100c00701e107f60c4844281d760c40aa85ae800b001407540dd800a03720b4c00502d107ee00297c883df001415541b7800a06da0f3c00507b5068e00281a283cb0014a8741db800a1042084c0050211074e002973883a300141a34023800a008a0e4c0050bb5070e002952680a30014028400b800a002a0d8c005036106fe00281be83730014a884185800a0dea0bec005075905e6002830882bf0014c09404b800a012a026c005009904d600288e8824f0014b6c4121800a397208dc0050839046600290dc8207001413040f7800a172207ac0052c9103b6002836881bf00141a540db800a099206bc0052e2d03560029532819b001412d40c9800a1dea05bc0051fc1029e002877c813700141314097800a0972049c0051d1502460028d2880ff001476b4077800a3b4a033c1d70002007408184a2809300146e2403b8a024f72017c0052b6d00ae34e998a805365440474027a636445c914806501fa16cc89b4015800a3f92007c0050ef10036aad8354800b001c1ac8027002a0f8c5518005004e067c0178435001a003c19e8122801b0034007c359002a046a006c00f001a0a441bf88232312626c159400d801a00a200ac359000a009c8278015001e067c124802f001a10d408781fb00533df470780d51b7900561ad8119004e2a8c002802706b2413c0cf802f086a07ec0078015052205f409d8029312a1afc0eb8a9906fe207c420802b01be51ac6b88705176e07443ca402b805e048a014c43503f6009c01480f7099900a6b0f8374800b0a040078df3001a368c00280c91c6100163ae800d1b46003c6f9800504920354760400582fa3b940068da3000a3adc00780151d4e00a4773800d1b46003c6f980272ac2035c770402984fe3ac486d8ee3040219d4315400f84aa00a421a83591d46003c010d0851975003e751970f0052093c0108007004e04cc017800d06b2073401d9a272852003ca3782d3093e08b40dc8049026a0d74049802a8053093c0108007004e04cc017800d06b20734b878ea304a250a401d9a272036003ca37802905a65a5411681b9009204d41ae802b86720432014c00d086a009c007946f045a01fc0e99947026900860038027033e008412a95db086900861ac87672035003621a8359000e0034010802907ce00ac86484328057001c006802907ce00ac04c809a8057003480d8029886a008475580291a9200aa014c00700ce0d6c010800d049e346421a8eab02fa00cc3ba876d0051019e01084351d560b5c67e802b85021db421a80211d5605f4006824f00661dd4014c0a70171008612a800d800e003400283591bfa383c0108249006e632470282671bf20844b708e210e8a00a413881591be500860068e0f086a0d646fa82d70596379c70380f524f237ca00ac00500ed0036003800d086a005465d83e7086500560158005015a05f4006825f000e00841ac802700ce0f9c0cf802f05021dd43b6908505c6005404880b1012e1294aa282af23a2103a04bc02b06b20a04c5e8067000e009c0cf83e70266151c842809101625dc43ba876d05c605f4010800d086a163c1fa81af2bb2183c20486a503f90246003802700ce067c1f38005015a05f4006825f0552021421a8027090e0a0a03fc007086a0ce41a082d480cf00ac006807e8057001c00684351d560f9c0334021801a02b4002800702fa097c110828d000a02b40be800d04be08840488053004200e41fb808a80430014056817d001a097c06686a30ce6024486d802b1ed23be47b58f271ec617ec01098d4805705f40568e192ab205f401380b703b6025c300802a816f3fec13f8f468057001c2bb802b0c5a225444b908b0f6e304c43e80b7079e11bc249800104d1033600280ad02fa003412f80b584421552048c005015a05f4006825f2d5a02d40488f6b05163c9a05ac0051c6e396413f8e3481230014056817d001a097c0038221055e1a8c0668285201101de0be825e8043079c7ad400d86b2003485180372dc202b41248007319201dc1f380db0e8a02d401080ed012212a434184191f52122473a40ed886a404c16d8e96816b03b406d860100ee025c01b8359001a07242b590a3015a092400380b50041036e0568249006e001c03b83e706b20034b70817d086a405c06d8e9880ef03b41248359319200dc0be800d214607242b580771d823b947718edd0c021a0c0158419082901de006800706b201da076c00506b200dc00696e11eda09240568007086a3adc1f38e6b01b70b6c010400d815a09240038005086a008406d8eb707ce39ac16d82cd1eda3d5c00383e7004e067c017808520fa003417340db8492084406d8f2f04fa38fc13d8f8f03123b0206dc2670422001413581e51c6a062475840b5806e0d6413896e100ee0564048802b083242443164091886a3ff416d8e92804300141ac8f7d1eb605f412f8037004207242a782672c163cf2010c211004100a621a94011bcd00362919196800b00a4002800d024e00bc11e8237001e) (q (ReplayFast.packedGroup 6 0x352035c03d2ec60054002847907865d64b448d43007e036a01ed74d007a68f2029c0f3048621140f5404d81ba07444228c10807b13d4d05821708f21114290850900a65d8c03580052f2e06640c486a50d5216cc9188291007a01342f380c51b9209ec04ac1210502202c142404d80ba08c4363805d04620244383804d01b90246a2a91f9073e08a408280fe80a711e49a08015000a026c23c8053286e00fcb64408b8122085a029d759042e0054002808b012d00f61548094802b00f400a821700a6022e15480b700e6012201ec053007a11e400280d12a3e040a029d74d09ea11e402984430796022a029c053011700dc00a800508f2022c10f821b0d59005601e974d0a3e504c27a800508f20f0c9c79a0b07f61a6c00a403dae9a147ca0984f5007a4e3cac99758807b11e401e800505fe092c20f403d807a11e405c824b0132068a033c1990a75001e0038066855f001c1bb4063800e018a0d9c0070365053e003814e83e3001c0f842ad800e128a155c00709090a7e003850480c3001c030428d800e106a04ac00701290a2e00382ea821f001c0874129800e04a2142c00709310a0e00388988503001c3ee427f800e1a5a0fcc00703f109f6003898883af001c0eb427b800e2d9a13cc007311909d6003974684e3001cb4d426d800e2642135c007131d09a600388f484cf001c5e74265800e315a131c007189909860038bc084bf001c628425d800e313a12dc00718c109560038a1c84a7001c5e14251800e31aa127c007178909260038c628487001c62a4229800e286a0f5c007144d077600389f683a3001c51441af800e253a0d0c007129505e60038b6a82d7001c5d54123800e2f9a090c007140903fe0038aae81e7001c55d40dd800e2af2066c0071709032e0038bf48053001c5f94015aa9a040a002c479000a4d04ba680290d2a677410b976b002900a6002869508f213d422083cb0a421504cee93410052032c0ac93a08197087c06680ca805311e4002869533ba00a2066c5e7043e41cc0b4404d800e1f0424c88450cb9001623c804d2d52085c9a0976b00090136026863b04b20372026c4790c6a18ec9a094df009a03cc02f808f05521aac33780cc81e711e42a0853902b213d406581692baa06ba026c63b08f24d04a6f979703520934355865f0706123c0798541009a42740ab87150e3e1c9c0bc823081e700dc9ea804c81bb11e49a094df0c7a18d412986ab0cbe03742a082ff03a232743f98123058e05a495782bb2aed037623c934129be66ea06cc47926821ab406c859529be11e4154802881b311e49a093850072412cac980530136068407f80d881af03ccbe140b18dea003a008c01100fe001c06e863d001e1b9cc958011023e109c95d80d7011e08a4058878f02d63652058c051000201b45554011802218f4c9580dd001e109c0f580b129ae0482058c63d001e64ac0f580b08023037431e800f0dce64acd1680b7209a5c4ca5681dd002102c631e800f0dce64ac05890a50c7a003cc9582418042109a090c07b024262f465d41219d5a3d9c09040dd839a18f42f3838f0552037211ec00706ee2a7a053c4f50a02029a11dc723027e4bda11bc085042d07d626884550722572429a4047878611d4821904521da13ec20486690b4e167c1d291ab03ea011a103c0c112da50920cbc04f23ce064627b92a282eb4bac10b412f800e2a62091c22d02b2032a078c36d027e0aa40dd822d040e0e82076c00714d2064202dc1cd01d9013e003812300b600040278217155205d409780f082eb00040ba8a9f08b24bf42908a8524ce0cc4b8a89b682eb001c26b8001053204bc078979725fa0e145528a850c3211c41cd412f8532000423795cd10f620941ec92fd1509048e0278217000e2fcc54c801d01e2000c29092fd0c06048c5d586bf24ce28140cb951d17de1ebc2de88c10e69013e0038217009e03c4001812302ea2a640978a05032e2fbca468bab06da1c8ca078144832f001c50280711532253400181232f2e2f9c5f480b304ea01740cb8bab09de1392097c007042e0664097979717ce2fa48a980b3089a2faa097c007042e135c0018bef08e216f49328be7053a2eac31280b32f721c2436b92870a3e0cac0978b6a82eb001c02780f1042e08dc00380010006048c9328299136e01c41a48175154a11c445f84b70966478493686ae82eb5e5c54f8175347508de003804f01e2000c0918001042e2a14384833103ae0a64d3589b703322a748a996731541089e14c800109ae11c42de92870c4a2a72106c82507b1051603884710b7a0a7434888a911461f3c41e884106a2293402e851f0289024603980b6809f001c287801d0a56085c54c805b30ba0834438887b05320db4951913f0f86024427b874702761d8c02786bf244a2a82106c001041a2a12071c58d0c81016e118805b046d02460038e632b3226da02dc00300fe0db40d5813f0e2e0004498904f0572398402d80912e4213f43ad98a30b5e0bd41d780e303b9024600387171262398409f8b110356089c0018217213a3c64263857519123b3c04883b726f252cc4f58004846f001c118800301e2085cc2e887b104a001c00081d722fd08c60038122844f01441b68312844b001c1b74223945a60f2011c6e9039a008a10bc88b042d088614f80b683fb12ec27d8d0103fa) (ReplayFast.packedGroup 6 0x17481897cf2aa1007e000801f03ba042c026401f800205ac32a801707261c441b2878b11b62374420884f009600a431e8057002208c400f903080af4aec0a8404b86ca1954388878b11b6237442780170726015c02f804b0a3e4b44118405f86ca1c44000805e80af0d9432a87110f162374427800100ae012c02fc9390415015e11887c1066e05ea025d4a302a1008e8438311041202da00cc0c5016d005e141810f009600a4011801711de08c4290829d291a4b4410b88db11464a7c030838527865d7c30c844b225a0aba00bc52100060efcaeb86e7039e5d7c00b996f044a07c400697990031008e087804b00520a0c339802300ae017c03e929f11b646844079849016e01742f591ab044a10f202ec143000208c49f9805c80fb017c011806180020994799818b0079017e09581430002180c00186bf0462256402e40578506043c02580290046000402b926903a20e14026818b0c324c0c12a4057821e0a0c025802900461e0c02b8133033209e405d817132fe02da02bd29f11ba1efc3c1829d0ce60004134805704aa0134023846b206d015e14e99f70099008e0008217009e008c88581990241008e14e812b291a08c401187c722b24a7c02b4023828646f401181b280af0004128880b04c9012e3ae80dc808b000426d955127e64e8c07e8249094e033200fc6bf001d006670b98371ca1002ea09801f212e00645a085930352002a00fc0190b26425ca0981a9003e428c005c5d70015007e0dd9097016e00640f4801f008a164c78281a9036e1a340af963f042620a41c99447040a3e6c7e481ed1e95006600f8019282601142c98f0503520034025800b00ae003c31e805f03760e4c11880b70b7e3f2c05e8fa080bf504c3d190a30456034c2d740578b26504c0d4800b008a3c14025801f003200345a086f5045607542d5827f03e618f4b75839280971b9c02f401fa826164c0d480df049a060c12680192826425c02285931e0a1e8c006801f1162003a00fc2a9043a083c0dd8235049609340d4801e8057247c1c9401f81ea049c053800b003e5dc43b2827f044a03ec0e4808f1f89007e86583c5098a16c4015866d01565aa4191819f044a049200cc00d209a0064148801f2826473402285931e0a071c3d181a9009603ac005404b801a22c4007825900320a440f4804a8033007c0aa88b1008a164c78281a900ae00640644057916201142c98f050352015c02fc1db0e81015e0bc824d001d007ea03800d8072007c00685932826425c78291cd010a071a006c01f1dda00e402f88b10b1e1c0c78283b9010a0fd405b8061001a18f49a0809100ae3c82030d239239a00940e18168801b073403d806102ba122c006813104ae026a030c1cd091601ec185812905ba026a02fc01f1dda003c31b863f0c7a58a4cf791b5010a0fd40ac80b7035a4204118809109e2015e7e481ff2005007e01c81fb003e02dc0308eed262e015c0f3401f830200e403081850552148c02f83f500fa0fac0d1801f013654e47518767048255ba00fc5230916073405480d91162028c00f816d0141028e36f80a32642110c0f780e3268205fa06cc5230916039c8c787670141017e0c0806100720ed4cdd805f0aa203620d8c0a10135068e01c81fb01620606b1499ef03020fac01c863f1e0a01840e681d90dea06c20c0d9ef07ea00e431f8f052c5218dc03081cd03021b9c0f19341034609fc0cf8ed08347122c1f44181aae209bc21340619dda00e40d485930f46504c84b95e507d6060431b863d00c2068c0d6827f03b30cb409f906e835b1b9c18a41a38c7a4d040488fc881a71f6c8c7406184b209340d481bb09825bcc03080d28303060410d81839682003a0c0d5e528263bb49a086ad012205fe0cf8ee0825305fc094417d802208c2094c18103060b4a048c091090600040ec812881c7117c23580e30002098a0bcc1f70461058628781de819f251406740299552000401441518bb2085a09ac13332f205840ae8035075d00ee01d804e81db11d410b402f809e24c42d5836d10ee06d40cc852902b200bc11d848f09fe0c1407685df2ad500be3ce96b105ca435c01790d30aa900ee330803b11350276391813734763984951818109ee13f411d934280ff414c155402188e259a2008c021002205e40a886e900fe04d4b9a80b7013a54e4a37407f804205e40e685e7074e1ab40be847f0af601fa010c01102a21ba421386e704963a8ca14802082f318cc0e6838e82a318f400740ff82a249accd640f38bce1aaa071c46b08be2b3205ec203017901861c680e3065a018206ec00102463eac01440d98466026a068c3c3042d03162d985bd3116085a05cd91f046102661c286190c061afc3d6837d0e0a208499988a50c861a3c2258538812f116cbc0886f26c10246241825d08e6097a047cce502f101ae08b92be80a70e14301858923c606b49a5404d937a0004114403d95c2000412d400588f265440024015878663f42054005809a085c01e8015000a014cc7f953901b601ac34d99dc80d7001400a803d2ec6013410b83c308f20feca6f858f01b1014e0268217007a0054002808300a5013601e8015000a11e4ca8804c80a70aa40c2404d879e66ec04782a901b5012602e8231009a014c11f86c70e0e024201ec06b007a0aa40458048807b00f400280150cb6)))) (q (q (ReplayFast.packedGroup 6 0x48a2044c393264600fa043c29b072502160dd80f9004a1d02041c65503e901761b2805c8103239c028407d879e0eca03dc401042d018e1fd821680ab11dc10b404f87de085a026c5e9042d01262f28216808f020c10b404580f6085a020c081042d00fe1598122806f08bc0904033847205aa016c3d3019500660d08001120d005e0d780011215003e26c819c801b60f426a812b065e1f42005c5bf00310026007823d005a005c004800b277204fcb5080b1039a0b3a005c0170012043c019802d005200141c9813f2d42147c2c5800b04625d7c10b897b0b7a0034807400b8a3e002c6dc40318476013a00ac4bb2e610026087800500120e4c00b802d0016085c14e8033009a000404a400d8c4a0a12005c13f0349002600b810f005a00cc02687c10a2e08c4002813f0002003400d8393053a00540048045042d0026002813f08ea5aa4bac88cf2d9216cc1ce800b0012010c01f8047031206e42aa90db0d160c8435f870528a900560028393002a085cb5497592ebe412ccee868d2b2a422408c401b827e1c8c0d5804f07865aa4bac823b351e1614247830527b90036019802d002e006c9ac810f009a04fc0e6800d006e1c8c027836d12620f0c0ca864d351e030c0188329146d00de0028393002a085c82599dd075e401c8d580832155005611880010b7a0122006c033005a005c00d935900ca043c02687c1000a000497e800d042e01040828120801b003400283c308ea005402383fb075e02d401b81b88037005c087802d006601343e0813f01fa5704adf99af203600d404383c3023a586c00d849127be0e94447871f00aa148416781bb0361015600283930462000401488570195013609f81990572445c0c68113039a0eba019c10f000a00b400b84ff009a085c0198199222e4b6498d80fd02260194020871b30e604d402a818e80830e4c00082310dae5a040914033821e00140268393042e05b40b78017006603f403e80d7023a0104042809b01b608cc2aa8089046217f4031408980c200a41408285016618941e84085810a043c019807d02da0474004804d01fa085c027802d002e000430c8187005209d414084cb20024fa49e88230810b13fc00b813f111d01f6087804d02de13e4002802d002e04fcb508393042e406c6dc823112f6018e2de8e1d01660a12019c10f009a00140198392809b140c27c83ed2ce900ce087829d005a000410b804f00c60484065804d349200cc1404063842e043c14e802d002e000495997d10f82011609080339016048a016c017021e00b40228032809b00141c98649005200041188145347e085ccde87c0808b007409f800101d2000c39192fd009e08c4aaa87c104e2047c37e8e69012500ce00782ae805b043c00b926507c500ae02797a1013a067a007c00f021d00962f58216803f042406a400f850a0134007801f005208c42958425002e00041538427004a085c06080b3008a1254226828d04a213b496c4025850a003c012847b084a00ca012c029243a0e4a00fc00f00520a1400b921d032e0702007c01725fa003c05b804d04620a14212801f072600ac14b85bf0182114200fc00f016e0a1495d80c101660a54016400f809a005c00f8393257618f430f82a9037e027c007834d0eaa0be40dd81bd0ba2009437f8ca32e0a1a9c08187670cdd01860e68152809b0a1400b80c10166007c1c99a5b016e0a54a6b802d88a6022c10b80e125120c1a00fcf330509005e00f8017021e00b41c0804e805b007c0268425002e043c000819904f2442cab4827d00c20984133802d109a454c031824e80c3007c08781990266013400b800100c2099401e84b909ce237405b884f0bb265fc10b4061802e043c00f8199221609f4026842504f255a4000806122a6094403e8063109901f6a12817480c7114c059840510665d74210839d0c320e7c10b847b1231018601e802d23ca12e202fc47b042d017632a9a46802f005c1c9404d802e01341c9405782fa00a2026c10f0097001411e40458166081a01ec7470e92187c014402d88a654d200fc0170382043c0008005003e013c00192bb08f6681401487c1005a095402680338182114c0598e1b2ad2395a016c231000252bc0b5401f821e001400f801d0002099c0e88265029e00f428d80b30182101401980b70552011411884e5042e4aec014802d051501162028045109a214c41987c320a2675c1ce80cf042d011621593890c86085c23d80f2806705cc3dc87bd1096468421484ad308500b60008265000a00f420280b30a36053c0168619084220fc421884b108246849c4804b2946085a016c1bb055200040c2813d0066094471e94af0461007e000801f055a018c00e819f008a0d94a0b88db2342059c05b80170f060e4c1538427025600040dd82a9005a179c0448e3d00ca1f4c12486ef09d100b62138167016e06ec1b2941711b646844208231057a5474aa892a9005a3a9a022c01f033e000403182ad06ca1c44095801d04da09ac00b83930052004431e823103f2011426d87c70f5e52944069159118202dc2b9830f0f161ccc95482a90d6209cc4488ebc803f007c00b878307260004002825304c60d9402b80292576089414f80b31b9266ec70b40578002007c00b878307260014129836504aa0074153941702ce109c46d80b71082468420b804b8462) (q (ReplayFast.packedGroup 6 0x2c03780b700e200940068089000a000c01680090c920a74097827b1b1a00cc030871b005226bc3a085150aba399435f88d9028e03ba006c005000600b40e6800b001204bc13d991f007e08c41df8029135e152a002c023001a0e4c002823d2682017c1de803f08a6000c016803d043100361c98003005a002c0a1806d0045000e004800b000608c4097834909b6073414c800d0052148402981d306ba02641c9400d825e0a64005800304620034044848b0a3e006c01981970062005200dd2d102c50036097800304620a6400583490d8e0034097800b09b600cc0eb83e0801b1d7400182310d8e002c368842723e203f40068197003600561c98035047900362498003046207340058065272e00cc1b6800d037615344988215003d003600580030462065c1c985270e4604fc05b94770b7e12d4428823d01da03441fc400b801a080400a802d00160e4c00e85250051007601b800d040207340058393002a00b4002823d000608c4004812f0532030401f802f32a2017c46b80b7060e214c3e181bf071204cc1ae97a500ca2094426905d2bde01fc823808880170034100803f003a4f0c0148027004600dc0068201002a00b40018231007200cc005803f003a4f0c0148625005e0a94349820d115500e601b800d04020054932802c806b487401f401d806e0034100803f002a00b40cc910b005200740768027a43a08f200ec037001a08040cc910b0052000c1189265001200cc09787090662089a00ac027001a080401f801500be03b41c9823d00120074097402f801a0804235845300960e4a00ac0150f0600dc00682010332019c27c8090804f00dc0068201004e06648408089007e0e7c2328edb00fa00e402180a4804f00dc0068201002a00cc3c1822506ca009c11e8005072619247fa998b04f1009e877805c802b005401f401d806e0a940068035040100560118037001a080400a8231003a00bc1c982a5004e03b411e8035913e49a40144027806e008c0068201002a08c400e802f0896000401a8061135e06641c98037001a080403080290c4a445c07e80590112132c01386bf27d100d6314844b072600dc05b85c100e604dc957910d0b061afc14486d32d420222017c037001a08040cc916c803b0034100801504621c6c00e8393285a44349579341016e1afc024808900e6023a00ec037001a0804235819900ed00560118037001a08040cc80152fc202da00ac037001a08040cc8783000209ec98d823734ba0e4c002803d007e0f5411e400d806e0054016800d0a5600740978007006609ec017823109a61c1c0348211271602dc19e8029084e01ac0dd80890a1640bc080886f10e20e4c8ac883305520794d4d822d015a00fc27581a7009900be00e80150a5604bc0038033001a4afc07e910d0d7e227404486e7006a00a200ac52b001204bc003803325fa00a400a80890a5600240978007006600340e6802f077612ec03c8031047900be1b680290e4604dcd4784c727ba13fc98f802f257e671c118407988ba0024097852b0182001c0198015011240bc437884b06a610b200ac52b001204bc0038033001a122c035963b02760eec01893dd047a190c22e98b90182533a006c06500f20034118801d025e0054044848b01024bf40188029047a5e5422e887b0f8612aa040c02d002a022400e812f001a08c413d821127160cf401491cd084d005600e812f001a08c4817887110e641744208015005a47dc2138069016e08dc022c1bb008303e401f4015a05e21ec3e1801d025e019400a823d08ba12aa00ac0790a5600ec015400d80f2003404495bd084e1c6c0e6801502b248e407b80290d7e00d41b6813b005e621a01ac01d005a09ec8a5401580f2003404495bd084e1c6c0e691170752046c088811506ba0db411b8397005a020c11e400d80f204dc03281cd0992010401480232f1e21ec3e1800d072611cc15280e5017600d41b68015032500d6014802307261324bc7886f22b215740164015805e399a006c079008200a401184c92f1e21ec3e18873107221bc8ac871b010200b40a58749084e0ae401a800d08d200fa006c02d00021324032827b02825e943c4823d0176190c00a8157001a00fa01ac71b039a445c1d4803506ba0e5c3c486550479010603280790a5600441c984730992142c297887310720104049803e808314ac264850b00220e4c239852f10f61f0c03c8065008a08dc02080b7054600fc0e2812f01ca02ec2958011072604dc0e682d306ba056a03cc52b00f200ca049c4d108c20e7c35f87e907c9021ea0980af077101460438051062d02261408aa080f3001c0114069801204bc149802d04f65f649474023801204ba006c3bb261e0342003c201000e0734011800d046213740da8029005a59b4470800130b201e2006c023000e0bf4000820106620034014805b03ae0432006c2010662134c003800d2f1e34840b2887b084e1afc412811706fe1a2c110402380d20802006c037000e0804197812b09aa022432781cd005a06d402d823100521c24c1e843b001a34840b2886f10e603f403284270d7e203442091a105ee0b7c15885b30045001e0008aa1039a0804003809300d2458c81781b5064a01e443d409380022a840038201048e08c2048c225263d001e17e800680d30004034408f8b6640b4024408b804a) (ReplayFast.packedGroup 5 0x575c65e95710086428c04689a2802f109c01180030402002c0b080510445003600180050016080400687ca802b002c0118345000a000c0038033040213540e680110a621f2c43982310fde04fc1b681b527ee0e4c0e582a1029900460018201001b143401f4005800a0e4c0018023000e00cc100800b0286003409f8015047a116c0088723002e00141c980030402005411e845b0c96002c9b0886f10960eeca4c4017898e067c68040158046000400a827b000a000c0118007005600ca00ac0d1001a00141c98003040200540018023000e00cc09f800b098e00c438d80b90059005623981fc801b112c00880030016008c00380330286003405d80148023000c100800b26c221d4452887b104a21bc8ac80050726008c00b8019005a004401f4015827e0db40cf819280230a6c32483630f1216743a7991f311e1a44347870f0ada188c8bb400d80060804005844b26c221d4452887b0f8621bc8ac87f9000a0e4c011829b000e00cc00b80190286003411e819f027200fc008802d062e623c38786490d221a3c2b6861d0f121d3c14787ed33e1004609f836d33b210dc0c9400d8006008c0038033027e0804005844b26c221bc4258005072613540a18425012e192c016842d0e460db425a80ff033e02dc87881932132031a002c0030046001c01982010016050c0028055007e067c11e80c10292113c9b7802c800b000c100800b001a08f40028149005900160018201001a08f400280bb0046001c0199a3b0c86113c01f400d8006008c0038033007600b401f80230016000c10084d502861434298887b104a167405b819f053211a41548eba800b008c005800304021354002823d01a2111c3218661005a0c5c01f850d0a6221bc8ac99853096015a004c011005100160058143000608040cf80c108ba38b2001c00d0016008c00282a5000600b40008009278626bc1228033002a1c6c014855d11ba22940104015807e001401182a5000600b4005800100124f0c4d78245006600a4235889f047a034400a801b068a02dc012808b00f6018c17088b1008e021a00dc00500460a94001802d0016000400493c3135e0914019871b1a7e4bea00ac009278600a40028023054a000c016800b084e0cecb5383728013001401182a5000600b400481cd0016050c01f801501da08f444f94d9005200cc09f83bf25661c6c0448427023e041c67e8d99009e131a00ac00500460a94001802d001659ec0198015016e018492e8028802b008c001802d000a002c2258009068a170491e87cf107a67aa006c023000600b41188005323e002a004c005000600b4005800d04620024c8f812e801b))) (q (ReplayFast.packedGroup 4 0x2c04480150676109c3748085007d000600882310006080400280090726481443791590046001c0198001096e6a9c13d9347005900560018201000a00241c9920510e646848f0800a8023000c100800500120e4c9028873107221042368023001613541a491cb0b7a321425994ed07ba03f424b97e501110026004823100060804008842700165fdc044801500b600b4011833b0421005600482310016008c00884270676000c0038033040200a40b0822303c21b2413b802d025a00ec11e40098022000c00b80088023003400280030046001c019800b0402135400882313256179c01482e12f1e0224438905d008900460018023001a0014005820109aa0d2400880290a1e5e3c43988412342005435f801900ca16d458340198016000c10084d5002200a4bc7886f22b2008c0068007006603c40cd802c802b0d249e391e080271354bc78873234221041a494cd0d8e4dec25b99e70e6100460058003001a001410084d503760044298887120ba32bc0208088801b000c10080b7002a00340348230801b002c00182010046001405b80130726003400a802d09aa64ac014978f10f620942ce401380ea481423685c110e620e48d095cb084500360058023016e0d140028075000608040a18427002602240068231002e00a429192390dce) (q (ReplayFast.packedGroup 3 0xcc00280090726481443988411072468400080290a1e00341188349239616f400994ed0e0e022405f819100590036011800907260004014800304020014902886f22b21574016829b002e003437686dd002221ec3e180070066073400593bf050e02ec11e83051ccd003600580030046001c0198005040200241c9846d240a21cc41c91a1000200a400b8011001e0224006850f10e2417498a91bf0b6a05da007c2e10dde16cc0074011800a01c40054001801a00140018023000e00cc00882310e36000491c95d70dce570c02185988003000400680030046001c019801104621c6c100800500120e4c902887120ba) (ReplayFast.packedGroup 0 0x16000c1008023000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39245 : (runProg 6 (evenMask 217) (s39245,get4 s39245 0) p39245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  intro h8 h16 h23 h29 h30 h64 h72 h78 h79 h86 h87 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39245 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7834,(R u1 Z18 1)⟩,⟨Z1005,Z4999,Z1005,Z1005⟩,⟨(R Z1888 u108 108),(R (R Z5723 u29 29) u93 93),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2688 49),(R Z6973 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,Z3769,Z182,Z182⟩,⟨(R u23 Z1162 23),(R Z5125 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5793 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2852,(R Z7250 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,⟨Z1362,Z5342,Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R Z6270 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,(R (R Z7433 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4552 u29 29) u93 93),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1653,Z5610,Z1653,Z1653⟩,⟨(R u113 Z2549 113),Z6725,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3210 u128 128),(R Z7653 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,Z5016,Z1034,Z1034⟩,⟨Z1967,(R (R Z5739 u29 29) u93 93),Z1967,Z1967⟩,⟨Z2745,(R (R Z7036 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z231 65),Z3827,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1219,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1219,Z1219⟩,⟨Z2201,(R Z5832 u102 102),Z2201,Z2201⟩,⟨Z2879,(R (R Z7297 u16 16) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R Z510 u78 78),(R Z4172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u92 92),(R (R Z5367 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),Z6394,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3042 107),(R (R Z7478 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,Z5643,Z1745,Z1745⟩,⟨(R u113 Z2603 113),(R Z6772 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3322,(R (R Z7681 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1128 86),Z5041,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2043 u111 111),Z5755,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2781 u102 102),Z7125,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3864,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R Z1302 u93 93),(R Z5158 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2238 107),(R Z5990 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4471 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1428,Z5389,Z1428,Z1428⟩,⟨(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z6550 u92 92),(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7534 u30 30),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z923,(R Z4915 u78 78),Z923,Z923⟩,⟨Z1807,(R Z5664 u102 102),Z1807,Z1807⟩,⟨Z2647,(R Z6850 u30 30),Z2647,Z2647⟩,⟨Z3397,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1145 86),(R (R Z5080 u78 78) u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2060,Z5773,Z2060,Z2060⟩,⟨Z2821,Z7191,Z2821,Z2821⟩⟩,⟨⟨(R u8 Z376 8),Z3886,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1339,(R Z5177 u78 78),Z1339,Z1339⟩,⟨(R u45 Z2300 45),(R Z6130 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4534 u29 29) u93 93),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1579,Z5591,Z1579,Z1579⟩,⟨(R u113 Z2516 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7611 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4980 u29 29) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1861,Z5706,Z1861,Z1861⟩,⟨Z2669,Z6895,Z2669,Z2669⟩,⟨Z3488,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7841 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1009,(R (R (R Z5004 u29 29) u93 93) u102 102),Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R (R (R Z5727 u29 29) u93 93) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3793,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1166 23),(R Z5129 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R Z7257 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z477,(R (R (R Z4146 u29 29) u78 78) u93 93),Z477,Z477⟩,⟨Z1371,Z5351,Z1371,Z1371⟩,⟨Z2329,Z6294,Z2329,Z2329⟩,⟨(R u43 Z3009 43),(R (R Z7443 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u79 Z758 79),(R Z4559 u102 102),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R Z1672 u92 92),Z5614,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2553 113),(R Z6739 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),(R Z7658 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u92 92),Z5020,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2018,(R (R Z5743 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2755,(R Z7056 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1240 86),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R Z2205 u108 108),Z5841,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2890 u128 128),(R Z7308 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4186 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1416,(R (R Z5371 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6458 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3052,(R Z7502 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5652,Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,(R (R Z7687 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z88,Z88⟩,⟨(R u86 Z1132 86),Z5048,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R Z2048 u111 111),Z5759,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u23 Z2796 23),(R Z7137 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,(R Z5163 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2243 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2959,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z586 u16 16),Z4506,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1432,(R Z5396 u102 102),Z1432,Z1432⟩,⟨(R u49 Z2500 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u45 Z3108 45),Z7553,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z933,(R Z4919 u78 78),Z933,Z933⟩,⟨(R u107 Z1827 107),Z5668,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R (R Z6862 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3433,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3733,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u23 Z1150 23),(R Z5084 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u8 Z2064 8),Z5777,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2835 u87 87),(R (R Z7201 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4070,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5182 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2308 45),(R Z6170 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2985,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4539 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1605,Z5597,Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7629 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z992,Z4984,Z992,Z992⟩,⟨Z1866,(R (R Z5710 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2673,(R Z6920 u16 16),Z2673,Z2673⟩,⟨Z3496,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R (R Z7847 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z5008 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1953,(R (R (R Z5731 u29 29) u93 93) u102 102),Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z7003 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3810,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1201,(R Z5133 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5814,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),Z7272,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z489,(R Z4152 u78 78),Z489,Z489⟩,⟨Z1384,(R Z5355 u102 102),Z1384,Z1384⟩,⟨(R u45 Z2333 45),Z6330,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u43 Z3018 43),(R Z7451 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u79 Z774 79) u111 111),Z4571,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5620,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6754 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3250,Z7669,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1078 86),Z5027,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2025,(R (R Z5747 u29 29) u93 93),Z2025,Z2025⟩,⟨(R Z2760 u22 22),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u8 Z258 8),Z3849,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1254,(R Z5150 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z5862,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4280,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,Z5376,Z1420,Z1420⟩,⟨(R (R Z2458 u16 16) u64 64),Z6506,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3074 u64 64),(R Z7512 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z883,(R Z4905 u78 78),Z883,Z883⟩,⟨(R Z1778 u102 102),(R (R Z5656 u29 29) u93 93),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2626,(R (R Z6828 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3357,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1136 86),Z5054,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2052,(R Z5764 u102 102),Z2052,Z2052⟩,⟨Z2804,(R (R Z7151 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z360 8),Z3878,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1315,(R (R Z5168 u78 78) u102 102),Z1315,Z1315⟩,⟨(R u43 Z2247 43),(R Z6066 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2965,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4516 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1437,Z5411,Z1437,Z1437⟩,⟨(R u113 Z2507 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3119 45),(R (R Z7577 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z960,(R (R Z4941 u29 29) u93 93),Z960,Z960⟩,⟨Z1840,Z5679,Z1840,Z1840⟩,⟨Z2661,(R (R Z6873 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3439,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3759,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u23 Z1154 23),(R Z5115 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u8 Z2068 8),Z5783,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2839 u87 87),Z7232,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5186 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z6198 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z7402 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z676,(R (R Z4543 u29 29) u93 93),Z676,Z676⟩,⟨Z1625,(R (R Z5602 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2525 49),Z6702,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3201,(R (R Z7642 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z997,Z4989,Z997,Z997⟩,⟨Z1873,(R (R Z5714 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2677,(R Z6929 u16 16),Z2677,Z2677⟩,⟨Z3512,(R (R Z7807 u64 64) u128 128),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7852 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1025,Z5012,Z1025,Z1025⟩,⟨Z1962,(R (R Z5735 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2734,(R (R Z7021 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2176,(R Z5820 u102 102),Z2176,Z2176⟩,⟨Z2872,(R (R Z7289 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z505,(R (R Z4160 u78 78) u102 102),Z505,Z505⟩,⟨(R Z1407 u92 92),Z5362,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3033 107),(R Z7459 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u79 Z810 79),Z4588,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5631 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7675,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1124 86),(R Z5034 u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2034,(R (R Z5751 u29 29) u93 93),Z2034,Z2034⟩,⟨Z2771,(R Z7108 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3860,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1283,(R Z5154 u78 78),Z1283,Z1283⟩,⟨(R u43 Z2225 43),Z5954,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z4428 u29 29) u93 93),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1424,Z5380,Z1424,Z1424⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z6530 u64 64) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨(R Z3078 u64 64),(R Z7523 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z908 u22 22),(R Z4911 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1782 u102 102),(R (R Z5660 u29 29) u93 93),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2636,(R Z6840 u92 92),Z2636,Z2636⟩,⟨Z3392,(R (R Z7732 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1140 86),(R Z5076 u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u8 Z2056 8),Z5768,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2815,(R (R Z7171 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z369 8),Z3882,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1322,(R Z5172 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2251 43),Z6094,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z602,(R (R (R Z4524 u29 29) u93 93) u102 102),Z602,Z602⟩,⟨(R u86 Z1563 86),Z5417,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u113 Z2511 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),(R Z7589 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z983 u87 87),Z4947,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨Z2665,(R Z6885 u16 16),Z2665,Z2665⟩,⟨Z3454,(R Z7774 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R u23 Z1158 23),(R (R Z5119 u78 78) u102 102),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z2844,Z7246,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1357 u92 92),(R Z5190 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,(R (R Z7422 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4548 u29 29) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5606 u29 29) u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6715 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3206 u128 128),(R Z7647 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1001,Z4993,Z1001,Z1001⟩,⟨Z1882,(R (R Z5719 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2681,(R (R Z6958 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3536,(R (R Z7829 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R (R Z7836 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1006,Z5000,Z1006,Z1006⟩,⟨(R Z1889 u108 108),(R (R Z5724 u29 29) u93 93),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2693 49),Z6976,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z183,Z3771,Z183,Z183⟩,⟨(R u23 Z1163 23),(R Z5126 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z5795 u102 102),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2853,(R Z7252 u92 92),Z2853,Z2853⟩⟩,⟨⟨Z471,(R Z4142 u78 78),Z471,Z471⟩,⟨Z1365,Z5343,Z1365,Z1365⟩,⟨(R u109 Z2326 109),(R Z6278 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2998,(R Z7434 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z753 79),Z4554,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1654,Z5611,Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,(R Z7654 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u92 92),Z5017,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,(R (R Z5740 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2746,(R Z7043 u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1220 8),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2202 u108 108),(R Z5835 u102 102),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2885,(R (R Z7298 u16 16) u30 30),Z2885,Z2885⟩⟩,⟨⟨(R Z511 u78 78),(R Z4176 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,(R (R Z5368 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2361 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3044 107),(R (R Z7482 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1746,Z5646,Z1746,Z1746⟩,⟨(R u113 Z2604 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3324,Z7682,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1129 86),Z5042,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨(R Z2044 u111 111),Z5756,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,(R Z7131 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1304,(R Z5159 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R Z5994 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R (R Z7343 u16 16) u92 92),Z2952,Z2952⟩⟩,⟨⟨Z565,(R (R Z4472 u29 29) u93 93),Z565,Z565⟩,⟨Z1429,(R Z5392 u102 102),Z1429,Z1429⟩,⟨(R u49 Z2491 49),(R Z6554 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z924,(R Z4916 u78 78),Z924,Z924⟩,⟨(R u107 Z1815 107),Z5665,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z6851 u30 30),Z2648,Z2648⟩,⟨Z3399,(R Z7744 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u86 Z1146 86),(R Z5081 u78 78),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2061,Z5774,Z2061,Z2061⟩,⟨Z2827,(R Z7192 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4050 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1340,(R Z5179 u78 78),Z1340,Z1340⟩,⟨(R u45 Z2301 45),Z6150,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2982,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4536 u29 29) u93 93),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u23 Z1581 23),Z5593,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2517 113),Z6658,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z989,Z4981,Z989,Z989⟩,⟨Z1862,Z5707,Z1862,Z1862⟩,⟨Z2670,(R (R Z6900 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3491,(R Z7782 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R (R Z7842 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1010,(R (R Z5005 u29 29) u93 93),Z1010,Z1010⟩,⟨(R u109 Z1931 109),(R (R (R Z5728 u29 29) u93 93) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6993 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3794,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1167 23),(R (R Z5130 u78 78) u102 102),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5805,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),(R Z7263 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z478,(R (R (R Z4147 u29 29) u78 78) u93 93),Z478,Z478⟩,⟨Z1381,(R (R Z5352 u29 29) u93 93),Z1381,Z1381⟩,⟨(R u45 Z2330 45),Z6306,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3011 43),(R (R Z7444 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u79 Z767 79),Z4566,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5615,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u92 92),Z5023,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2020,(R (R Z5744 u29 29) u93 93),Z2020,Z2020⟩,⟨(R Z2756 u22 22),(R (R Z7059 u16 16) u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z244,Z3832,Z244,Z244⟩,⟨(R u86 Z1242 86),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2206,Z5843,Z2206,Z2206⟩,⟨(R Z2891 u128 128),(R (R Z7310 u16 16) u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4188 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1417,(R (R Z5372 u29 29) u93 93),Z1417,Z1417⟩,⟨Z2435,(R (R Z6490 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3054,(R Z7503 u30 30),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5653 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z6820 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3335,(R Z7695 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1133 86),Z5050,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2049,Z5760,Z2049,Z2049⟩,⟨(R u23 Z2797 23),(R Z7139 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u8 Z356 8),Z3875,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1309,(R Z5164 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2244 43),Z6034,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R (R Z7354 u16 16) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4513 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1433,Z5408,Z1433,Z1433⟩,⟨(R u49 Z2502 49),(R Z6574 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 Z3111 45),(R (R Z7556 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z936,(R Z4920 u78 78),Z936,Z936⟩,⟨(R u107 Z1828 107),Z5669,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z6863,Z2652,Z2652⟩,⟨Z3434,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3737,Z150,Z150⟩,⟨(R u23 Z1151 23),(R Z5085 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u8 Z2065 8),Z5778,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2836 u87 87),(R (R Z7226 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z417 1),Z4073,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1350,(R Z5183 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2309 45),Z6174,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2986,Z7399,Z2986,Z2986⟩⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R (R Z4540 u29 29) u93 93),(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R u79 Z1608 79),(R (R Z5598 u29 29) u93 93),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨Z2522,Z6690,Z2522,Z2522⟩,⟨Z3189,(R (R Z7631 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z993,Z4986,Z993,Z993⟩,⟨Z1867,(R (R Z5711 u29 29) u93 93),Z1867,Z1867⟩,⟨Z2674,(R (R Z6922 u16 16) u92 92),Z2674,Z2674⟩,⟨Z3498,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R (R Z7848 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z5009 u29 29) u93 93),Z1019,Z1019⟩,⟨Z1955,(R (R Z5732 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1206 23),(R Z5135 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2155,Z5816,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z499,(R Z4154 u78 78),Z499,Z499⟩,⟨Z1385,Z5358,Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6334,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3019 43),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4576,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5624,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6755 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3252,(R (R Z7672 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5028,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2028,(R (R Z5748 u29 29) u93 93),Z2028,Z2028⟩,⟨Z2762,Z7092,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z262 8),Z3854,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1275 u29 29),(R Z5151 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2222 43),Z5865,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R Z7320 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z4425 u29 29) u93 93),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1421,Z5377,Z1421,Z1421⟩,⟨(R (R Z2459 u16 16) u64 64),Z6510,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3075 u64 64),Z7516,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4908 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1779 u102 102),(R (R Z5657 u29 29) u93 93),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2628,(R Z6829 u92 92),Z2628,Z2628⟩,⟨Z3372,Z7706,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1137 86),Z5055,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u8 Z2053 8),(R Z5765 u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u23 Z2805 23),Z7159,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u8 Z363 8),Z3879,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1316,(R (R Z5169 u78 78) u102 102),Z1316,Z1316⟩,⟨(R u43 Z2248 43),Z6074,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2966,(R (R Z7364 u16 16) u30 30),Z2966,Z2966⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4518 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u86 Z1556 86),Z5413,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u113 Z2508 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3134 109),Z7582,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z970,Z4942,Z970,Z970⟩,⟨Z1847,(R Z5685 u102 102),Z1847,Z1847⟩,⟨Z2662,(R (R Z6877 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3447,(R Z7771 u30 30),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3760,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u23 Z1155 23),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u8 Z2069 8),Z5784,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,Z7235,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4080 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u92 92),(R Z5187 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),Z6206,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z7406,Z2990,Z2990⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4544 u29 29) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1630,(R (R Z5603 u29 29) u93 93),Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3202,(R (R Z7643 u30 30) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z998,Z4990,Z998,Z998⟩,⟨Z1875,(R (R Z5715 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2678,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2678,Z2678⟩,⟨Z3517,(R (R Z7811 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5013 u102 102),Z1027,Z1027⟩,⟨Z1964,(R (R Z5736 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2736,(R (R Z7026 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1210 23),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2177,(R Z5821 u102 102),Z2177,Z2177⟩,⟨Z2873,(R (R Z7291 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z506 u78 78),(R Z4162 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1408 u92 92),(R (R Z5363 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2338 45),Z6358,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u79 Z813 79),(R Z4589 u102 102),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5633,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6767 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1125 86),(R Z5035 u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2035,(R (R Z5752 u29 29) u93 93),Z2035,Z2035⟩,⟨(R u86 Z2773 86),(R Z7109 u30 30),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1284,(R Z5155 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2232 107),Z5958,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R Z7337 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4450,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1425,Z5381,Z1425,Z1425⟩,⟨(R (R Z2483 u108 108) u111 111),(R (R Z6534 u30 30) u92 92),(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨Z3080,(R Z7526 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u86 Z920 86),(R Z4912 u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1784,(R (R Z5661 u29 29) u93 93),Z1784,Z1784⟩,⟨Z2639,(R Z6843 u92 92),Z2639,Z2639⟩,⟨Z3393,(R (R Z7733 u30 30) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1142 86),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2057,Z5770,Z2057,Z2057⟩,⟨Z2816,(R (R Z7178 u16 16) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z372 8),Z3883,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1323,(R Z5174 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2252 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2975,(R Z7377 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4528 u29 29) u93 93),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5587 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4949,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1856,Z5700,Z1856,Z1856⟩,⟨Z2666,Z6889,Z2666,Z2666⟩,⟨Z3455,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,⟨(R u23 Z1159 23),(R Z5120 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2092,(R Z5789 u102 102),Z2092,Z2092⟩,⟨Z2846,(R (R Z7247 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z455,(R Z4090 u102 102),Z455,Z455⟩,⟨(R Z1359 u92 92),(R Z5191 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2322 109),Z6226,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2994,(R Z7424 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4549 u29 29) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5607 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z6719,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3207 u128 128),(R Z7649 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1002,(R Z4994 u102 102),Z1002,Z1002⟩,⟨(R Z1884 u108 108),(R (R Z5720 u29 29) u93 93),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2682 49),Z6965,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3540,(R (R Z7831 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z7837,(R u65 Z20 65)⟩,⟨Z1007,(R (R Z5002 u29 29) u93 93),Z1007,Z1007⟩,⟨(R u45 Z1892 45),(R (R (R Z5725 u29 29) u93 93) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z187,Z3773,Z187,Z187⟩,⟨(R u23 Z1164 23),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2100 u72 72),Z5798,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2856,(R Z7255 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z472,(R Z4144 u78 78),Z472,Z472⟩,⟨Z1366,Z5347,Z1366,Z1366⟩,⟨(R u109 Z2327 109),(R Z6286 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2999,Z7436,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z755 79),(R Z4557 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R Z6732 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3232 u64 64),(R Z7655 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u92 92),Z5018,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1996,(R (R Z5741 u29 29) u93 93),Z1996,Z1996⟩,⟨Z2748,(R (R Z7052 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2203 u108 108),(R Z5836 u102 102),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2887 u128 128),(R Z7302 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z512,(R Z4178 u78 78),Z512,Z512⟩,⟨Z1414,(R (R Z5369 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,Z5647,Z1749,Z1749⟩,⟨(R u113 Z2605 113),(R Z6783 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R (R Z7684 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1130 86),Z5044,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R Z2046 u111 111),Z5757,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u23 Z2794 23),(R Z7134 u92 92),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1305 u93 93),(R Z5161 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2240 107),Z6010,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2953,(R (R Z7344 u16 16) u30 30),Z2953,Z2953⟩⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨Z1430,(R Z5393 u102 102),Z1430,Z1430⟩,⟨(R u49 Z2492 49),(R Z6558 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7545 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u86 Z926 86),(R Z4917 u78 78),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u107 Z1818 107),Z5666,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2649,Z2649⟩,⟨Z3417,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨(R u86 Z1147 86),(R Z5082 u78 78),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u8 Z2062 8),Z5775,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2830,(R Z7193 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4052 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1341,(R Z5180 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2306 45),Z6158,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z618,(R (R Z4537 u29 29) u93 93),Z618,Z618⟩,⟨(R u23 Z1590 23),Z5595,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2518 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7619,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z990,Z4982,Z990,Z990⟩,⟨Z1863,(R (R Z5708 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2671,(R Z6901 u16 16),Z2671,Z2671⟩,⟨Z3493,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7843,(R u65 Z24 65)⟩,⟨Z1014,(R (R Z5006 u29 29) u93 93),Z1014,Z1014⟩,⟨(R u109 Z1936 109),(R (R (R Z5729 u29 29) u93 93) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R Z6995 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z191,Z3799,Z191,Z191⟩,⟨(R u23 Z1168 23),(R Z5131 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5807,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2863,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z480,(R (R (R Z4148 u29 29) u78 78) u93 93),Z480,Z480⟩,⟨Z1382,Z5353,Z1382,Z1382⟩,⟨(R u45 Z2331 45),(R Z6310 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3015 43),(R Z7445 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),Z4568,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5616,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),Z6751,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3237,Z7663,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u92 92),Z5024,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2021,(R (R Z5745 u29 29) u93 93),Z2021,Z2021⟩,⟨(R Z2757 u22 22),(R Z7062 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1245,(R Z5148 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2212 43),Z5850,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),(R Z7315 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4270 u29 29) u93 93),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1418,Z5373,Z1418,Z1418⟩,⟨(R Z2456 u64 64),(R Z6494 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3067,Z7507,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R (R Z5654 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2616 113),Z6821,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3337,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1134 86),Z5051,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2050,(R Z5761 u102 102),Z2050,Z2050⟩,⟨Z2801,(R Z7142 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z357 8),Z3876,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1310,(R (R Z5165 u78 78) u102 102),Z1310,Z1310⟩,⟨(R u43 Z2245 43),(R Z6038 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,(R (R Z7357 u16 16) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4514 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1434,Z5409,Z1434,Z1434⟩,⟨(R u49 Z2505 49),(R Z6590 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3113 45),(R (R Z7563 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u23 Z941 23),Z4939,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨Z2659,Z6865,Z2659,Z2659⟩,⟨Z3436,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3756,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u23 Z1152 23),(R Z5086 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2066,Z5779,Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R Z7228 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z420 1),Z4074,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1351,(R Z5184 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2310 45),Z6178,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2987,Z7400,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z4541 u29 29) u93 93),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u79 Z1617 79),(R (R Z5599 u29 29) u93 93),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3191,(R (R Z7632 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z994,Z4987,Z994,Z994⟩,⟨Z1869,(R (R Z5712 u29 29) u93 93),Z1869,Z1869⟩,⟨Z2675,(R (R Z6923 u16 16) u30 30),Z2675,Z2675⟩,⟨Z3500,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,(R (R Z7850 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1021,(R (R Z5010 u29 29) u93 93),Z1021,Z1021⟩,⟨Z1956,(R (R Z5733 u29 29) u93 93),Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z7010,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5136 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2169,(R Z5818 u102 102),Z2169,Z2169⟩,⟨Z2867,(R (R Z7282 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z500,(R Z4156 u78 78),Z500,Z500⟩,⟨Z1397,Z5360,Z1397,Z1397⟩,⟨(R u45 Z2335 45),Z6338,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3028 107),(R Z7453 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4579,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5627 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2574,Z6757,Z2574,Z2574⟩,⟨(R (R Z3258 u111 111) u128 128),Z7673,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1122 86),(R Z5032 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2029,(R (R Z5749 u29 29) u93 93),Z2029,Z2029⟩,⟨(R u86 Z2764 86),(R (R Z7094 u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z265,Z3858,Z265,Z265⟩,⟨(R Z1276 u29 29),(R Z5152 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2223 43),Z5870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4426 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1422,Z5378,Z1422,Z1422⟩,⟨(R (R Z2460 u16 16) u64 64),Z6518,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3076,Z7517,Z3076,Z3076⟩⟩,⟨⟨(R Z905 u22 22),(R Z4909 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1780 u102 102),(R (R Z5658 u29 29) u93 93),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2633,(R (R Z6838 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3375,Z7707,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1138 86),Z5056,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2054,(R Z5766 u102 102),Z2054,Z2054⟩,⟨(R u23 Z2807 23),Z7160,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u8 Z365 8),Z3880,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1317,(R (R Z5170 u78 78) u102 102),Z1317,Z1317⟩,⟨(R u43 Z2249 43),Z6078,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2968,(R (R Z7368 u16 16) u30 30),Z2968,Z2968⟩⟩,⟨⟨Z592,(R (R Z4520 u29 29) u93 93),Z592,Z592⟩,⟨Z1558,Z5414,Z1558,Z1558⟩,⟨(R u113 Z2509 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3137 109),Z7583,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z971,(R Z4944 u102 102),Z971,Z971⟩,⟨Z1849,(R Z5686 u102 102),Z1849,Z1849⟩,⟨Z2663,(R (R Z6883 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3451,(R Z7772 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨(R u23 Z1156 23),(R Z5117 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2080,Z5786,Z2080,Z2080⟩,⟨Z2841,(R (R Z7237 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4082,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),(R Z5188 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),Z6214,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R (R Z7410 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4545 u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5604 u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2527 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3203,(R Z7644 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z999,(R (R Z4991 u29 29) u93 93),Z999,Z999⟩,⟨Z1876,(R (R Z5716 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2679,(R (R Z6945 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3521,(R (R Z7816 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z5014,Z1028,Z1028⟩,⟨Z1965,(R (R Z5737 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2737,(R (R Z7030 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2178,(R Z5822 u102 102),Z2178,Z2178⟩,⟨Z2876,(R (R Z7292 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z507 u78 78),(R Z4166 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1409 u92 92),(R (R Z5364 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2339 45),(R Z6362 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u107 Z3037 107),(R (R Z7467 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z822,Z4600,Z822,Z822⟩,⟨Z1731,Z5635,Z1731,Z1731⟩,⟨(R u49 Z2591 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3263 u111 111),Z7678,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1126 86),Z5039,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2038,(R Z5753 u102 102),Z2038,Z2038⟩,⟨(R u86 Z2775 86),Z7112,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3862,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1296,(R Z5156 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2233 107),Z5962,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z7339 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4469 u29 29) u93 93),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1426,Z5384,Z1426,Z1426⟩,⟨(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z6542 u92 92),(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u86 Z921 86),(R (R Z4913 u78 78) u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u43 Z1789 43),(R (R Z5662 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2645,Z2645⟩,⟨Z3394,(R (R Z7736 u30 30) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1143 86),(R Z5078 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u8 Z2058 8),Z5771,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2818,(R (R Z7179 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3884,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1327,(R Z5175 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2298 45),Z6102,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2976,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4530 u29 29) u93 93),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1572,Z5588,Z1572,Z1572⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R Z7597 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z985 u87 87),Z4950,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨Z2667,(R Z6891 u92 92),Z2667,Z2667⟩,⟨Z3456,(R Z7776 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z177,Z3765,Z177,Z177⟩,⟨(R u23 Z1160 23),(R Z5123 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2096 u102 102),(R Z5791 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2847,(R (R Z7248 u30 30) u92 92),Z2847,Z2847⟩⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,⟨Z1360,(R Z5192 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2995,Z7426,Z2995,Z2995⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4550 u29 29) u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5608,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6721 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1003,Z4995,Z1003,Z1003⟩,⟨(R Z1885 u108 108),(R (R Z5721 u29 29) u93 93),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2686 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3543,(R (R Z7832 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R (R Z7839 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1008,(R (R Z5003 u29 29) u93 93),Z1008,Z1008⟩,⟨(R u45 Z1904 45),(R (R (R Z5726 u29 29) u93 93) u102 102),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3774,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1165 23),(R Z5128 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5799,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2859,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z475,(R (R (R Z4145 u29 29) u78 78) u93 93),Z475,Z475⟩,⟨Z1367,Z5349,Z1367,Z1367⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u43 Z3005 43),Z7442,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4558 u102 102),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1665,Z5613,Z1665,Z1665⟩,⟨(R u113 Z2552 113),Z6736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),(R Z7657 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z5019,Z1038,Z1038⟩,⟨Z2017,(R (R Z5742 u29 29) u93 93),Z2017,Z2017⟩,⟨Z2751,(R Z7054 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1238 86),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2204 u108 108),(R Z5837 u102 102),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2888 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4180 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1415,(R (R Z5370 u29 29) u93 93),Z1415,Z1415⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3047,(R (R Z7500 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4701,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5650,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R (R Z7686 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨(R u86 Z1131 86),Z5047,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R Z2047 u111 111),Z5758,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2795,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3873,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1306 u93 93),(R Z5162 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6018,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨Z2958,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨Z1431,(R Z5395 u102 102),Z1431,Z1431⟩,⟨(R u49 Z2499 49),(R Z6562 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,(R (R Z7551 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u86 Z927 86),(R Z4918 u78 78),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u107 Z1819 107),Z5667,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,Z6857,Z2650,Z2650⟩,⟨Z3432,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3724,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u23 Z1149 23),(R Z5083 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2063,Z5776,Z2063,Z2063⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4058,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1342,(R Z5181 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2984,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4538 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u79 Z1604 79),Z5596,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2519 113),Z6678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3183 u30 30),(R (R Z7622 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z991,(R Z4983 u102 102),Z991,Z991⟩,⟨Z1864,(R (R (R Z5709 u29 29) u93 93) u102 102),Z1864,Z1864⟩,⟨Z2672,(R (R Z6916 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3495,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7845 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1016,(R (R Z5007 u29 29) u93 93),Z1016,Z1016⟩,⟨(R Z1939 u102 102),(R (R (R Z5730 u29 29) u93 93) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3800,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1173 23),(R Z5132 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5813,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z488,(R Z4150 u78 78),Z488,Z488⟩,⟨Z1383,Z5354,Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z6326,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3016 43),(R Z7448 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R u79 Z773 79) u111 111),Z4569,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5617 u102 102),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),Z6752,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3248,(R (R Z7666 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1067 u22 22) u29 29),Z5025,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2022,(R (R Z5746 u29 29) u93 93),Z2022,Z2022⟩,⟨(R Z2759 u22 22),(R Z7065 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u8 Z249 8),Z3847,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5149 u78 78) u102 102),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2213 43),Z5854,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,(R Z7317 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4272 u29 29) u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1419,(R Z5374 u102 102),Z1419,Z1419⟩,⟨(R Z2457 u16 16),(R Z6498 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3073 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4729,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2617 113),Z6825,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3339,(R Z7697 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1135 86),Z5053,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2051,(R Z5763 u102 102),Z2051,Z2051⟩,⟨(R u23 Z2802 23),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u8 Z359 8),Z3877,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1311,(R (R Z5167 u78 78) u102 102),Z1311,Z1311⟩,⟨(R u43 Z2246 43),Z6058,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R (R Z7358 u16 16) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z589,(R (R Z4515 u29 29) u93 93),Z589,Z589⟩,⟨Z1435,Z5410,Z1435,Z1435⟩,⟨(R u113 Z2506 113),(R Z6594 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3117 45),(R Z7568 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u23 Z954 23),Z4940,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨Z2660,(R (R Z6868 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3437,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3758,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u23 Z1153 23),(R Z5087 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u8 Z2067 8),Z5780,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2838 u87 87),(R Z7229 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z423 1),Z4076,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1352,(R Z5185 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2311 45),(R Z6194 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2988,(R Z7401 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z4542 u29 29) u93 93),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z5600 u29 29) u93 93) u102 102),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2524 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3193,(R Z7634 u30 30),Z3193,Z3193⟩⟩,⟨⟨Z996,Z4988,Z996,Z996⟩,⟨Z1870,(R (R Z5713 u29 29) u93 93),Z1870,Z1870⟩,⟨Z2676,(R Z6926 u16 16),Z2676,Z2676⟩,⟨Z3510,Z7797,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R (R Z7851 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1022,(R (R Z5011 u29 29) u93 93),Z1022,Z1022⟩,⟨Z1959,(R (R Z5734 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2731,(R (R Z7015 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1208 23),(R Z5137 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2175,(R Z5819 u102 102),Z2175,Z2175⟩,⟨Z2869,(R (R Z7286 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z501,(R (R Z4158 u78 78) u102 102),Z501,Z501⟩,⟨Z1403,Z5361,Z1403,Z1403⟩,⟨(R u45 Z2336 45),Z6342,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3031 107),(R Z7456 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u79 Z809 79),Z4586,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5629 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z6760,Z2575,Z2575⟩,⟨(R (R Z3260 u111 111) u128 128),Z7674,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1123 86),(R Z5033 u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2032,(R (R Z5750 u29 29) u93 93),Z2032,Z2032⟩,⟨(R u86 Z2769 86),(R (R Z7106 u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R Z272 u22 22),Z3859,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1279 u29 29),(R Z5153 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2224 43),Z5872,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4427 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,Z5379,Z1423,Z1423⟩,⟨Z2476,Z6526,Z2476,Z2476⟩,⟨(R Z3077 u64 64),(R (R Z7522 u30 30) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4910 u29 29) u78 78) u93 93),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1781,(R (R Z5659 u29 29) u93 93),Z1781,Z1781⟩,⟨Z2634,(R (R Z6839 u30 30) u92 92),Z2634,Z2634⟩,⟨Z3378,(R (R Z7711 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1139 86),(R Z5075 u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2055,(R Z5767 u102 102),Z2055,Z2055⟩,⟨Z2808,(R (R Z7162 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z366 8),Z3881,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,(R (R Z5171 u78 78) u102 102),Z1321,Z1321⟩,⟨(R u43 Z2250 43),Z6086,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2971,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z596,(R (R (R Z4522 u29 29) u93 93) u102 102),Z596,Z596⟩,⟨(R u86 Z1560 86),Z5416,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u113 Z2510 113),Z6606,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3139 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z972,Z4946,Z972,Z972⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨Z2664,Z6884,Z2664,Z2664⟩,⟨Z3452,(R Z7773 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z165,Z3762,Z165,Z165⟩,⟨(R u23 Z1157 23),(R Z5118 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2081,Z5787,Z2081,Z2081⟩,⟨Z2843,(R Z7238 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u92 92),(R Z5189 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,Z7412,Z2992,Z2992⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4546 u29 29) u93 93),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5605 u29 29) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2528 49),Z6713,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3205 u128 128),(R Z7646 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1000,Z4992,Z1000,Z1000⟩,⟨Z1879,(R (R (R Z5717 u29 29) u93 93) u102 102),Z1879,Z1879⟩,⟨Z2680,Z6953,Z2680,Z2680⟩,⟨Z3522,(R (R Z7822 u64 64) u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5015,Z1031,Z1031⟩,⟨Z1966,(R (R Z5738 u29 29) u93 93),Z1966,Z1966⟩,⟨Z2742,(R (R Z7033 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1218 8),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2200,(R Z5828 u102 102),Z2200,Z2200⟩,⟨Z2878,(R Z7293 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z508 u78 78),(R Z4168 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1410 u92 92),(R (R (R Z5365 u29 29) u93 93) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2356 109),(R Z6366 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3041 107),Z7476,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4603,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1742,Z5637,Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1127 86),Z5040,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2041,Z5754,Z2041,Z2041⟩,⟨(R u86 Z2778 86),(R (R Z7117 u64 64) u128 128),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3863,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R Z1301 u93 93),(R (R Z5157 u78 78) u102 102),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2234 107),Z5982,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7340 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4470 u29 29) u93 93),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1427,Z5385,Z1427,Z1427⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6546 u92 92),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7531 u30 30),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u86 Z922 86),(R Z4914 u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u43 Z1804 43),Z5663,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2646,(R Z6849 u30 30),Z2646,Z2646⟩,⟨Z3395,(R (R Z7739 u30 30) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1144 86),(R Z5079 u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u8 Z2059 8),Z5772,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2819,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3885,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1333 u30 30),(R Z5176 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2299 45),Z6110,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,(R Z7384 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4532 u29 29) u93 93),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u23 Z1577 23),(R Z5590 u102 102),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2515 113),Z6646,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z986,Z4979,Z986,Z986⟩,⟨Z1859,Z5705,Z1859,Z1859⟩,⟨Z2668,(R Z6892 u30 30),Z2668,Z2668⟩,⟨Z3458,(R Z7777 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z181,Z3767,Z181,Z181⟩,⟨(R u23 Z1161 23),(R Z5124 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5792 u102 102),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2850,(R Z7249 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,⟨Z1361,(R (R Z5341 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u109 Z2324 109),(R Z6266 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2996,Z7429,Z2996,Z2996⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4551 u29 29) u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5609 u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6722 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,(R Z7652 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z1004,Z4997,Z1004,Z1004⟩,⟨(R Z1887 u108 108),(R (R Z5722 u29 29) u93 93),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2687 49),(R Z6972 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3553,Z7833,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39245 ok39245)
